//! Test-only projection of one verified simplifier input.
//!
//! The worker sees
//! binding kinds and resolved use edges, never interned names or witnesses.
//! Its only possible edit is to replace a Bind with its existing body.
use std::collections::{BTreeMap, HashMap};
use std::ptr;

use prism_common::sym::Sym;

use super::traverse::{free_comp_vars, Rewrite, Visit};
use super::{
    BodyEdits, EffectLowered, TypedBinder, TypedComp, TypedCompKind, TypedValue, TypedValueKind,
    VerifiedStage,
};

const VERSION: u32 = 1;

// Addresses identify occurrences only within the owned, unmoved function array.
// No address or map iteration order contributes to a serialized ID.
type Ids = HashMap<*const TypedBinder, usize>;

#[derive(Default, Debug)]
struct Capture {
    ids: Ids,
    scopes: BTreeMap<Sym, Vec<Option<usize>>>,
    returns: Vec<u8>,
    uses: Vec<usize>,
}

impl Visit for Capture {
    fn comp(&mut self, c: &TypedComp) -> bool {
        if let TypedCompKind::Bind(rhs, x, _) = c.kind() {
            self.ids.insert(ptr::from_ref(x), self.returns.len());
            self.returns
                .push(u8::from(matches!(rhs.kind(), TypedCompKind::Return(_))));
        }
        true
    }

    fn enter_scope(&mut self, binders: &[&TypedBinder]) {
        for &binder in binders {
            let id = self.ids.get(&ptr::from_ref(binder)).copied();
            self.scopes.entry(binder.name()).or_default().push(id);
        }
    }

    fn exit_scope(&mut self, binders: &[&TypedBinder]) {
        for binder in binders.iter().rev() {
            self.scopes.get_mut(&binder.name()).unwrap().pop();
        }
    }

    fn value(&mut self, value: &TypedValue) -> bool {
        if let TypedValueKind::Var { name, .. } = value.kind() {
            if let Some(Some(id)) = self.scopes.get(name).and_then(|stack| stack.last()) {
                self.uses.push(*id);
            }
        }
        true
    }
}

/// Owned pass input and its deterministic projection.
#[derive(Debug)]
pub struct Probe<'a> {
    ends: Vec<usize>,
    input: VerifiedStage<'a, EffectLowered>,
    data: Capture,
}

impl<'a> Probe<'a> {
    /// Traverse all bodies, including closures and handler arms.
    #[must_use]
    pub fn capture(input: VerifiedStage<'a, EffectLowered>) -> Self {
        let mut data = Capture::default();
        let mut ends = Vec::with_capacity(input.core().functions().len());
        for function in input.core().functions() {
            data.walk_function(function);
            ends.push(data.returns.len());
        }
        Self { ends, input, data }
    }

    /// Encode version, binding count, one RHS tag per binding and use IDs.
    ///
    /// # Panics
    /// If a capture has more bindings than a 32-bit frame can index.
    #[must_use]
    pub fn frame(&self) -> Vec<u8> {
        let mut bytes = VERSION.to_le_bytes().to_vec();
        bytes.extend(
            u32::try_from(self.data.returns.len())
                .unwrap()
                .to_le_bytes(),
        );
        bytes.extend(&self.data.returns);
        for &id in &self.data.uses {
            bytes.extend(u32::try_from(id).unwrap().to_le_bytes());
        }
        bytes
    }

    /// Rust comparison on exactly the bytes read by Prism.
    #[must_use]
    pub fn edits(mut frame: &[u8]) -> Option<Vec<usize>> {
        fn word(data: &mut &[u8]) -> Option<u32> {
            let (bytes, rest) = data.split_first_chunk()?;
            *data = rest;
            Some(u32::from_le_bytes(*bytes))
        }
        if word(&mut frame)? != VERSION {
            return None;
        }
        let count = word(&mut frame)? as usize;
        let (tags, mut uses) = frame.split_at_checked(count)?;
        let mut live = vec![false; count];
        while !uses.is_empty() {
            *live.get_mut(word(&mut uses)? as usize)? = true;
        }
        let mut out = Vec::new();
        for (id, &tag) in tags.iter().enumerate() {
            match tag {
                1 if !live[id] => out.push(id),
                0 | 1 => (),
                _ => return None,
            }
        }
        Some(out)
    }

    /// Independent one-sweep oracle using the simplifier's free-variable query.
    #[must_use]
    pub fn oracle(&self) -> Vec<usize> {
        struct Oracle<'a> {
            ids: &'a Ids,
            out: Vec<usize>,
        }
        impl Visit for Oracle<'_> {
            fn comp(&mut self, c: &TypedComp) -> bool {
                if let TypedCompKind::Bind(rhs, x, rest) = c.kind() {
                    if matches!(rhs.kind(), TypedCompKind::Return(_))
                        && !free_comp_vars(rest).contains(&x.name())
                    {
                        self.out.push(self.ids[&ptr::from_ref(x)]);
                    }
                }
                true
            }
        }
        let mut oracle = Oracle {
            ids: &self.data.ids,
            out: Vec::new(),
        };
        for f in self.input.core().functions() {
            oracle.walk_function(f);
        }
        oracle.out
    }

    /// Replay previously checked edits against this exact capture. The result
    /// has no phase authority until the independent verifier accepts it.
    ///
    /// # Panics
    /// Panics if an edit is outside this capture or its function ranges are inconsistent.
    #[must_use]
    pub fn apply(self, edits: &[usize]) -> BodyEdits<'a, EffectLowered> {
        struct Apply<'a> {
            ids: &'a Ids,
            remove: Vec<bool>,
        }
        impl Rewrite for Apply<'_> {
            type Ctx = ();
            fn comp(&mut self, c: &TypedComp, (): &()) -> TypedComp {
                let rebuilt = self.descend_comp(c, &());
                if let TypedCompKind::Bind(_, x, _) = c.kind() {
                    if self.remove[self.ids[&ptr::from_ref(x)]] {
                        let TypedCompKind::Bind(_, _, body) = rebuilt.kind else {
                            unreachable!()
                        };
                        return *body;
                    }
                }
                rebuilt
            }
        }
        let mut remove = vec![false; self.data.returns.len()];
        for &id in edits {
            remove[id] = true;
        }
        let mut apply = Apply {
            ids: &self.data.ids,
            remove,
        };
        // Bind IDs are contiguous per function. Keep the backing array in
        // place so even a Bind at the root retains its capture address.
        let mut start = 0;
        let mut ends = self.ends.into_iter();
        self.input.rewrite(|body| {
            let end = ends
                .next()
                .expect("one binding range per captured function");
            let touched = apply.remove[start..end].contains(&true);
            start = end;
            touched.then(|| apply.comp(body, &()))
        })
    }
}
