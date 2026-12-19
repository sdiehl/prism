//! Test-only literal branch selection. Keep both branches and their witnesses
//! in Rust. The worker receives the condition and two signature comparisons.
use std::collections::HashMap;
use std::ptr;

use super::facts::peel;
use super::traverse::{Rewrite, Visit};
use super::{
    EffectLowered, TypedComp, TypedCompKind, TypedCore, TypedValueKind, UncheckedTypedCore,
};

const VERSION: u32 = 2;
const DYNAMIC: u8 = 0;
const FALSE: u8 = 1;
const TRUE: u8 = 2;
const KEEP: &str = "keep";
const YES: &str = "yes";
const NO: &str = "no";

#[derive(Default)]
struct Capture {
    literals: HashMap<*const TypedComp, bool>,
    rows: Vec<[u8; 3]>,
    choices: Vec<(*const TypedComp, &'static str)>,
}

impl Visit for Capture {
    fn comp(&mut self, c: &TypedComp) -> bool {
        // ANF gives even a literal a temporary. Only forward through the
        // immediately enclosing Bind, where no binder can shadow the name.
        if let TypedCompKind::Bind(rhs, binder, body) = c.kind() {
            if let (TypedCompKind::Return(value), TypedCompKind::If(test, _, _)) =
                (rhs.kind(), body.kind())
            {
                if let (
                    TypedValueKind::Bool(b),
                    TypedValueKind::Var {
                        name,
                        instantiation,
                    },
                ) = (peel(value).kind(), peel(test).kind())
                {
                    if *name == binder.name() && instantiation.is_empty() {
                        self.literals.insert(ptr::from_ref(body.as_ref()), *b);
                    }
                }
            }
        }
        if let TypedCompKind::If(cond, yes, no) = c.kind() {
            let literal = match peel(cond).kind() {
                TypedValueKind::Bool(b) => Some(*b),
                _ => self.literals.get(&ptr::from_ref(c)).copied(),
            };
            let tag = match literal {
                Some(true) => TRUE,
                Some(false) => FALSE,
                None => DYNAMIC,
            };
            self.rows.push([
                tag,
                u8::from(yes.sig() == c.sig()),
                u8::from(no.sig() == c.sig()),
            ]);
            // Check the response against the original nodes, independently
            // of the byte encoding and the worker's row indices.
            let choice = match literal {
                Some(true) if yes.sig() == c.sig() => YES,
                Some(false) if no.sig() == c.sig() => NO,
                _ => KEEP,
            };
            self.choices.push((ptr::from_ref(c), choice));
        }
        true
    }
}

struct Select(HashMap<*const TypedComp, bool>);
impl Rewrite for Select {
    type Ctx = ();
    fn select_comp<'a>(&self, mut c: &'a TypedComp, (): &()) -> &'a TypedComp {
        while let TypedCompKind::If(_, yes, no) = c.kind() {
            let Some(&take_yes) = self.0.get(&ptr::from_ref(c)) else {
                break;
            };
            c = if take_yes { yes } else { no };
        }
        c
    }
}

/// Reject missing, extra or wrong choices before any edit. The caller must
/// verify the returned tree and compare the downstream result.
pub fn replay(
    input: TypedCore<EffectLowered>,
    worker: impl FnOnce(&[u8]) -> String,
) -> Option<(UncheckedTypedCore<EffectLowered>, usize)> {
    let mut capture = Capture::default();
    let mut ends = Vec::new();
    for f in input.functions() {
        capture.walk_function(f);
        ends.push(capture.rows.len());
    }
    let mut frame = VERSION.to_le_bytes().to_vec();
    frame.extend(u32::try_from(capture.rows.len()).ok()?.to_le_bytes());
    frame.extend(capture.rows.as_flattened());
    let response = worker(&frame);
    let mut answers = response.strip_suffix("ok\n")?.lines();
    let mut edits = HashMap::new();
    for &(node, expected) in &capture.choices {
        let answer = answers.next()?;
        if answer != expected {
            return None;
        }
        if answer != KEEP {
            edits.insert(node, answer == YES);
        }
    }
    if answers.next().is_some() {
        return None;
    }
    let mut select = Select(edits);
    let mut functions = input.into_unchecked().into_functions();
    let mut start = 0;
    for (f, end) in functions.iter_mut().zip(ends) {
        if capture.choices[start..end]
            .iter()
            .any(|(node, _)| select.0.contains_key(node))
        {
            f.body = select.rewrite_comp_from_hooks(&f.body, &());
        }
        start = end;
    }
    Some((UncheckedTypedCore::new(functions), select.0.len()))
}
