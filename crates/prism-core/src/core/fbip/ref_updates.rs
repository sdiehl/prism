//! Early release of a reference's old owner. The balanced RC program already
//! owns the arguments through the call. Clearing the cell after evaluating
//! them lets a unique buffer update in place while retained aliases still copy.
use std::collections::{BTreeMap, BTreeSet};

use prism_common::sym::Sym;

use crate::core::builtins::Builtin;
use crate::core::tailrec::reassoc;
use crate::core::traverse::Visit;
use crate::core::{Comp, LoweredCore, Value};
use crate::flags::Proposal;

fn first(c: &Comp) -> &Comp {
    match c {
        Comp::Bind(head, _, _) => head,
        _ => c,
    }
}

const fn buffer_update(c: &Comp) -> bool {
    matches!(
        c,
        Comp::StrBuiltin(
            Builtin::TbufSet
                | Builtin::IbufSet
                | Builtin::BufSet
                | Builtin::TbufStore2
                | Builtin::IbufStore2
                | Builtin::TbufBlit
                | Builtin::IbufBlit,
            _
        )
    )
}

#[derive(Default)]
struct Candidates {
    seen: BTreeSet<Sym>,
    cells: BTreeMap<Sym, Sym>,
}

impl Visit for Candidates {
    fn comp(&mut self, c: &Comp) -> bool {
        if let Comp::Bind(head, name, rest) = c {
            // The emitter indexes by (owner, result), including lifted lambdas.
            // Leave every occurrence of an ambiguous result unoptimized.
            if !self.seen.insert(*name) {
                self.cells.remove(name);
            } else if buffer_update(head) {
                let (retain, store) = match (&**rest, first(rest)) {
                    (Comp::Bind(_, tmp, tail), Comp::Dup(Value::Var(x)))
                        if tmp != name && tmp != x =>
                    {
                        (Some(x), first(tail))
                    }
                    (_, store) => (None, store),
                };
                if let Comp::RefSet(Value::Var(cell), Value::Var(value)) = store {
                    if name == value && cell != name && retain.is_none_or(|x| x == cell) {
                        self.cells.insert(*name, *cell);
                    }
                }
            }
        }
        true
    }
}

// Check the exact intervening instructions. No operation can observe the
// empty cell or divert control before the matching store.
struct Check<'a> {
    cells: &'a BTreeMap<Sym, Sym>,
    verified: BTreeSet<Sym>,
    invalid: bool,
}

impl Visit for Check<'_> {
    fn comp(&mut self, c: &Comp) -> bool {
        let Comp::Bind(head, result, rest) = c else {
            return true;
        };
        let Some(cell) = self.cells.get(result) else {
            return true;
        };
        let store = |step: &Comp| matches!(step, Comp::RefSet(Value::Var(dst), Value::Var(src)) if dst == cell && src == result);
        let immediate = store(first(rest))
            || matches!(&**rest, Comp::Bind(retain, tmp, tail)
            if *tmp != *result && tmp != cell && matches!(&**retain, Comp::Dup(Value::Var(dst)) if dst == cell) && store(first(tail)));
        self.invalid |=
            cell == result || !buffer_update(head) || !immediate || !self.verified.insert(*result);
        !self.invalid
    }
}

// Avoid rebuilding the bind spine for functions without buffer writes.
struct HasUpdate(bool);
impl Visit for HasUpdate {
    fn comp(&mut self, c: &Comp) -> bool {
        self.0 |= buffer_update(c);
        !self.0
    }
}

pub(crate) fn certify(core: &mut LoweredCore, mode: Proposal) -> Result<usize, Sym> {
    core.2.clear();
    let mut refused = 0;
    if mode == Proposal::Disable {
        return Ok(refused);
    }
    let mut evidence = BTreeMap::new();
    for f in &core.fns {
        let mut has = HasUpdate(false);
        has.walk_comp(&f.body);
        if !has.0 {
            continue;
        }
        let body = reassoc(&f.body);
        let mut draft = Candidates::default();
        draft.walk_comp(&body);
        if draft.cells.is_empty() {
            continue;
        }
        #[cfg(feature = "test-hooks")]
        if mode == Proposal::Refuse && refused == 0 {
            if let Some((result, cell)) = draft.cells.iter_mut().next() {
                *cell = *result;
            }
        }
        let mut check = Check {
            cells: &draft.cells,
            verified: BTreeSet::new(),
            invalid: false,
        };
        check.walk_comp(&body);
        if check.invalid || check.verified.len() != draft.cells.len() {
            if mode == Proposal::Strict {
                return Err(f.name);
            }
            refused += 1;
        } else {
            evidence.insert(f.name, draft.cells);
        }
    }
    core.2 = evidence;
    Ok(refused)
}
