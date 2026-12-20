//! Register-only Float temporaries. Ownership has already made sharing
//! explicit. Stop at a dup, closure, branch or other ordinary word use.
use super::{
    fv, rt, AbiArg, Builtin, Cg, Cmp, Comp, CoreOp, FloatBinOp, IntOp, Isa, Regs, Sym, Value,
};
use crate::codegen::abi::{HDR_BYTES, WORD_BYTES};
use prism_core::types::{Repr, Type};

pub(super) const fn arithmetic(op: CoreOp) -> Option<FloatBinOp> {
    Some(match op {
        CoreOp::Addf => FloatBinOp::Fadd,
        CoreOp::Subf => FloatBinOp::Fsub,
        CoreOp::Mulf => FloatBinOp::Fmul,
        CoreOp::Divf => FloatBinOp::Fdiv,
        _ => return None,
    })
}

fn consumed_raw(name: Sym, mut rest: &Comp) -> bool {
    let used = |v: &Value| matches!(v, Value::Var(x) if *x == name);
    loop {
        let step = super::first_step(rest);
        match step {
            Comp::Prim(op, a, b) if arithmetic(*op).is_some() && (used(a) || used(b)) => {
                return true
            }
            Comp::StrBuiltin(op, args)
                if args
                    .iter()
                    .enumerate()
                    .any(|(i, v)| used(v) && matches!(op.abi().arg(i), AbiArg::BoxedFloat)) =>
            {
                return true
            }
            _ => {}
        }
        let Comp::Bind(_, x, next) = rest else {
            return false;
        };
        if *x == name || fv::comp(step).contains(&name) {
            return false;
        }
        rest = next;
    }
}

impl Regs {
    pub(super) fn float(&self, v: &Value) -> Option<&str> {
        let Value::Var(x) = v else { return None };
        self.floats.contains(x).then(|| self.bindings[x].0.as_str())
    }
}

impl<I: Isa> Cg<'_, I> {
    fn float_operand(&mut self, regs: &Regs, v: &Value) -> Result<String, String> {
        if let Some(raw) = regs.float(v) {
            return Ok(raw.into());
        }
        if let Value::Float(f) = v {
            return Ok(self.isa.const_float(&mut self.b, *f));
        }
        let word = self.value(regs, v)?;
        let raw = self.f_in(&word);
        if !regs.loaned(v) {
            self.rc_dec(&word);
        }
        Ok(raw)
    }

    pub(super) fn float_math(
        &mut self,
        regs: &Regs,
        op: FloatBinOp,
        a: &Value,
        b: &Value,
    ) -> Result<String, String> {
        let left = self.float_operand(regs, a)?;
        let right = self.float_operand(regs, b)?;
        Ok(self.dst(|i, b, d| i.fbin(b, d, op, &left, &right)))
    }

    pub(super) fn float_binding(
        &mut self,
        regs: &Regs,
        head: &Comp,
        name: Sym,
        rest: &Comp,
    ) -> Result<Option<String>, String> {
        if Type::Float.temporary_repr() != Repr::Float64 {
            return Ok(None);
        }
        let raw = match head {
            Comp::Prim(op, a, b) => {
                let Some(instr) = arithmetic(*op) else {
                    return Ok(None);
                };
                if !consumed_raw(name, rest) {
                    return Ok(None);
                }
                self.float_math(regs, instr, a, b)?
            }
            Comp::StrBuiltin(Builtin::TbufGet, args) if consumed_raw(name, rest) => {
                let [buf, idx] = args.as_slice() else {
                    return Err("invalid FloatBuf read".into());
                };
                let buffer = self.value(regs, buf)?;
                let word = self.value(regs, idx)?;
                let index = self.untag(&word);
                let ptr = self.buffer_element(&buffer, &index);
                let bits = self.dst(|i, b, d| i.load(b, d, &ptr));
                if !regs.loaned(buf) {
                    self.rc_dec(&buffer);
                }
                if !regs.loaned(idx) && !regs.immediate(idx) {
                    self.rc_dec(&word);
                }
                self.dst(|i, b, d| i.cast_i2f(b, d, &bits))
            }
            _ => return Ok(None),
        };

        Ok(Some(raw))
    }

    // The runtime stores a length followed by word-aligned elements.
    // Only compute an address in the validated, in-bounds block. Reuse
    // the runtime diagnostic for both negative and too-large indices.
    fn buffer_element(&mut self, buffer: &str, index: &str) -> String {
        let ptr = self.dst(|i, b, d| i.inttoptr(b, d, buffer));
        let lp = self.dst(|i, b, d| i.gep(b, d, &ptr, HDR_BYTES));
        let len = self.dst(|i, b, d| i.load(b, d, &lp));
        let zero = self.isa.const_int(&mut self.b, 0);
        let negative = self.dst(|i, b, d| i.icmp(b, d, Cmp::Lt, index, &zero));
        let bad = self.b.label();
        let upper = self.b.label();
        let good = self.b.label();
        self.isa.cond_br(&mut self.b, &negative, &bad, &upper);
        self.isa.open_block(&mut self.b, &upper);
        let inside = self.dst(|i, b, d| i.icmp(b, d, Cmp::Lt, index, &len));
        self.isa.cond_br(&mut self.b, &inside, &good, &bad);
        self.isa.open_block(&mut self.b, &bad);
        let get = Builtin::TbufGet.sym();
        self.dst(|i, b, d| i.call(b, d, &get, &[buffer.into(), index.into()]));
        self.isa.unreachable(&mut self.b);
        self.isa.open_block(&mut self.b, &good);
        let shift = self
            .isa
            .const_int(&mut self.b, i64::from(WORD_BYTES.trailing_zeros()));
        let offset = self.dst(|i, b, d| i.bin(b, d, IntOp::Shl, index, &shift));
        let base = self.dst(|i, b, d| i.bin(b, d, IntOp::Add, buffer, &offset));
        let addr = self.dst(|i, b, d| i.inttoptr(b, d, &base));
        self.dst(|i, b, d| i.gep(b, d, &addr, HDR_BYTES + WORD_BYTES))
    }

    pub(super) fn buffer_store(
        &mut self,
        buffer: &str,
        index: &str,
        bits: &str,
        sym: &str,
        moved: bool,
    ) -> String {
        let element = self.buffer_element(buffer, index);
        let header = self.dst(|i, b, d| i.inttoptr(b, d, buffer));
        let count = self.dst(|i, b, d| i.load(b, d, &header));
        let one = self.isa.const_int(&mut self.b, 1);
        let unique = self.dst(|i, b, d| i.icmp(b, d, Cmp::Eq, &count, &one));
        let fast = self.b.label();
        let copy = self.b.label();
        let done = self.b.label();
        self.isa.cond_br(&mut self.b, &unique, &fast, &copy);
        self.isa.open_block(&mut self.b, &fast);
        // A lent input stays with its owner, so the result takes a
        // token of its own, just like the runtime's unique path.
        if !moved {
            self.isa
                .call_void(&mut self.b, rt::RC_INC, &[buffer.into()]);
        }
        self.isa.store(&mut self.b, bits, &element);
        self.isa.jump_merge(&mut self.b, &done, buffer);
        self.isa.open_block(&mut self.b, &copy);
        let fresh =
            self.dst(|i, b, d| i.call(b, d, sym, &[buffer.into(), index.into(), bits.into()]));
        if moved {
            self.rc_dec(buffer);
        }
        self.isa.jump_merge(&mut self.b, &done, &fresh);
        let out = self.b.tmp();
        self.isa.open_merge(
            &mut self.b,
            &done,
            &out,
            &[(buffer.into(), fast), (fresh, copy)],
        );
        out
    }
}
