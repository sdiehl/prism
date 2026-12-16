use super::{i64s, MlirText};
use crate::codegen::isa::{Buf, Convert32, Lane, VectorOp, WideIsa, VECTOR_WORDS};
use prism_core::core::simd::Lane as Elements;

fn ty(lane: Lane) -> String {
    match lane {
        Lane::Word => "i64".into(),
        Lane::Vector => format!("vector<{VECTOR_WORDS}xi64>"),
        Lane::Fields(n) => format!("!llvm.struct<({})>", i64s(n)),
    }
}
fn index(b: &mut Buf, i: usize) -> String {
    let id = b.tmp();
    b.line(&format!("{id} = llvm.mlir.constant({i} : i64) : i64"));
    id
}
impl WideIsa for MlirText {
    fn vector_binary(
        &self,
        b: &mut Buf,
        op: VectorOp,
        elements: Elements,
        x: &str,
        y: &str,
    ) -> String {
        let n = elements.count();
        let elem = match elements {
            Elements::F64x2 => "f64",
            Elements::I64x2 => "i64",
            Elements::F32x4 => "f32",
            Elements::I32x4 => "i32",
        };
        let t = format!("vector<{n}x{elem}>");
        let raw = ty(Lane::Vector);
        let left = convert(b, "bitcast", x, &raw, &t);
        let right = convert(b, "bitcast", y, &raw, &t);
        let dst = b.tmp();
        let mnemonic = match op {
            VectorOp::Add => "add",
            VectorOp::Sub => "sub",
            VectorOp::And => "and",
            VectorOp::Or => "or",
            VectorOp::Xor => "xor",
            VectorOp::FAdd => "fadd",
            VectorOp::FSub => "fsub",
            VectorOp::FMul => "fmul",
            VectorOp::SelectLt | VectorOp::SelectGt => {
                let pred = if matches!(op, VectorOp::SelectLt) {
                    "olt"
                } else {
                    "ogt"
                };
                let mask = b.tmp();
                b.line(&format!(
                    "{mask} = llvm.fcmp \"{pred}\" {left}, {right} : {t}"
                ));
                b.line(&format!(
                    "{dst} = llvm.select {mask}, {left}, {right} : vector<{n}xi1>, {t}"
                ));
                return convert(b, "bitcast", &dst, &t, &raw);
            }
        };
        b.line(&format!("{dst} = llvm.{mnemonic} {left}, {right} : {t}"));
        convert(b, "bitcast", &dst, &t, &raw)
    }
    fn convert32(&self, b: &mut Buf, op: Convert32, x: &str) -> String {
        let conversions: &[_] = match op {
            Convert32::NarrowFloat => &[
                ("bitcast", "f64"),
                ("fptrunc", "f32"),
                ("bitcast", "i32"),
                ("zext", "i64"),
            ],
            Convert32::WidenFloat => &[
                ("trunc", "i32"),
                ("bitcast", "f32"),
                ("fpext", "f64"),
                ("bitcast", "i64"),
            ],
            Convert32::SignExtend => &[("trunc", "i32"), ("sext", "i64")],
        };
        let mut value = x.to_string();
        let mut from = "i64";
        for &(instruction, to) in conversions {
            value = convert(b, instruction, &value, from, to);
            from = to;
        }
        value
    }
    fn define(&self, name: &str, params: &[(String, Lane)], result: Lane) -> String {
        let ps = params
            .iter()
            .map(|(p, k)| format!("{p}: {}", ty(*k)))
            .collect::<Vec<_>>()
            .join(", ");
        format!("llvm.func @{name}({ps}) -> {} {{\n", ty(result))
    }
    fn invoke(&self, b: &mut Buf, dst: &str, name: &str, args: &[(String, Lane)], result: Lane) {
        let vs = args
            .iter()
            .map(|(p, _)| p.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let ts = args
            .iter()
            .map(|(_, k)| ty(*k))
            .collect::<Vec<_>>()
            .join(", ");
        b.line(&format!(
            "{dst} = llvm.call @{name}({vs}) : ({ts}) -> {}",
            ty(result)
        ));
    }
    fn finish(&self, b: &mut Buf, value: &str, result: Lane) {
        b.line(&format!("llvm.return {value} : {}", ty(result)));
    }
    fn pack(&self, b: &mut Buf, values: &[String], lane: Lane) -> String {
        let t = ty(lane);
        let mut acc = b.tmp();
        b.line(&format!("{acc} = llvm.mlir.undef : {t}"));
        for (i, v) in values.iter().enumerate() {
            let dst = b.tmp();
            if lane == Lane::Vector {
                let ix = index(b, i);
                b.line(&format!(
                    "{dst} = llvm.insertelement {v}, {acc}[{ix} : i64] : {t}"
                ));
            } else {
                b.line(&format!("{dst} = llvm.insertvalue {v}, {acc}[{i}] : {t}"));
            }
            acc = dst;
        }
        acc
    }
    fn unpack(&self, b: &mut Buf, value: &str, lane: Lane) -> Vec<String> {
        let t = ty(lane);
        (0..lane.words())
            .map(|i| {
                let dst = b.tmp();
                if lane == Lane::Vector {
                    let ix = index(b, i);
                    b.line(&format!(
                        "{dst} = llvm.extractelement {value}[{ix} : i64] : {t}"
                    ));
                } else {
                    b.line(&format!("{dst} = llvm.extractvalue {value}[{i}] : {t}"));
                }
                dst
            })
            .collect()
    }
}

fn convert(b: &mut Buf, instruction: &str, x: &str, from: &str, to: &str) -> String {
    if from == to {
        return x.to_string();
    }
    let dst = b.tmp();
    b.line(&format!("{dst} = llvm.{instruction} {x} : {from} to {to}"));
    dst
}
