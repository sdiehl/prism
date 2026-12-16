use super::{nm, Inkwell};
use crate::codegen::isa::{Buf, Convert32, Lane, VectorOp, WideIsa, VECTOR_WORDS};
use inkwell::types::{BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::BasicValueEnum;
use inkwell::{builder::BuilderError, FloatPredicate};
use prism_core::core::simd::Lane as Elements;

impl<'ctx> Inkwell<'ctx> {
    fn lane_type(&self, lane: Lane) -> BasicTypeEnum<'ctx> {
        let word = self.i64t();
        match lane {
            Lane::Word => word.into(),
            Lane::Fields(n) => self.ctx.struct_type(&vec![word.into(); n], false).into(),
            Lane::Vector => word.vec_type(u32::try_from(VECTOR_WORDS).unwrap()).into(),
        }
    }
    fn wide_type(&self, params: &[(String, Lane)], result: Lane) -> FunctionType<'ctx> {
        let args = params
            .iter()
            .map(|(_, ty)| self.lane_type(*ty).into())
            .collect::<Vec<_>>();
        self.lane_type(result).fn_type(&args, false)
    }
}

impl WideIsa for Inkwell<'_> {
    fn vector_binary(
        &self,
        b: &mut Buf,
        op: VectorOp,
        elements: Elements,
        x: &str,
        y: &str,
    ) -> String {
        let dst = b.tmp();
        let build = || -> Result<BasicValueEnum<'_>, BuilderError> {
            let n = u32::try_from(elements.count()).unwrap();
            let ty = match elements {
                Elements::F64x2 => self.ctx.f64_type().vec_type(n),
                Elements::I64x2 => self.i64t().vec_type(n),
                Elements::I32x4 => self.ctx.i32_type().vec_type(n),
                Elements::F32x4 => self.ctx.f32_type().vec_type(n),
            };
            let builder = &self.builder;
            let left = builder
                .build_bit_cast(self.get(x), ty, "")?
                .into_vector_value();
            let right = builder
                .build_bit_cast(self.get(y), ty, "")?
                .into_vector_value();
            let value = match op {
                VectorOp::Add => builder.build_int_add(left, right, "")?,
                VectorOp::Sub => builder.build_int_sub(left, right, "")?,
                VectorOp::And => builder.build_and(left, right, "")?,
                VectorOp::Or => builder.build_or(left, right, "")?,
                VectorOp::Xor => builder.build_xor(left, right, "")?,
                VectorOp::FAdd => builder.build_float_add(left, right, "")?,
                VectorOp::FSub => builder.build_float_sub(left, right, "")?,
                VectorOp::FMul => builder.build_float_mul(left, right, "")?,
                VectorOp::SelectLt | VectorOp::SelectGt => {
                    let pred = if matches!(op, VectorOp::SelectLt) {
                        FloatPredicate::OLT
                    } else {
                        FloatPredicate::OGT
                    };
                    let mask = builder.build_float_compare(pred, left, right, "")?;
                    builder
                        .build_select(mask, left, right, "")?
                        .into_vector_value()
                }
            };
            builder.build_bit_cast(value, self.lane_type(Lane::Vector), nm(&dst))
        };
        let value = build().unwrap_or_else(|e| {
            self.ice(&e.to_string());
            self.lane_type(Lane::Vector).const_zero()
        });
        self.set(&dst, value);
        dst
    }
    fn convert32(&self, b: &mut Buf, op: Convert32, x: &str) -> String {
        let dst = b.tmp();
        let build = || -> Result<BasicValueEnum<'_>, BuilderError> {
            let builder = &self.builder;
            let bits = self.int(x);
            let narrow = self.ctx.i32_type();
            let double = self.ctx.f64_type();
            let single = self.ctx.f32_type();
            match op {
                Convert32::NarrowFloat => {
                    let f = builder.build_bit_cast(bits, double, "")?.into_float_value();
                    let v = builder.build_float_trunc(f, single, "")?;
                    let i = builder.build_bit_cast(v, narrow, "")?.into_int_value();
                    Ok(builder.build_int_z_extend(i, self.i64t(), nm(&dst))?.into())
                }
                Convert32::WidenFloat => {
                    let low = builder.build_int_truncate(bits, narrow, "")?;
                    let f = builder.build_bit_cast(low, single, "")?.into_float_value();
                    let v = builder.build_float_ext(f, double, "")?;
                    builder.build_bit_cast(v, self.i64t(), nm(&dst))
                }
                Convert32::SignExtend => {
                    let low = builder.build_int_truncate(bits, narrow, "")?;
                    Ok(builder
                        .build_int_s_extend(low, self.i64t(), nm(&dst))?
                        .into())
                }
            }
        };
        self.set(
            &dst,
            build().unwrap_or_else(|e| self.pint("convert32", &e).into()),
        );
        dst
    }
    fn define(&self, name: &str, params: &[(String, Lane)], result: Lane) -> String {
        let f = self.decl(name, self.wide_type(params, result));
        self.begin_function(
            f,
            name,
            &params.iter().map(|(p, _)| p.clone()).collect::<Vec<_>>(),
        );
        String::new()
    }
    fn invoke(&self, _: &mut Buf, dst: &str, name: &str, args: &[(String, Lane)], result: Lane) {
        self.call_named(
            name,
            self.wide_type(args, result),
            &args.iter().map(|(p, _)| p.clone()).collect::<Vec<_>>(),
            dst,
        );
    }
    fn finish(&self, _: &mut Buf, value: &str, _: Lane) {
        self.act(
            "aggregate return",
            self.builder.build_return(Some(&self.get(value))),
        );
    }
    fn pack(&self, b: &mut Buf, values: &[String], lane: Lane) -> String {
        let mut acc = self.lane_type(lane).const_zero();
        for (i, value) in values.iter().enumerate() {
            let dst = b.tmp();
            let built = match acc {
                BasicValueEnum::VectorValue(v) => self
                    .builder
                    .build_insert_element(
                        v,
                        self.int(value),
                        self.i64t().const_int(i as u64, false),
                        nm(&dst),
                    )
                    .map(Into::into),
                BasicValueEnum::StructValue(v) => self
                    .builder
                    .build_insert_value(v, self.int(value), u32::try_from(i).unwrap(), nm(&dst))
                    .map(|a| a.into_struct_value().into()),
                _ => unreachable!(),
            };
            match built {
                Ok(v) => acc = v,
                Err(e) => self.ice(&e.to_string()),
            }
        }
        let dst = b.tmp();
        self.set(&dst, acc);
        dst
    }
    fn unpack(&self, b: &mut Buf, value: &str, lane: Lane) -> Vec<String> {
        (0..lane.words())
            .map(|i| {
                let dst = b.tmp();
                let built = match self.get(value) {
                    BasicValueEnum::VectorValue(v) => self.builder.build_extract_element(
                        v,
                        self.i64t().const_int(i as u64, false),
                        nm(&dst),
                    ),
                    BasicValueEnum::StructValue(v) => {
                        self.builder
                            .build_extract_value(v, u32::try_from(i).unwrap(), nm(&dst))
                    }
                    _ => unreachable!(),
                };
                match built {
                    Ok(v) => self.set(&dst, v),
                    Err(e) => self.ice(&e.to_string()),
                }
                dst
            })
            .collect()
    }
}
