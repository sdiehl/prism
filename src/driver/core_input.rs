//! Native backend entry for a closed, independently elaborated module.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use prism_native::{emit_llvm_bc_with_native_kont_table, rt::RuntimeProfile};

use crate::core::opt::PassStage;
use crate::core::ranges::TAGGED_INT_VALUE_BITS;
use crate::core::traverse::Visit;
use crate::core::typed::{interchange, CoreType};
use crate::core::{hash_program, residual_effects, Value};
use crate::error::Error;
use crate::names::ENTRY_POINT;
use crate::types::Type;

use super::downstream::run_typed_opt_queries;
use super::identity::{native_kont_table_of, NativeKontIdentityRows};
use super::native::cc_link;
use super::{finish_lowered, lower_opt, Config};

const BITCODE: &str = "program.bc";

const IMMEDIATE_LIMIT: i64 = 1 << TAGGED_INT_VALUE_BITS;

// The verifier checks the type witness. The native tagged representation
// also requires larger literals to use a boxed construction.
#[derive(Default)]
struct LiteralCheck {
    out_of_range: bool,
}

impl Visit for LiteralCheck {
    fn value(&mut self, value: &Value) -> bool {
        if let Value::Int(n) = value {
            self.out_of_range |= !(-IMMEDIATE_LIMIT..IMMEDIATE_LIMIT).contains(n);
        }
        !self.out_of_range
    }
}

/// Verify and link a self-contained Typed Core document.
///
/// Constructor layouts come from the document. The backend needs no source
/// declarations, external operation grades or borrow annotations.
///
/// # Errors
/// Rejects invalid documents and incompatible entry points. Propagates
/// optimizer, lowering, LLVM and linker failures.
pub fn build_typed_core(bytes: &[u8], out: &Path) -> Result<(), Error> {
    let interchange::VerifiedModule {
        program,
        constructors,
        env,
    } = interchange::decode_module(bytes).map_err(|msg| Error::CodegenBackend(msg.into()))?;
    let typed = program.core;
    let mut entries = typed
        .functions()
        .iter()
        .filter(|f| f.name().as_str() == ENTRY_POINT);
    let Some(main) = entries.next() else {
        return Err(Error::CodegenBackend("missing Typed Core main".into()));
    };
    if entries.next().is_some()
        || !main.params().is_empty()
        || !main.sig().quantifiers().is_empty()
        || main.sig().body().result() != &CoreType::Source(Type::Unit)
    {
        return Err(Error::CodegenBackend(
            "expected a single monomorphic main() returning Unit".into(),
        ));
    }
    let cfg = Config::default();
    let identity = typed.clone().erase();
    let mut literals = LiteralCheck::default();
    for function in &identity.fns {
        literals.walk_comp(&function.body);
    }
    if literals.out_of_range {
        return Err(Error::CodegenBackend(
            "integer requires boxed representation".into(),
        ));
    }
    let hashes = hash_program(&identity, &BTreeMap::new());
    let table = native_kont_table_of(&hashes, &[], &cfg, NativeKontIdentityRows::Full)?;
    let (typed, _) = run_typed_opt_queries(
        typed,
        &env,
        &BTreeSet::new(),
        PassStage::PreLowering,
        &cfg,
        cfg.flags().pass_fuel,
    )?;
    let lowered = lower_opt(typed, &env, &constructors, &BTreeMap::new(), &cfg)?;
    let (core, ctors) =
        finish_lowered(lowered, &BTreeMap::new(), &cfg)?.into_core_and_constructors();
    residual_effects(&core).map_err(Error::InternalInvariant)?;
    let scratch = tempfile::tempdir().map_err(Error::Io)?;
    let bc = scratch.path().join(BITCODE);
    emit_llvm_bc_with_native_kont_table(&core, &ctors, &table, false, &bc)
        .map_err(Error::CodegenBackend)?;
    cc_link(&bc, out, &cfg, RuntimeProfile::NativeBackend)?;
    Ok(())
}
