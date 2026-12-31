//! Read the independent frontend's schemes on stdin. The Rust checker never
//! supplies types, syntax, or resolution inputs to the frontend.
mod store;

use prism::core::{hash_program, typed::interchange};
use prism::driver::{core_of, BuildMode};
use prism::error::SourceMap;
use prism::names::{bare_name, module_of, parse_scoped_escape, var_effect, ScopedEscape};
use prism::scheme_canon::{decode_scheme, display_scheme, schemes_agree};
use prism::sym::Sym;
use prism::types::ty::{EffRow, Type};
use prism::{check_on_in, default_roots, with_prelude, Config};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::Path;
use std::process::ExitCode;

// Checking the tuple with one binder pairing prevents Eq(a) from matching
// Eq(b) just because the two arguments are independently alpha-equivalent.
fn bundle(scheme: &Type, predicates: Vec<Type>) -> Type {
    let mut result = scheme.clone();
    let mut body = &mut result;
    while let Type::Forall(_, inner) | Type::RowForall(_, inner) = body {
        body = inner;
    }
    *body = Type::Tuple(std::iter::once(body.clone()).chain(predicates).collect());
    result
}

// A compiler-local allocation number is not a cross-compiler identity.
// Preserve every occurrence and its binder, refusing ambiguous shadowing.
fn scoped(ty: &Type) -> Result<Type, String> {
    let names = RefCell::new(BTreeMap::new());
    let conflicts = RefCell::new(BTreeSet::new());
    let result = ty.map_rows(&|row| {
        let labels = row.labels().into_iter().cloned().map(|mut l| {
            if let Some(ScopedEscape::Var { name }) = parse_scoped_escape(l.name.as_str()) {
                let key = Sym::from(var_effect(name, 0));
                let previous = names.borrow_mut().insert(key, l.name);
                if previous.is_some_and(|old| old != l.name) {
                    conflicts.borrow_mut().insert(key);
                }
                l.name = key;
            }
            l
        });
        EffRow::canonical(labels, row.tail().clone())
    });
    if conflicts.borrow().is_empty() {
        Ok(result)
    } else {
        Err(format!("ambiguous scoped labels {conflicts:?}"))
    }
}

// The two wire formats differ. Compare alpha-normalized, dependency-closed
// main bodies after verifying and erasing the independent typed module.
fn compare_core(source: &str) -> Result<ExitCode, String> {
    let mut bytes = Vec::new();
    io::stdin()
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    let candidate = interchange::decode_module(&bytes)?.program.core.erase();
    let reference = core_of(source).map_err(|e| format!("{e:?}"))?;
    for core in [reference, candidate] {
        let hashes = hash_program(&core, &BTreeMap::new());
        let (_, digest) = hashes
            .iter()
            .find(|(name, _)| name.as_str() == "main")
            .ok_or("missing main")?;
        println!("{digest}");
    }
    Ok(ExitCode::SUCCESS)
}

// v39 generalized an unused ambient row when define_with stored a resumption.
// Its callback has only Build, which the handler discharges. Require the new
// outer row to be closed and compare every other field with the v39 scheme.
fn checked_reference(name: &str, mut rust: Type, actual: &Type) -> Result<Type, String> {
    if name != "LLVM.Builder.define_with" {
        return Ok(rust);
    }
    if let (Type::RowForall(var, inner), Type::Tuple(new)) = (&mut rust, actual) {
        if let Type::Tuple(old) = inner.as_mut() {
            if let ([Type::Fun(_, row, _)], [Type::Fun(_, EffRow::Empty, _)]) =
                (old.as_mut_slice(), new.as_slice())
            {
                if *row == EffRow::Var(*var) {
                    *row = EffRow::Empty;
                    return Ok(inner.as_ref().clone());
                }
            }
        }
    }
    Err(format!(
        "{name}: expected an open v39 row and a closed current row"
    ))
}

fn main() -> Result<ExitCode, String> {
    let file = env::args().nth(1).ok_or("expected source file")?;
    if env::args().nth(2).as_deref() == Some("--store-example") {
        let (hash, bytes) = store::example();
        fs::write(file, bytes).map_err(|e| e.to_string())?;
        println!("{hash}");
        return Ok(ExitCode::SUCCESS);
    }
    if env::args().nth(2).as_deref() == Some("--decode-store") {
        let bytes = fs::read(&file).map_err(|e| e.to_string())?;
        let decoded = prism::store::codec::decode_def(&bytes).map_err(|e| format!("{e:?}"))?;
        if decoded.rehash().as_ref() != Some(&decoded.contract) {
            return Err("decoded object has a different semantic identity".into());
        }
        println!("{}", decoded.target);
        return Ok(ExitCode::SUCCESS);
    }
    let path = Path::new(&file);
    let entry = path.file_stem().unwrap().to_str().unwrap();
    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
    if env::args().nth(2).as_deref() == Some("--compare-core") {
        return compare_core(&source);
    }
    let roots = default_roots(path.parent().unwrap());
    let full = with_prelude(&source);
    let config = Config::default().with_mode(BuildMode::Test);

    if env::args().nth(2).as_deref() == Some("--diagnostic") {
        let Err(error) = prism::driver::check_validated_on_in(&full, &roots, &config) else {
            println!("accepted");
            return Ok(ExitCode::SUCCESS);
        };
        let offset = SourceMap::new(&full).prelude_len();
        let Some(span) = error
            .primary_span()
            .filter(|s| s.start >= offset && s.end <= full.len())
        else {
            println!("{} outside entry", error.code().as_str());
            return Ok(ExitCode::SUCCESS);
        };
        println!(
            "{} at bytes {}..{}",
            error.code().as_str(),
            span.start - offset,
            span.end - offset
        );
        return Ok(ExitCode::SUCCESS);
    }
    let checked = check_on_in(&full, &roots, &config).map_err(|e| format!("{e:?}"))?;
    if env::args().nth(2).as_deref() == Some("--check") {
        println!("{} declarations", checked.defs.decls.len());
        return Ok(ExitCode::SUCCESS);
    }
    let mut expected = BTreeMap::new();
    for decl in &checked.defs.decls {
        let owner = module_of(&decl.name);
        let key = (owner, bare_name(&decl.name));
        expected.insert(key, decl);
    }
    let mut seen = BTreeSet::new();
    let mut failed = 0;
    for line in io::stdin().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let (name, packet) = line.split_once('\t').ok_or("invalid scheme record")?;
        if !seen.insert(name.to_owned()) {
            return Err(format!("duplicate scheme {name}"));
        }
        let (module, local) = name.rsplit_once('.').ok_or("expected module and name")?;
        let owner = if module == entry || module == "<prelude>" {
            ""
        } else {
            module
        };
        let Some(decl) = expected.get(&(owner, local)) else {
            eprintln!("{name}\tmissing");
            failed += 1;
            continue;
        };
        let predicates = checked
            .dispatch
            .constrained
            .get(&Sym::from(&decl.name))
            .into_iter()
            .flat_map(|s| &s.constraints)
            .map(|c| Type::Con(c.class, vec![c.head.clone()]))
            .collect();
        let rust = bundle(&decl.ty, predicates);
        let actual = decode_scheme(packet)
            .map_err(|e| format!("{name}: {e}"))?
            .ok_or_else(|| format!("{name}: missing scheme"))?;
        let rust = checked_reference(name, rust, &actual)?;
        if !schemes_agree(&scoped(&rust)?, &scoped(&actual)?) {
            failed += 1;
            eprintln!(
                "{name}\t{}\t{}",
                display_scheme(&rust),
                display_scheme(&actual)
            );
        }
    }
    println!(
        "{file}: {}/{} schemes agree",
        seen.len() - failed,
        seen.len()
    );
    Ok(if failed == 0 && !seen.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
