mod wide;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::abi::{idx64, STATIC_CELL, STR_TAG};
use super::emit::{emit_with_isa, escape_str, str_builtin_decls};
use super::isa::{Buf, Cmp, FloatBinOp, FloatIntrinsic, IntOp, Isa, WideIsa};
use prism_core::core::LoweredCore;
use prism_core::types::CtorInfo;

/// Textual MLIR `llvm` dialect syntax, translated to LLVM IR by
/// `mlir-translate --mlir-to-llvmir` with no pass pipeline. Constants are
/// `llvm.mlir.constant` ops. Merges are blocks with one block argument.
struct MlirText;

impl Isa for MlirText {
    fn wide(&self) -> Option<&dyn WideIsa> {
        if super::isa::AGGREGATE_ABI {
            Some(self)
        } else {
            None
        }
    }

    fn const_int(&self, b: &mut Buf, n: i64) -> String {
        let t = b.tmp();
        b.line(&format!("{t} = llvm.mlir.constant({n} : i64) : i64"));
        t
    }

    fn const_float(&self, b: &mut Buf, f: f64) -> String {
        let t = b.tmp();
        // Emit the exact IEEE-754 bit pattern as a hex float. MLIR's FloatAttr
        // rejects `inf`/`nan` (what a decimal format prints for non-finite values),
        // and the hex form is exact for every double (signed zero, subnormals, and
        // the specials included), so the MLIR backend lowers bit-for-bit the same
        // constant the LLVM backend does, which is what float parity requires.
        b.line(&format!(
            "{t} = llvm.mlir.constant(0x{:016X} : f64) : f64",
            f.to_bits()
        ));
        t
    }

    fn fresh_zero(&self, b: &mut Buf) -> String {
        self.const_int(b, 0)
    }

    fn str_lit(&self, b: &mut Buf, dst: &str, idx: usize, _len: usize) {
        let p = b.tmp();
        b.line(&format!("{p} = llvm.mlir.addressof @str{idx} : !llvm.ptr"));
        b.line(&format!("{dst} = llvm.ptrtoint {p} : !llvm.ptr to i64"));
    }

    fn bin(&self, b: &mut Buf, dst: &str, op: IntOp, x: &str, y: &str) {
        b.line(&format!("{dst} = llvm.{} {x}, {y} : i64", op.mnemonic()));
    }

    fn fbin(&self, b: &mut Buf, dst: &str, op: FloatBinOp, x: &str, y: &str) {
        b.line(&format!("{dst} = llvm.{} {x}, {y} : f64", op.mnemonic()));
    }

    fn icmp(&self, b: &mut Buf, dst: &str, pred: Cmp, x: &str, y: &str) {
        b.line(&format!(
            "{dst} = llvm.icmp \"{}\" {x}, {y} : i64",
            pred.icmp_pred()
        ));
    }

    fn fcmp(&self, b: &mut Buf, dst: &str, pred: Cmp, x: &str, y: &str) {
        b.line(&format!(
            "{dst} = llvm.fcmp \"{}\" {x}, {y} : f64",
            pred.fcmp_pred()
        ));
    }

    fn zext(&self, b: &mut Buf, dst: &str, c: &str) {
        b.line(&format!("{dst} = llvm.zext {c} : i1 to i64"));
    }

    fn sitofp(&self, b: &mut Buf, dst: &str, v: &str) {
        b.line(&format!("{dst} = llvm.sitofp {v} : i64 to f64"));
    }

    fn fptosi_sat(&self, b: &mut Buf, dst: &str, v: &str) {
        // Saturating fp->int, bit-identical to the LLVM backend's `llvm.fptosi.sat`
        // (NaN -> 0, out-of-range -> i64::MIN/MAX). The MLIR LLVM dialect has no
        // `fptosi.sat` op, so call the LLVM intrinsic by symbol; `mlir-translate`
        // binds it to the real intrinsic. Declared in `prelude`.
        //
        // HERE BE DRAGONS. This line used to emit a plain `llvm.fptosi`, which is
        // *undefined behavior* for an out-of-range input (e.g. `truncate(1e300)`).
        // The cost of getting it wrong was a multi-hour goose chase, because the
        // symptom hides on every cheap way to test it:
        //   - arm64 does not exploit the poison; only x86_64 does. Docker on Apple
        //     Silicon runs arm64 by default, so every local repro passed. You MUST
        //     `docker run --platform linux/amd64` (or a real x86 box) to see it.
        //   - It only bites under ThinLTO (`cc_link` uses `-flto=thin`): LTO proves
        //     the poison is unreachable and plants a trap. `-O2` without LTO passes.
        //   - The crash is a *trap/segfault after buffered stdout is written but not
        //     flushed*, so the parity harness saw empty native output ("output
        //     diverges, native: \"\"") rather than a value mismatch or a link error.
        //   - The interpreter and the LLVM backend both saturate, so the divergence
        //     is MLIR-only and invisible to the LLVM parity shards and sanitizers.
        // The general rule this cost us: any op here that can emit an LLVM `poison`
        // or trigger UB (fp->int, `udiv`/`urem` by zero, oversized shifts, GEP OOB)
        // MUST match the LLVM backend's well-defined lowering exactly, and MLIR
        // parity has to be exercised on x86_64-under-LTO or it proves nothing.
        b.line(&format!(
            "{dst} = llvm.call @\"llvm.fptosi.sat.i64.f64\"({v}) : (f64) -> i64"
        ));
    }

    fn cast_i2f(&self, b: &mut Buf, dst: &str, v: &str) {
        b.line(&format!("{dst} = llvm.bitcast {v} : i64 to f64"));
    }

    fn cast_f2i(&self, b: &mut Buf, dst: &str, v: &str) {
        b.line(&format!("{dst} = llvm.bitcast {v} : f64 to i64"));
    }

    fn f_intrinsic(&self, b: &mut Buf, dst: &str, op: FloatIntrinsic, a: &str) {
        b.line(&format!(
            "{dst} = llvm.intr.{}({a}) : (f64) -> f64",
            op.name()
        ));
    }

    fn f_call1(&self, b: &mut Buf, dst: &str, sym: &str, a: &str) {
        b.line(&format!("{dst} = llvm.call @{sym}({a}) : (f64) -> f64"));
    }

    fn declare_f(&self, out: &mut String, seen: &mut BTreeSet<String>, sym: &str) {
        if seen.insert(sym.to_string()) {
            writeln!(out, "llvm.func @{sym}(f64) -> f64").unwrap();
        }
    }

    fn fneg(&self, b: &mut Buf, dst: &str, x: &str) {
        b.line(&format!("{dst} = llvm.fneg {x} : f64"));
    }

    fn inttoptr(&self, b: &mut Buf, dst: &str, v: &str) {
        b.line(&format!("{dst} = llvm.inttoptr {v} : i64 to !llvm.ptr"));
    }

    fn ptrtoint(&self, b: &mut Buf, dst: &str, p: &str) {
        b.line(&format!("{dst} = llvm.ptrtoint {p} : !llvm.ptr to i64"));
    }

    fn alloca_word(&self, b: &mut Buf, dst: &str) {
        let n = self.const_int(b, 1);
        b.line(&format!(
            "{dst} = llvm.alloca {n} x i64 : (i64) -> !llvm.ptr"
        ));
    }

    fn gep(&self, b: &mut Buf, dst: &str, p: &str, off: i64) {
        b.line(&format!(
            "{dst} = llvm.getelementptr {p}[{off}] : (!llvm.ptr) -> !llvm.ptr, i8"
        ));
    }

    fn load(&self, b: &mut Buf, dst: &str, p: &str) {
        b.line(&format!("{dst} = llvm.load {p} : !llvm.ptr -> i64"));
    }

    fn store(&self, b: &mut Buf, v: &str, p: &str) {
        b.line(&format!("llvm.store {v}, {p} : i64, !llvm.ptr"));
    }

    fn call(&self, b: &mut Buf, dst: &str, f: &str, args: &[String]) {
        b.line(&format!(
            "{dst} = llvm.call @{f}({}) : ({}) -> i64",
            args.join(", "),
            i64s(args.len())
        ));
    }

    fn call_ptr(&self, b: &mut Buf, dst: &str, f: &str, args: &[String]) {
        b.line(&format!(
            "{dst} = llvm.call @{f}({}) : ({}) -> !llvm.ptr",
            args.join(", "),
            i64s(args.len())
        ));
    }

    fn call_void(&self, b: &mut Buf, f: &str, args: &[String]) {
        b.line(&format!(
            "llvm.call @{f}({}) : ({}) -> ()",
            args.join(", "),
            i64s(args.len())
        ));
    }

    fn musttail_call(&self, b: &mut Buf, dst: &str, f: &str, args: &[String]) {
        b.line(&format!(
            "{dst} = llvm.call musttail @{f}({}) : ({}) -> i64",
            args.join(", "),
            i64s(args.len())
        ));
    }

    fn printf_str(&self, b: &mut Buf, p: &str) {
        Self::printf(b, "fmt_s", p, "!llvm.ptr");
    }

    fn jump(&self, b: &mut Buf, l: &str) {
        b.line(&format!("llvm.br ^{l}"));
    }

    fn cond_br(&self, b: &mut Buf, c: &str, lt: &str, lf: &str) {
        b.line(&format!("llvm.cond_br {c}, ^{lt}, ^{lf}"));
    }

    fn switch(&self, b: &mut Buf, v: &str, default: &str, cases: &[(i64, String)]) {
        let parts: Vec<String> = cases.iter().map(|(n, l)| format!("{n}: ^{l}")).collect();
        b.line(&format!(
            "llvm.switch {v} : i64, ^{default} [{}]",
            parts.join(", ")
        ));
    }

    fn unreachable(&self, b: &mut Buf) {
        b.line("llvm.unreachable");
    }

    fn ret(&self, b: &mut Buf, v: &str) {
        b.line(&format!("llvm.return {v} : i64"));
    }

    fn open_entry(&self, b: &mut Buf) {
        // The entry block is implicit in the llvm.func signature.
        b.cur = "entry".into();
    }

    fn open_block(&self, b: &mut Buf, l: &str) {
        b.open(&format!("^{l}:"), l);
    }

    fn jump_merge(&self, b: &mut Buf, l: &str, v: &str) {
        b.line(&format!("llvm.br ^{l}({v} : i64)"));
    }

    fn open_merge(&self, b: &mut Buf, l: &str, dst: &str, _preds: &[(String, String)]) {
        b.open(&format!("^{l}({dst}: i64):"), l);
    }

    fn fn_define(&self, name: &str, params: &[String]) -> String {
        let ps: Vec<String> = params.iter().map(|p| format!("{p}: i64")).collect();
        format!("llvm.func @{name}({}) -> i64 {{\n", ps.join(", "))
    }

    fn fn_close(&self) -> String {
        "}\n".into()
    }

    fn prelude(&self, out: &mut String, seen: &mut BTreeSet<String>) {
        // The fixed runtime declarations. Some (the `taq` ops) also reach the
        // per-use declares below, so each is registered in `seen` to keep the
        // textual module from declaring a symbol twice (which fails to verify).
        const FIXED: &[&str] = &[
            "llvm.func @printf(!llvm.ptr, ...) -> i32",
            "llvm.func @prism_alloc(i64) -> !llvm.ptr",
            "llvm.func @prism_apply_error()",
            "llvm.func @prism_match_error()",
            "llvm.func @prism_fatal(i64)",
            "llvm.func @prism_error_int(i64)",
            "llvm.func @prism_rc_inc(i64)",
            "llvm.func @prism_rc_dec(i64)",
            "llvm.func @prism_reuse_token(i64) -> i64",
            "llvm.func @prism_reuse_alloc(i64, i64) -> !llvm.ptr",
            "llvm.func @prism_ref_new(i64) -> i64",
            "llvm.func @prism_ref_get(i64) -> i64",
            "llvm.func @prism_ref_set(i64, i64)",
            "llvm.func @prism_effop_alloc()",
            "llvm.func @prism_drive_step()",
            "llvm.func @prism_taq_snoc(i64, i64) -> i64",
            "llvm.func @prism_taq_concat(i64, i64) -> i64",
            "llvm.func @prism_taq_uncons(i64) -> i64",
            "llvm.func @prism_frame_bind(i64, i64, i64) -> i64",
            "llvm.func @prism_frame_handle(i64, i64, i64) -> i64",
            "llvm.func @prism_frame_mask(i64, i64) -> i64",
            "llvm.func @prism_kont_splice(i64, i64) -> i64",
            "llvm.func @prism_drive_enter() -> i64",
            "llvm.func @prism_drive_leave(i64, i64) -> i64",
            "llvm.func @prism_box(i64) -> i64",
            "llvm.func @prism_unbox(i64) -> i64",
            "llvm.func @prism_print_int(i64)",
            "llvm.func @prism_print_float(i64)",
            "llvm.func @prism_print_nl()",
            "llvm.func @prism_prim_read_int() -> i64",
            "llvm.func @prism_prim_read_line() -> i64",
            "llvm.func @prism_prim_rand() -> i64",
            "llvm.func @prism_srand(i64)",
            // The saturating fp->int intrinsic, called by `fptosi_sat`. Quoted
            // because the symbol has dots; `mlir-translate` binds it to the real
            // `@llvm.fptosi.sat.i64.f64` (an unused declaration is harmless).
            "llvm.func @\"llvm.fptosi.sat.i64.f64\"(f64) -> i64",
        ];
        for line in FIXED {
            let name = line
                .split('@')
                .nth(1)
                .and_then(|s| s.split('(').next())
                .unwrap_or("")
                .trim();
            if seen.insert(name.to_string()) {
                out.push_str(line);
                out.push('\n');
            }
        }
        for (sym, arity) in str_builtin_decls() {
            self.declare(out, seen, &sym, arity);
        }
        Self::fmt_global(out, "fmt_s", "%s");
    }

    fn declare(&self, out: &mut String, seen: &mut BTreeSet<String>, sym: &str, arity: usize) {
        if seen.insert(sym.to_string()) {
            writeln!(out, "llvm.func @{sym}({}) -> i64", i64s(arity)).unwrap();
        }
    }

    // A string literal's static cell: the exact heap str-cell shape
    // `{ rc, tag, byte_len, bytes }` with the static rc marker, 8-aligned so
    // the address is a valid cell word. Globals with a non-string element
    // type need an initializer region in the llvm dialect, built here as an
    // insertvalue chain over an undef aggregate.
    fn str_global(&self, out: &mut String, idx: usize, s: &str) {
        let arr = s.len() + 1;
        let cell = format!("!llvm.struct<(i64, i64, i64, !llvm.array<{arr} x i8>)>");
        writeln!(
            out,
            "llvm.mlir.global internal constant @str{idx}() {{alignment = 8 : i64}} : {cell} {{"
        )
        .unwrap();
        writeln!(out, "  %v = llvm.mlir.undef : {cell}").unwrap();
        writeln!(out, "  %rc = llvm.mlir.constant({STATIC_CELL} : i64) : i64").unwrap();
        writeln!(out, "  %tag = llvm.mlir.constant({STR_TAG} : i64) : i64").unwrap();
        writeln!(
            out,
            "  %len = llvm.mlir.constant({} : i64) : i64",
            idx64(s.len())
        )
        .unwrap();
        writeln!(
            out,
            "  %bs = llvm.mlir.constant(\"{}\\00\") : !llvm.array<{arr} x i8>",
            escape_str(s)
        )
        .unwrap();
        writeln!(out, "  %v0 = llvm.insertvalue %rc, %v[0] : {cell}").unwrap();
        writeln!(out, "  %v1 = llvm.insertvalue %tag, %v0[1] : {cell}").unwrap();
        writeln!(out, "  %v2 = llvm.insertvalue %len, %v1[2] : {cell}").unwrap();
        writeln!(out, "  %v3 = llvm.insertvalue %bs, %v2[3] : {cell}").unwrap();
        writeln!(out, "  llvm.return %v3 : {cell}").unwrap();
        writeln!(out, "}}").unwrap();
    }
}

impl MlirText {
    fn printf(b: &mut Buf, fmt: &str, arg: &str, ty: &str) {
        let p = b.tmp();
        b.line(&format!("{p} = llvm.mlir.addressof @{fmt} : !llvm.ptr"));
        let r = b.tmp();
        b.line(&format!(
            "{r} = llvm.call @printf({p}, {arg}) vararg(!llvm.func<i32 (ptr, ...)>) : (!llvm.ptr, {ty}) -> i32"
        ));
    }

    fn fmt_global(out: &mut String, name: &str, s: &str) {
        writeln!(
            out,
            "llvm.mlir.global internal constant @{name}(\"{}\\00\") : !llvm.array<{} x i8>",
            escape_str(s),
            s.len() + 1
        )
        .unwrap();
    }
}

fn i64s(n: usize) -> String {
    vec!["i64"; n].join(", ")
}

/// # Errors
/// Fails when a construct reaches codegen unlowered or unsupported, or when the
/// structural self-check rejects the emitted module.
pub fn emit(core: &LoweredCore, ctors: &BTreeMap<String, CtorInfo>) -> Result<String, String> {
    let text = emit_with_isa(&MlirText, core, ctors)?;
    self_check(&text)?;
    Ok(text)
}

/// Structural self-check, not a verifier: the real one runs downstream in
/// `mlir-translate` (only when the toolchain is installed). This catches gross
/// emission bugs (an unbalanced function body, a call to an undeclared symbol, a
/// `musttail` call that cannot be a tail call) with no external dependency, so a
/// malformed module is a structured error rather than a confusing translator
/// failure or a silent miscompile.
///
/// On rejection the offending module is kept in the temp directory for
/// inspection, mirroring `emit_bitcode` on the LLVM side.
///
/// # Errors
/// Fails on an empty module, an unbalanced brace/paren nesting, a malformed
/// line, a reference to a symbol that is never defined, or a `musttail` call
/// out of tail position or with a prototype unlike its caller's.
fn self_check(text: &str) -> Result<(), String> {
    scan_delimiters_and_symbols(text)
        .and_then(|()| scan_musttail(text))
        .map_err(|e| {
            let kept = super::keep_failed("mlir", text.as_bytes());
            format!("MLIR self-check rejected module, {kept}:\n{e}")
        })
}

fn scan_delimiters_and_symbols(text: &str) -> Result<(), String> {
    if text.trim().is_empty() {
        return Err("empty module".into());
    }

    // `@name` definitions: `llvm.func @f`, `llvm.mlir.global ... @g`. Both
    // forms put the symbol immediately after an `@` token at a fixed position,
    // so a single scan over `@`-prefixed words on definition lines suffices.
    let mut defined: BTreeSet<&str> = BTreeSet::new();
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("llvm.func @") {
            defined.insert(symbol(rest));
        } else if let Some(rest) = t.strip_prefix("llvm.mlir.global") {
            if let Some(at) = rest.find('@') {
                defined.insert(symbol(&rest[at + 1..]));
            }
        }
    }

    // Brace and paren nesting must net to zero and never dip below zero, and
    // every referenced `@symbol` must be defined. Both scans ignore characters
    // inside `"..."` string literals, where delimiters and `@`-bearing hygienic
    // names (e.g. an `unhandled effect get@i@0` message) appear verbatim and are
    // not MLIR tokens.
    let (mut braces, mut parens) = (0i64, 0i64);
    for (n, line) in text.lines().enumerate() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let mut in_str = false;
        let mut escaped = false;
        for (i, ch) in t.char_indices() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_str = false;
                }
                continue;
            }
            match ch {
                '"' => in_str = true,
                '{' => braces += 1,
                '}' => braces -= 1,
                '(' => parens += 1,
                ')' => parens -= 1,
                '@' => {
                    // Skip the definition site itself; a defined name resolves.
                    let name = symbol(&t[i + 1..]);
                    if name.is_empty() {
                        return Err(format!("malformed symbol reference at line {}: {t}", n + 1));
                    }
                    if !defined.contains(name) {
                        return Err(format!(
                            "reference to undefined symbol @{name} at line {}: {t}",
                            n + 1
                        ));
                    }
                }
                _ => {}
            }
            if braces < 0 || parens < 0 {
                return Err(format!("unbalanced delimiter at line {}: {t}", n + 1));
            }
        }
    }
    if braces != 0 || parens != 0 {
        return Err(format!(
            "unbalanced module: brace depth {braces}, paren depth {parens}"
        ));
    }
    Ok(())
}

// `musttail` is a guarantee LLVM refuses to compile rather than break, so the
// emitter must only claim it where it holds: the call's result is returned by
// the very next instruction, and the callee's prototype is the caller's. Every
// emitted function takes and returns `i64` words, so equal prototypes are equal
// arities.
fn scan_musttail(text: &str) -> Result<(), String> {
    let mut enclosing = None;
    let mut lines = text.lines().map(str::trim).enumerate().peekable();
    while let Some((n, t)) = lines.next() {
        if let Some(rest) = t.strip_prefix("llvm.func @") {
            enclosing = t.ends_with('{').then(|| {
                let params = rest.split_once('(').map_or("", |(_, p)| p);
                params
                    .split(')')
                    .next()
                    .unwrap_or("")
                    .matches(": i64")
                    .count()
            });
            continue;
        }
        let Some((dst, call)) = t.split_once(" = llvm.call musttail @") else {
            continue;
        };
        let passed = call
            .rsplit_once(" : (")
            .and_then(|(_, sig)| sig.split_once(')'))
            .map_or(0, |(params, _)| {
                params.split(',').filter(|p| !p.trim().is_empty()).count()
            });
        if enclosing != Some(passed) {
            return Err(format!(
                "musttail call passing {passed} arguments from a function of {} parameters at line {}: {t}",
                enclosing.map_or_else(|| "unknown".into(), |a| a.to_string()),
                n + 1
            ));
        }
        let returned = format!("llvm.return {dst} : i64");
        if lines.peek().map(|(_, next)| *next) != Some(returned.as_str()) {
            return Err(format!(
                "musttail call not followed by a return of its result at line {}: {t}",
                n + 1
            ));
        }
    }
    Ok(())
}

// The symbol name following an `@`: either a quoted `@"a.b.c"` (the name is the
// quoted content, used for symbols like the `llvm.fptosi.sat.i64.f64` intrinsic
// whose dots are legal but whose bare form the reference scan would misparse) or
// a bare leading run of identifier characters (alphanumeric plus `_` and `.`).
// The same reader runs on both definitions and references, so a quoted def and a
// quoted use resolve to the identical key.
fn symbol(rest: &str) -> &str {
    if let Some(after) = rest.strip_prefix('"') {
        let end = after.find('"').unwrap_or(after.len());
        return &after[..end];
    }
    let end = rest
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(rest.len());
    &rest[..end]
}
