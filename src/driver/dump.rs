//! The `dump <phase>` surface: one phase dispatch that renders any pipeline
//! artifact (tokens, ast, types, core, the content hashes and shape digests,
//! the tier, captures, the usage summary, native kont tables, llvm/mlir) as
//! text, plus the two helpers only this surface uses. Split out of the driver so
//! `mod.rs` holds the compile/check/build entry points and this module holds
//! their read-only inspection face. Every external path (`prism::dump`,
//! `crate::dump`, `dump_on`) resolves through the re-export in `mod.rs`, so the
//! split is invisible to callers.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::{self, Write as _};
use std::path::Path;
use std::str::FromStr;

use crate::core::arena_escape::ArenaFacts;
use crate::core::cbpv::calls_in;
use crate::core::fbip::borrow_sigs;
use crate::core::fv::comp as fv_comp;
use crate::core::hash::hex as hash_hex;
use crate::core::traverse::Visit;
#[cfg(feature = "native")]
use crate::core::typed::summary::encode_summaries;
use crate::core::typed::summary::{summarize_counted, FunctionSummary};
use crate::core::{
    captures, core_identity_json, core_to_json, fip_keywords, hash_program, pp_core_pretty,
    scc_groups, shape_digests, Comp, Core, CoreFn, DepGraph, Digest, Hashes, Value,
    HASH_PREFIX_HEX, HASH_SCHEME,
};
use crate::docs::extract_typespans;
use crate::error::{Error, SourceMap};
use crate::hir::{HandlerResidual, NodeRes};
use crate::index::occurrences::extract as extract_occurrences;
use crate::lex::lex;
use crate::names;
use crate::parse::parse;
use crate::resolve::{default_roots, resolve_modules_in, serving_root, Root};
use crate::sym::Sym;
use crate::syntax::ast::{Core as CorePhase, Decl, Expr, Program, Span, S};
use crate::syntax::reflect::parse_unit;
use crate::types::{show_effects, Checked, Dict, Type};
use crate::verify::{check_program, ranking, totality, vc};
use prism_common::format::FormatTag;
use serde::Serialize;
use serde_json::value::RawValue;

#[cfg(feature = "mlir")]
use prism_native::emit_mlir;
#[cfg(feature = "native")]
use prism_native::{
    emit_llvm_with_native_kont_table, lowered_json, native_kont_state_map, post_effect_json,
};

#[cfg(feature = "native")]
use super::build::compiled;
#[cfg(feature = "native")]
use super::cache::SummaryCache;
use super::dump_syntax::SubtreeWriter;
use super::front::{run_front, FrontRequest};
use super::identity::{module_interface, namespace_root_of};
#[cfg(feature = "native")]
use super::identity::{native_kont_table_of, NativeKontIdentityRows};
use super::module_graph::module_graph;
use super::prepared::encode_prepared;
use super::refusals::Refusals;
use super::report::types_section;
use super::timing::{self, Phase, RowExtras};
use super::{
    check_on, elaborated, fbip_core, finish_counted, front_verdict_on, frontend, hash_meta,
    lower_opt, lowered_core, prelude_fn_names, rc_borrow_sigs, stdlib_hash, strip_prelude,
    tooltip_checked_on, typed_effect_facts, typed_effect_plan, typed_tier_explain, Config,
    WireKind, NAMESPACE_FORMAT,
};

/// Format tag shared by all three usage-summary projections (`usage-summary`,
/// `usage-summary-md`, `usage-summary-json`). It heads each rendering and versions
/// the columns so readers can identify the layout.
const USAGE_SUMMARY_FORMAT: FormatTag = FormatTag::new("prism-usage-summary-v1");
// The canonical cell tokens the usage summary reports for a definition, shared by
// every projection so the three can never disagree. `noalloc`/`discipline` come
// from these fixed sets; the TSV bytes are guarded by tests, so the values are
// part of the output contract and defined once here.
const USAGE_NOALLOC_YES: &str = "yes";
const USAGE_NOALLOC_NO: &str = "no";
const USAGE_DISCIPLINE_NONE: &str = "-";
// The usage-summary columns, in order, naming both the TSV/markdown headers and the
// JSON fields.
const USAGE_SUMMARY_COLUMNS: [&str; 5] = ["name", "noalloc", "discipline", "borrow", "row"];

/// One pipeline phase `prism dump` can print. The spelling is the CLI name and
/// round-trips through [`DumpPhase::as_str`] and [`str::parse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DumpPhase {
    Tokens,
    Ast,
    SyntaxTokens,
    SurfaceSyntax,
    SyntaxDiagnostics,
    Types,
    Typespans,
    Occurrences,
    Interface,
    ModuleGraph,
    Hir,
    TcInput,
    ResolvedSyntax,
    TcRejection,
    TcFacts,
    ElabInput,
    Verify,
    Smt,
    Totality,
    Core,
    CoreJson,
    CoreIdentity,
    CoreHash,
    NativeKontTable,
    NativeKontStateMap,
    Shape,
    Dupes,
    Namespace,
    StdlibHash,
    PreparedPrelude,
    Fbip,
    Lowered,
    Tier,
    EffectPlan,
    TierExplain,
    Captures,
    TypeProperties,
    OptimizerFacts,
    UsageSummary,
    UsageSummaryMd,
    UsageSummaryJson,
    #[cfg(feature = "native")]
    PostEffectJson,
    #[cfg(feature = "native")]
    LoweredJson,
    #[cfg(feature = "native")]
    Llvm,
    #[cfg(feature = "mlir")]
    Mlir,
}

impl DumpPhase {
    /// Every phase this build can dump, in `prism dump` help order.
    pub const ALL: &[Self] = &[
        Self::Tokens,
        Self::Ast,
        Self::SyntaxTokens,
        Self::SurfaceSyntax,
        Self::SyntaxDiagnostics,
        Self::Types,
        Self::Typespans,
        Self::Occurrences,
        Self::Interface,
        Self::ModuleGraph,
        Self::Hir,
        Self::TcInput,
        Self::ResolvedSyntax,
        Self::TcRejection,
        Self::TcFacts,
        Self::ElabInput,
        Self::Verify,
        Self::Smt,
        Self::Totality,
        Self::Core,
        Self::CoreJson,
        Self::CoreIdentity,
        Self::CoreHash,
        Self::NativeKontTable,
        Self::NativeKontStateMap,
        Self::Shape,
        Self::Dupes,
        Self::Namespace,
        Self::StdlibHash,
        Self::PreparedPrelude,
        Self::Fbip,
        Self::Lowered,
        Self::Tier,
        Self::EffectPlan,
        Self::TierExplain,
        Self::Captures,
        Self::TypeProperties,
        Self::OptimizerFacts,
        Self::UsageSummary,
        Self::UsageSummaryMd,
        Self::UsageSummaryJson,
        #[cfg(feature = "native")]
        Self::PostEffectJson,
        #[cfg(feature = "native")]
        Self::LoweredJson,
        #[cfg(feature = "native")]
        Self::Llvm,
        #[cfg(feature = "mlir")]
        Self::Mlir,
    ];

    /// The CLI spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tokens => "tokens",
            Self::Ast => "ast",
            Self::SyntaxTokens => "syntax-tokens",
            Self::SurfaceSyntax => "surface-syntax",
            Self::SyntaxDiagnostics => "syntax-diagnostics",
            Self::Types => "types",
            Self::Typespans => "typespans",
            Self::Occurrences => "occurrences",
            Self::Interface => "interface",
            Self::ModuleGraph => "module-graph",
            Self::Hir => "hir",
            Self::TcInput => "tc-input",
            Self::ResolvedSyntax => "resolved-syntax",
            Self::TcRejection => "tc-rejection",
            Self::TcFacts => "tc-facts",
            Self::ElabInput => "elab-input",
            Self::Verify => "verify",
            Self::Smt => "smt",
            Self::Totality => "totality",
            Self::Core => "core",
            Self::CoreJson => "core-json",
            Self::CoreIdentity => "core-identity",
            Self::CoreHash => "core-hash",
            Self::NativeKontTable => "native-kont-table",
            Self::NativeKontStateMap => "native-kont-state-map",
            Self::Shape => "shape",
            Self::Dupes => "dupes",
            Self::Namespace => "namespace",
            Self::StdlibHash => "stdlib-hash",
            Self::PreparedPrelude => "prepared-prelude",
            Self::Fbip => "fbip",
            Self::Lowered => "lowered",
            Self::Tier => "tier",
            Self::EffectPlan => "effect-plan",
            Self::TierExplain => "tier-explain",
            Self::TypeProperties => "type-properties",
            Self::Captures => "captures",
            Self::OptimizerFacts => "optimizer-facts",
            Self::UsageSummary => "usage-summary",
            Self::UsageSummaryMd => "usage-summary-md",
            Self::UsageSummaryJson => "usage-summary-json",
            #[cfg(feature = "native")]
            Self::PostEffectJson => "post-effect-json",
            #[cfg(feature = "native")]
            Self::LoweredJson => "lowered-json",
            #[cfg(feature = "native")]
            Self::Llvm => "llvm",
            #[cfg(feature = "mlir")]
            Self::Mlir => "mlir",
        }
    }
}

impl fmt::Display for DumpPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A phase name this build cannot dump.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("unknown phase {0}")]
pub struct UnknownPhase(pub String);

impl FromStr for DumpPhase {
    type Err = UnknownPhase;

    fn from_str(name: &str) -> Result<Self, UnknownPhase> {
        Self::ALL
            .iter()
            .copied()
            .find(|phase| phase.as_str() == name)
            .ok_or_else(|| UnknownPhase(name.to_string()))
    }
}

// Serialize a seam document to pretty JSON, propagating a serialization failure
// as a dump error. These envelopes are versioned artifacts consumers parse; an
// empty string on failure would read as a valid (empty) dump.
fn pretty_json<T: Serialize>(doc: &T) -> Result<String, Error> {
    JsonLayout::Pretty.encode(doc)
}

#[derive(Clone, Copy)]
pub(super) enum JsonLayout {
    Pretty,
    Compact,
}

impl JsonLayout {
    pub(super) fn encode(self, doc: &impl Serialize) -> Result<String, Error> {
        match self {
            Self::Pretty => serde_json::to_string_pretty(doc),
            Self::Compact => serde_json::to_string(doc),
        }
        .map_err(|e| Error::CodegenDump(e.to_string()))
    }
}

/// # Errors
/// Fails on front-end errors or an unknown phase name.
pub fn dump(phase: DumpPhase, src: &str) -> Result<String, Error> {
    dump_at(phase, src, Path::new("."))
}

// Inline both hops on wasm so fixed browser requests discard unused dump phases.
/// Like [`dump`], resolving any module imports relative to `base`.
///
/// # Errors
/// Fails on front-end errors or an unknown phase name.
#[cfg_attr(target_arch = "wasm32", inline(always), allow(clippy::inline_always))]
pub fn dump_at(phase: DumpPhase, src: &str, base: &Path) -> Result<String, Error> {
    dump_on(phase, src, &default_roots(base), &Config::from_env())
}

/// Like [`dump_at`], but against an explicit module search path.
///
/// # Errors
/// Fails on front-end errors or an unknown phase name.
#[allow(clippy::too_many_lines)]
#[cfg_attr(target_arch = "wasm32", inline(always), allow(clippy::inline_always))]
pub fn dump_on(phase: DumpPhase, src: &str, roots: &[Root], cfg: &Config) -> Result<String, Error> {
    match phase {
        DumpPhase::Tokens => {
            let (t, _) = lex(src)?;
            Ok(t.iter()
                .map(|(_, t, _)| format!("{t:?}"))
                .collect::<Vec<_>>()
                .join(" "))
        }
        DumpPhase::Ast => Ok(format!("{:#?}", parse(src)?.program)),
        // The two versioned syntax seams (see `dump_syntax`): the token-stream
        // export a Prism-written lexer/layout pass is diffed against, and the
        // ordered semantic surface-AST export a Prism-written parser is diffed
        // against. Deterministic, self-contained JSON, refusing malformed input.
        DumpPhase::SyntaxTokens => super::dump_syntax::syntax_tokens(src),
        DumpPhase::SurfaceSyntax => super::dump_syntax::surface_syntax(src, JsonLayout::Pretty),
        // The syntax-boundary diagnostics export: every lex/parse refusal (or
        // the empty list on acceptance) as a versioned artifact a Prism-written
        // front end is diffed against. Never fails: refusal IS the payload.
        DumpPhase::SyntaxDiagnostics => Ok(super::dump_syntax::dump_syntax_diagnostics(src)),
        DumpPhase::Types => Ok(types_section(&check_on(src, roots)?)),
        DumpPhase::TypeProperties => {
            let (program, checked) = tooltip_checked_on(src, roots, cfg)?;
            Ok(checked.properties(&program).render(|name| {
                checked
                    .defs
                    .data
                    .get(name)
                    .map(|d| d.evidence.variance.as_slice())
            }))
        }
        DumpPhase::Typespans => {
            let (program, checked) = tooltip_checked_on(src, roots, cfg)?;
            extract_typespans(src, &program, &checked)?
                .to_json()
                .map_err(|error| Error::CodegenDump(error.to_string()))
        }
        // Every resolved reference, taken from the renamer rather than a second
        // walk: the goto-definition relation, and reversed, find-references.
        DumpPhase::Occurrences => extract_occurrences(src, roots)?
            .to_json()
            .map_err(|error| Error::CodegenDump(error.to_string())),
        DumpPhase::Interface => {
            let entry = SourceMap::new(src).user();
            module_interface(entry, src, roots)?
                .to_json()
                .map_err(|e| Error::CodegenDump(e.to_string()))
        }
        DumpPhase::ModuleGraph => module_graph(src, roots)?
            .to_json()
            .map_err(|e| Error::CodegenDump(e.to_string())),
        // The checked-HIR fixture: the stable boundary a Prism-written
        // typechecker/elaborator can be diffed against. Per-declaration schemes
        // and effect rows plus, for every node the checker recorded a fact for,
        // its resolution, dictionary evidence, numeric lane, and zonked type, as
        // versioned deterministic JSON.
        DumpPhase::Hir => hir_fixture(&check_on(src, roots)?),
        // The resolved-program boundary a Prism-written front end starts from.
        // The declaration interface the checker reads (datatypes and
        // their constructor layouts, effects and operation grades, classes,
        // instances, and functions with their parameter lists and body NodeId),
        // as versioned deterministic JSON. Structural shape comes from the
        // resolved surface program; declared types come from the checked tables
        // (rendered with the same deterministic `Type::show` the HIR fixture uses).
        // Companion to `tc-facts`; together they form `elab-input`.
        DumpPhase::TcInput => {
            let (program, checked) = tooltip_checked_on(src, roots, cfg)?;
            declarations_document(&program, &checked, src, None, JsonLayout::Pretty)
        }
        // The traversable-body seam a Prism-written checker walks: each user
        // function's resolved Core-phase body as a node-id-carrying tree. Every
        // node's id is the `tc-facts` join key, so structure comes from here and
        // type/resolution facts from there. Complements the declaration index
        // (`tc-input`) and the node facts (`tc-facts`) without folding the tree
        // into either.
        DumpPhase::ResolvedSyntax => {
            let (program, _checked) = tooltip_checked_on(src, roots, cfg)?;
            let user = SourceMap::new(src).user();
            resolved_document(
                &program,
                user,
                "",
                SourceMap::new(src).prelude_len(),
                JsonLayout::Pretty,
            )
        }
        // The checker's verdict as an artifact, for the program it refused as
        // much as for the one it accepted. Every other front-end seam requires
        // acceptance, so a Prism-written checker can be diffed on what this
        // compiler admits and never on what it rejects. This carries the
        // resolved tree desugar built before typechecking, plus the refusal's
        // stable code, owning phase, and primary span, which is the negative
        // half of that comparison.
        DumpPhase::TcRejection => {
            let (program, verdict) = front_verdict_on(src, roots, cfg)?;
            let map = SourceMap::new(src);
            let (user, base) = (map.user(), map.prelude_len());
            let doc = TcRejection {
                schema: TC_REJECTION_SCHEMA,
                compiler: COMPILER_VERSION,
                status: if verdict.is_some() {
                    TC_STATUS_REJECTED
                } else {
                    TC_STATUS_ACCEPTED
                },
                error: verdict.as_ref().map(|error| rejection_row(error, base)),
                source: ResolvedSource {
                    digest: hash_hex(user).to_string(),
                    text: user.to_string(),
                },
                functions: resolved_syntax_body(&program, src),
            };
            pretty_json(&doc)
        }
        // The checker's output facts as the versioned front-end seam.
        // Per-declaration principal schemes and effect rows, and every per-node
        // fact checking recorded (resolution, dictionary evidence, numeric lane,
        // zonked type, handler residual). Shares the HIR fixture's node/decl
        // rendering so the two can never disagree; the envelope is the stable
        // front-end boundary a Prism typechecker is diffed against.
        DumpPhase::TcFacts => {
            let (_program, checked) = tooltip_checked_on(src, roots, cfg)?;
            let doc = TcFacts {
                schema: TC_FACTS_SCHEMA,
                compiler: COMPILER_VERSION,
                body: tc_facts_body(&checked),
            };
            pretty_json(&doc)
        }
        // The elaborator's input boundary, composing the resolved
        // declarations (`tc-input`) with the checker facts (`tc-facts`) a Prism
        // elaborator consumes to emit Core. One envelope so a front end reads both
        // halves from a single deterministic export.
        DumpPhase::ElabInput => {
            let (program, checked) = tooltip_checked_on(src, roots, cfg)?;
            let doc = ElabInput {
                schema: ELAB_INPUT_SCHEMA,
                compiler: COMPILER_VERSION,
                input: tc_input_body(&program, &checked, src, None),
                facts: tc_facts_body(&checked),
            };
            pretty_json(&doc)
        }
        // The module's verification interface (logical declarations and
        // contract summaries with digests). Runs the solver-free logical checker
        // on the resolved surface program; a malformed contract is a source error.
        DumpPhase::Verify => {
            let program = resolve_modules_in(parse_unit(src)?, roots)?;
            Ok(check_program(&program)?.render())
        }
        // The verification conditions, one canonical SMT query per
        // postcondition, then the termination ranking obligations of every
        // `total fn` with a `decreases` measure, under distinct banners so the two
        // certificate families stay separate. Solver-free.
        DumpPhase::Smt => {
            let program = resolve_modules_in(parse_unit(src)?, roots)?;
            Ok(vc::render(&program)? + &ranking::render_smt(&program))
        }
        // Per-function totality status (checked-trivial, checked-structural,
        // trusted assumption, or pending with a precise reason). Solver-free.
        DumpPhase::Totality => {
            let program = resolve_modules_in(parse_unit(src)?, roots)?;
            Ok(totality::render(&program))
        }
        DumpPhase::Core => {
            let (_, _, core) = frontend(src, roots, cfg)?;
            Ok(pp_core_pretty(&strip_prelude(
                core.into_core(),
                &prelude_fn_names()?,
            )))
        }
        DumpPhase::CoreJson => {
            let (_, _, core) = frontend(src, roots, cfg)?;
            Ok(core_to_json(&core))
        }
        // The identity inputs of the entry file's own definitions: pre-optimizer
        // Core tagged by the identifiers the content hash commits to, each
        // definition's dictionary arity and elaboration metadata, and the content
        // hashes of everything it depends on. `core-json` cannot serve this: it
        // renders optimized Core in the Lean model's vocabulary and carries
        // neither the dictionary arity nor the metadata, so a reader of it cannot
        // reproduce a hash. This artifact is exactly what `hash_group` consumes,
        // so a program that reads it can recompute the same digests.
        DumpPhase::CoreIdentity => {
            let (program, checked, core) = elaborated(src, roots)?;
            let metas = hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program));
            let hashes = hash_program(&core, &metas);
            Ok(core_identity(&core, &metas, &hashes, &prelude_fn_names()?))
        }
        DumpPhase::CoreHash => {
            let (program, checked, core) = elaborated(src, roots)?;
            let hashes = hash_program(
                &core,
                &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
            );
            let mut names: Vec<&Sym> = hashes.keys().collect();
            names.sort_by_key(|s| s.as_str());
            let mut out = String::new();
            for name in names {
                writeln!(
                    out,
                    "{}  {}",
                    &hashes[name][..HASH_PREFIX_HEX],
                    name.as_str()
                )
                .unwrap();
            }
            Ok(out)
        }
        // The native kont reverse-table precursor: the deterministic map a
        // native suspendable build must emit so a saved native frame can name its
        // code by definition hash rather than by a raw function pointer.
        DumpPhase::NativeKontTable => {
            #[cfg(feature = "native")]
            {
                let (program, checked, core) = elaborated(src, roots)?;
                let hashes = hash_program(
                    &core,
                    &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
                );
                native_kont_table_of(&hashes, roots, cfg, NativeKontIdentityRows::Portable)
            }
            #[cfg(not(feature = "native"))]
            {
                Err(Error::CodegenDump(
                    "dump native-kont-table requires the native feature".to_string(),
                ))
            }
        }
        DumpPhase::NativeKontStateMap => {
            #[cfg(feature = "native")]
            {
                let (program, checked, core) = elaborated(src, roots)?;
                let hashes = hash_program(
                    &core,
                    &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
                );
                let table =
                    native_kont_table_of(&hashes, roots, cfg, NativeKontIdentityRows::Portable)?;
                native_kont_state_map(&core, &table).map_err(Error::CodegenDump)
            }
            #[cfg(not(feature = "native"))]
            {
                Err(Error::CodegenDump(
                    "dump native-kont-state-map requires the native feature".to_string(),
                ))
            }
        }
        // Structural shape digests of the file's datatypes and effects (prelude
        // included, like `core-hash` shows prelude fns). One line per declaration.
        DumpPhase::Shape => {
            let (program, _, _) = frontend(src, roots, cfg)?;
            let shapes = shape_digests(&program.types, &program.effects);
            let mut out = String::new();
            for (name, h) in &shapes {
                writeln!(out, "{}  {name}", &h[..HASH_PREFIX_HEX]).unwrap();
            }
            Ok(out)
        }
        // Structural duplicates: definitions that hash identically are the same
        // behavior under different names (a user `fact` and the prelude
        // `factorial`, say). One line per group of clones, `<hash>  a, b, c`.
        DumpPhase::Dupes => {
            let (program, checked, core) = elaborated(src, roots)?;
            let hashes = hash_program(
                &core,
                &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
            );
            let mut by_hash: BTreeMap<&str, Vec<&Sym>> = BTreeMap::new();
            for (sym, h) in &hashes {
                by_hash.entry(h.as_str()).or_default().push(sym);
            }
            let mut groups: Vec<(&&str, &Vec<&Sym>)> =
                by_hash.iter().filter(|(_, v)| v.len() > 1).collect();
            groups.sort_by_key(|(_, v)| v.iter().map(|s| s.as_str()).min().unwrap_or(""));
            let mut out = String::new();
            for (h, members) in groups {
                let mut names: Vec<&str> = members.iter().map(|s| s.as_str()).collect();
                names.sort_unstable();
                writeln!(out, "{}  {}", &h[..HASH_PREFIX_HEX], names.join(", ")).unwrap();
            }
            if out.is_empty() {
                out.push_str("no structural duplicates\n");
            }
            Ok(out)
        }
        // The two-layer store shape as a read-only export, wrapped in the one wire
        // envelope: a header of the hash scheme tag, the kind (`def`,
        // this being the store's definition layer), and the contract digest (the
        // namespace's own Merkle root), plus the export layout version and the
        // producing compiler version, so a persisted export is self-describing
        // about its format and its content address from the first bytes. Each
        // definition carries its content hash, the anonymous layer (the direct
        // dependency hashes, names erased, which is what the hash actually commits
        // to), and the metadata layer (the human name and inferred type). Docs and
        // spans belong to the metadata layer too and join it when the on-disk
        // store lands.
        DumpPhase::Namespace => {
            let (program, checked, core) = elaborated(src, roots)?;
            let hashes = hash_program(
                &core,
                &hash_meta(&checked, &borrow_sigs(&program), &fip_keywords(&program)),
            );
            let graph = DepGraph::of(&core);
            let types: BTreeMap<&str, String> = checked
                .defs
                .decls
                .iter()
                .map(|d| (d.name.as_str(), d.ty.show()))
                .collect();
            let mut names: Vec<&Sym> = hashes.keys().collect();
            names.sort_by_key(|s| s.as_str());
            let entries: Vec<serde_json::Value> = names
                .iter()
                .map(|name| {
                    let mut deps: Vec<&str> = graph
                        .direct_deps(**name)
                        .iter()
                        .filter_map(|d| hashes.get(d).map(Digest::as_str))
                        .collect();
                    deps.sort_unstable();
                    serde_json::json!({
                        "hash": hashes[name],
                        "meta": { "name": name.as_str(), "type": types.get(name.as_str()) },
                        "anon": { "deps": deps },
                    })
                })
                .collect();
            // The one envelope header: scheme tag, kind, contract
            // digest, then the body. This export is the store's `def` layer, so
            // its kind is `def`; its contract digest is the namespace's own root,
            // a Merkle fold over the sorted `name -> content-hash` entries (the
            // same fold `stdlib_hash` uses), so the digest moves under any content
            // change and is checkable before the body is read.
            let contract = namespace_root_of(&program, &checked, &core)?;
            let doc = serde_json::json!({
                "envelope": {
                    "scheme": HASH_SCHEME,
                    "kind": WireKind::Def.tag(),
                    "contract": contract,
                    "format": NAMESPACE_FORMAT,
                    "compiler": env!("CARGO_PKG_VERSION"),
                },
                "defs": entries,
            });
            pretty_json(&doc)
        }
        // The prepared prelude (`super::prepared`): the stdlib fingerprint as
        // the table the binary embeds, always elaborated from scratch here so a
        // regeneration can never copy a stale table forward. Ignores `src` and
        // `roots` like `stdlib-hash`. The CLI prints the text with a final
        // newline of its own, so the last line is left open here and the
        // written file is exactly the table.
        DumpPhase::PreparedPrelude => {
            let mut text = encode_prepared(&stdlib_hash()?);
            text.pop();
            Ok(text)
        }
        // The whole standard library's fingerprint. Ignores `src`/`roots`: the
        // stdlib is embedded, so the file argument is only a CLI placeholder.
        DumpPhase::StdlibHash => {
            let h = stdlib_hash()?;
            let mut out = String::new();
            writeln!(out, "scheme    {}", h.scheme).unwrap();
            writeln!(out, "version   {}", h.version).unwrap();
            writeln!(out, "root      {}", h.root).unwrap();
            let mut defs: Vec<&Sym> = h.defs.keys().collect();
            defs.sort_by_key(|s| s.as_str());
            for name in defs {
                writeln!(
                    out,
                    "def   {}  {}",
                    &h.defs[name][..HASH_PREFIX_HEX],
                    name.as_str()
                )
                .unwrap();
            }
            for (name, dg) in &h.shapes {
                writeln!(out, "shape {}  {name}", &dg[..HASH_PREFIX_HEX]).unwrap();
            }
            for (name, dg) in &h.classes {
                writeln!(out, "class {}  {name}", &dg[..HASH_PREFIX_HEX]).unwrap();
            }
            for (name, dg) in &h.instances {
                writeln!(out, "inst  {}  {name}", &dg[..HASH_PREFIX_HEX]).unwrap();
            }
            Ok(out)
        }
        DumpPhase::Fbip => Ok(pp_core_pretty(&fbip_core(src, roots, cfg)?)),
        DumpPhase::Lowered => {
            let (_, lowered, _, _) = lowered_core(src, roots, cfg)?;
            Ok(pp_core_pretty(&lowered))
        }
        DumpPhase::Tier => {
            let strategy = typed_effect_facts(src, roots, cfg)?;
            Ok(format!("{strategy}\n"))
        }
        DumpPhase::EffectPlan => typed_effect_plan(src, roots, cfg),
        DumpPhase::TierExplain => typed_tier_explain(src, roots, cfg),
        // Closure-capture facts: for each of the program's own lambdas and
        // thunks, the bindings it closes over and the scoped operations it
        // performs, each classified portable / nonportable / unknown for a move
        // across a suspend boundary. Diagnostic only; changes no output.
        DumpPhase::Captures => {
            let (program, checked, core) = elaborated(src, roots)?;
            let prelude = prelude_fn_names()?;
            let user_fns: Vec<&CoreFn> = core
                .fns
                .iter()
                .filter(|f| !prelude.contains(&f.name))
                .collect();
            let code_names: BTreeSet<Sym> = user_fns
                .iter()
                .map(|f| f.name)
                .filter(|n| !names::is_synthesized(n.as_str()))
                .collect();
            let decl_ty: BTreeMap<Sym, Type> = checked
                .defs
                .decls
                .iter()
                .map(|d| (Sym::new(&d.name), d.ty.clone()))
                .collect();
            Ok(captures::render(&captures::facts(
                &checked.properties(&program),
                &user_fns,
                &code_names,
                &decl_ty,
            )))
        }
        // The optimizer's per-function fact sheet over optimized pre-lowering
        // Core: for each of the program's own definitions, its size, how many of
        // its calls resolve to a known head versus go through a computed
        // function, which definitions it calls directly, and what shape of
        // result its tail produces. Every `unknown:` result names the first
        // construct that made the fact unrecoverable, so a reader sees why a
        // rewrite could not fire, not just that it did not. Each row also
        // carries the interprocedural summary computed over verified typed
        // Core: result shape, checked effect row, allocation bound, closure
        // capture state, invoked-callable parameter slots, and collection
        // cardinality. Diagnostic only; changes no output.
        DumpPhase::OptimizerFacts => {
            let front = run_front(src, roots, cfg, FrontRequest::Full)?;
            let fusion = front.fusion_refusals();
            let (program, checked, core, typed, env) = front.into_typed_pre();
            let (summaries, stats) = summarize_counted(typed.functions());
            // Scalability counters on stderr only, so the pinned dump schema
            // and the stored byte-identity check never see them.
            if cfg.flags().opt_stats {
                eprintln!(
                    "summaries: {} functions, {} components ({} recursive), {} rounds, {} transfers",
                    stats.functions,
                    stats.components,
                    stats.recursive,
                    stats.rounds,
                    stats.transfers
                );
            }
            // The encoded table is durably stored and, on a warm key, checked
            // byte-for-byte against the stored copy: recomputation must be
            // invisible, and a divergence fails the dump loudly.
            #[cfg(feature = "native")]
            if let Some(cache) = SummaryCache::for_subject(src, roots, cfg)? {
                cache.reconcile(&encode_summaries(&summaries))?;
            }
            let sigs = rc_borrow_sigs(&program, &checked, &core, cfg)?;
            let lowered = lower_opt(typed, &env, &checked.defs.ctors, &checked.op_grades(), cfg)?;
            let (finished, mut refusals) = finish_counted(lowered, &sigs, cfg)?;
            refusals.fusion = fusion;
            let core = strip_prelude(core.into_core(), &prelude_fn_names()?);
            optimizer_facts(&core, &summaries, refusals, finished.core().arena_facts())
        }
        // One row per top-level definition of the usage facts the compiler already
        // holds: the allocation certificate, the fip/fbip discipline, the
        // per-parameter borrow mask, and the effect row, headed by the format and
        // the whole-program lowering tier. Three projections share one row
        // computation so they can never disagree: the TSV machine format (pinned by
        // tests), a human-readable Markdown table, and a JSON document.
        DumpPhase::UsageSummary => {
            let (rows, tier) = usage_summary_data(src, roots, cfg)?;
            Ok(usage_summary_tsv(&rows, &tier))
        }
        DumpPhase::UsageSummaryMd => {
            let (rows, tier) = usage_summary_data(src, roots, cfg)?;
            Ok(usage_summary_md(&rows, &tier))
        }
        DumpPhase::UsageSummaryJson => {
            let (rows, tier) = usage_summary_data(src, roots, cfg)?;
            usage_summary_json(&rows, &tier)
        }
        #[cfg(feature = "native")]
        DumpPhase::PostEffectJson => {
            let (checked, core, ctors, _) = lowered_core(src, roots, cfg)?;
            let pure = checked
                .defs
                .decls
                .iter()
                .filter(|decl| decl.pure)
                .map(|decl| decl.name.as_str())
                .collect();
            post_effect_json(&core, &ctors, &pure)
                .map_err(|error| Error::CodegenDump(error.to_string()))
        }
        #[cfg(feature = "native")]
        DumpPhase::LoweredJson => {
            let (_, core, ctors, _) = compiled(src, roots, cfg)?;
            lowered_json(&core, &ctors).map_err(|error| Error::CodegenDump(error.to_string()))
        }
        #[cfg(feature = "native")]
        DumpPhase::Llvm => {
            let (_, core, ctors, hashes) = compiled(src, roots, cfg)?;
            let native_kont_table =
                native_kont_table_of(&hashes, roots, cfg, NativeKontIdentityRows::Portable)?;
            emit_llvm_with_native_kont_table(
                &core,
                &ctors,
                &native_kont_table,
                cfg.flags().native_kont_frames,
            )
            .map_err(Error::CodegenDump)
        }
        #[cfg(feature = "mlir")]
        DumpPhase::Mlir => {
            let (_, core, ctors, _) = compiled(src, roots, cfg)?;
            emit_mlir(&core, &ctors).map_err(Error::CodegenDump)
        }
    }
}

// One row of the usage summary: the facts the compiler already holds for a single
// top-level definition, as canonical string cells shared verbatim by every
// projection so the TSV, markdown, and JSON renderings can never diverge.
struct UsageRow {
    name: String,
    noalloc: &'static str,
    discipline: String,
    borrow: String,
    row: String,
}

// The JSON projection: the format tag and whole-program tier, then the rows as
// objects keyed by the shared column names. Borrowed from the `UsageRow` cells so
// the values are identical to the TSV and markdown projections.
#[derive(Serialize)]
struct UsageSummaryJson<'a> {
    format: &'a FormatTag,
    tier: &'a str,
    definitions: Vec<UsageDefJson<'a>>,
}

#[derive(Serialize)]
struct UsageDefJson<'a> {
    name: &'a str,
    noalloc: &'a str,
    discipline: &'a str,
    borrow: &'a str,
    row: &'a str,
}

// The single fact source behind all three usage projections. Elaborates `src`,
// resolves the whole-program lowering tier, and builds the name-sorted rows of the
// facts the compiler already holds: the allocation certificate (`Decl::no_alloc`),
// the fip/fbip discipline (`Decl::fip`), the per-parameter borrow mask
// (`borrow_sigs`), and the checked effect row. Every fact is read from its
// canonical source, none re-derived. Rows are scoped to the program's own
// definitions: the entry file's root module plus every module a `Dir` root
// serves. Definitions pulled from the standard library or a dependency bundle
// are excluded, so a package's committed summary drifts only when the package's
// own source changes, never when an imported library's does.
fn usage_summary_data(
    src: &str,
    roots: &[Root],
    cfg: &Config,
) -> Result<(Vec<UsageRow>, String), Error> {
    let (program, checked, core) = elaborated(src, roots)?;
    let tier = typed_effect_facts(src, roots, cfg)?;
    let prelude = prelude_fn_names()?;
    let mut foreign_modules: BTreeMap<String, bool> = BTreeMap::new();
    let mut own: BTreeSet<Sym> = BTreeSet::new();
    for f in &core.fns {
        let name = f.name.as_str();
        if prelude.contains(&f.name) || names::is_synthesized(name) {
            continue;
        }
        let module = names::module_of(name);
        let foreign = if module.is_empty() {
            false
        } else if let Some(&cached) = foreign_modules.get(module) {
            cached
        } else {
            let served = serving_root(module, roots)?;
            let foreign = !matches!(served, Some(Root::Dir(_)));
            foreign_modules.insert(module.to_string(), foreign);
            foreign
        };
        if !foreign {
            own.insert(f.name);
        }
    }
    Ok((usage_rows(&program, &checked, &own), tier.to_string()))
}

// The shared, name-sorted rows: one per own (non-prelude, non-synthesized)
// definition, each cell read from its canonical source.
fn usage_rows(
    program: &Program<CorePhase>,
    checked: &Checked,
    own: &BTreeSet<Sym>,
) -> Vec<UsageRow> {
    let sigs = borrow_sigs(program);
    let decls: BTreeMap<&str, &Decl<CorePhase>> =
        program.fns.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut rows: Vec<UsageRow> = Vec::new();
    for info in &checked.defs.decls {
        let name = info.name.as_str();
        if !own.contains(&Sym::new(name)) {
            continue;
        }
        let Some(decl) = decls.get(name) else {
            continue;
        };
        let noalloc = if decl.no_alloc {
            USAGE_NOALLOC_YES
        } else {
            USAGE_NOALLOC_NO
        };
        // The rendered discipline (`fip`, `fbip`, or a budgeted `fip(2)`) from
        // the canonical home; the column shows `-` when the definition carries
        // no discipline.
        let discipline = decl
            .fip
            .render()
            .unwrap_or_else(|| USAGE_DISCIPLINE_NONE.to_string());
        rows.push(UsageRow {
            name: name.to_string(),
            noalloc,
            discipline,
            borrow: borrow_mask(sigs.get(&Sym::new(name))),
            row: show_effects(&info.effects),
        });
    }
    rows.sort_by(|a, b| a.name.cmp(&b.name));
    rows
}

// The TSV projection behind `dump usage-summary`: one tab-separated line per
// definition. The header names the format and the whole-program lowering `tier`;
// tier is a whole-program cost decision, so it heads the table rather than
// repeating on every line. These bytes are guarded by tests; do not reshape them.
fn usage_summary_tsv(rows: &[UsageRow], tier: &str) -> String {
    let mut out = String::new();
    writeln!(out, "# {USAGE_SUMMARY_FORMAT}\ttier={tier}").unwrap();
    writeln!(out, "# {}", USAGE_SUMMARY_COLUMNS.join("\t")).unwrap();
    for r in rows {
        writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}",
            r.name, r.noalloc, r.discipline, r.borrow, r.row
        )
        .unwrap();
    }
    out
}

// The markdown projection behind `dump usage-summary-md`: a title line carrying
// the format id and tier, then a pipe table. Cells are unpadded and single-spaced
// so the bytes are trivially stable, and every cell escapes `|` (an effect row may
// carry a `{X | e}` tail) so the table never breaks.
/// Minimum dash run in a markdown table separator cell; columns narrower than
/// this are padded to it, matching the canonical table layout `dprint fmt`
/// produces so a committed summary is stable under the repo formatter.
const MD_SEPARATOR_MIN: usize = 3;

fn usage_summary_md(rows: &[UsageRow], tier: &str) -> String {
    let cells: Vec<[String; 5]> = rows
        .iter()
        .map(|r| {
            [
                md_cell(&r.name),
                md_cell(r.noalloc),
                md_cell(&r.discipline),
                md_cell(&r.borrow),
                md_cell(&r.row),
            ]
        })
        .collect();
    let widths: Vec<usize> = USAGE_SUMMARY_COLUMNS
        .iter()
        .enumerate()
        .map(|(i, header)| {
            cells
                .iter()
                .map(|row| row[i].chars().count())
                .chain([header.chars().count(), MD_SEPARATOR_MIN])
                .max()
                .unwrap_or(MD_SEPARATOR_MIN)
        })
        .collect();
    let line = |fields: &[String]| {
        let padded: Vec<String> = fields
            .iter()
            .zip(&widths)
            .map(|(cell, w)| format!("{cell:<w$}"))
            .collect();
        format!("| {} |", padded.join(" | "))
    };
    let mut out = String::new();
    writeln!(out, "# {USAGE_SUMMARY_FORMAT} (tier={tier})").unwrap();
    writeln!(out).unwrap();
    let headers: Vec<String> = USAGE_SUMMARY_COLUMNS
        .iter()
        .map(|h| (*h).to_string())
        .collect();
    writeln!(out, "{}", line(&headers)).unwrap();
    let seps: Vec<String> = widths.iter().map(|w| "-".repeat(*w)).collect();
    writeln!(out, "{}", line(&seps)).unwrap();
    for row in &cells {
        writeln!(out, "{}", line(row.as_slice())).unwrap();
    }
    out
}

// A markdown table cell: escape `|` so a row-polymorphic effect tail (`{X | e}`)
// cannot break the pipe table.
fn md_cell(s: &str) -> String {
    s.replace('|', "\\|")
}

// The JSON projection behind `dump usage-summary-json`: the shared rows as a serde
// document, pretty-printed deterministically.
fn usage_summary_json(rows: &[UsageRow], tier: &str) -> Result<String, Error> {
    let doc = UsageSummaryJson {
        format: &USAGE_SUMMARY_FORMAT,
        tier,
        definitions: rows
            .iter()
            .map(|r| UsageDefJson {
                name: &r.name,
                noalloc: r.noalloc,
                discipline: &r.discipline,
                borrow: &r.borrow,
                row: &r.row,
            })
            .collect(),
    };
    pretty_json(&doc)
}

// The versioned schema tag heading the optimizer fact sheet, so a committed
// export is self-describing and a reader can tell which layout it is parsing;
// bump it on any incompatible shape change. The schema grows as the optimizer
// learns new facts; existing fields never change meaning within a version.
// v2 added the per-function `summary` block rendered from the interprocedural
// summary table over verified typed Core.
const OPTIMIZER_FACTS_SCHEMA: FormatTag = FormatTag::new("prism-optimizer-facts-v2");

// The optimizer fact-sheet envelope behind `dump optimizer-facts`: one row per
// own (non-prelude, non-synthesized) definition, name-sorted.
#[derive(Serialize)]
struct OptimizerFactsDoc<'a> {
    #[serde(skip_serializing_if = "ArenaFacts::is_empty")]
    arena: &'a ArenaFacts,
    refusals: Refusals,
    schema: FormatTag,
    compiler: &'static str,
    functions: Vec<OptimizerFnFacts>,
}

// One definition's facts as the optimizer sees them in optimized pre-lowering
// Core. `size` counts computation nodes (nested closures included), so it is the
// same quantity an inlining budget would meter. `direct_calls` are `Call` nodes
// (the head is a known definition); `indirect_calls` are `App` nodes (the head
// is a computed function, the shape a closure-identity fact would resolve).
// `result` states the shape of the value the tail produces, or the first reason
// that shape is unknown.
#[derive(Serialize)]
struct OptimizerFnFacts {
    name: String,
    params: Vec<String>,
    size: usize,
    direct_calls: usize,
    indirect_calls: usize,
    callees: Vec<String>,
    result: String,
    summary: OptimizerFnSummary,
}

// One function's interprocedural summary, rendered from the typed-Core
// summary table. Where `result` above is the zero-analysis narrative whose
// `unknown:` names the blocking construct, this block is the fixed-lattice
// claim joined across paths and remapped through call sites; the two agreeing
// is expected, the summary being strictly stronger is the point.
#[derive(Serialize)]
struct OptimizerFnSummary {
    result: String,
    effects: String,
    allocation: &'static str,
    capture: &'static str,
    callbacks: Vec<usize>,
    cardinality: String,
}

impl OptimizerFnSummary {
    fn render(summary: &FunctionSummary) -> Self {
        Self {
            result: summary.result.render(),
            effects: summary.effects.show(),
            allocation: summary.allocation.render(),
            capture: summary.capture.render(),
            callbacks: summary.callbacks.iter().copied().collect(),
            cardinality: summary.cardinality.render(),
        }
    }
}

// A single read-only walk collecting every per-body count the fact sheet
// reports, so the counts can never disagree about which nodes were visited.
#[derive(Default)]
struct OptimizerCounts {
    size: usize,
    direct_calls: usize,
    indirect_calls: usize,
    callees: BTreeSet<String>,
}

impl Visit for OptimizerCounts {
    fn comp(&mut self, c: &Comp) -> bool {
        self.size += 1;
        match c {
            Comp::Call(f, _) => {
                self.direct_calls += 1;
                self.callees.insert(f.as_str().to_string());
            }
            Comp::App(..) => self.indirect_calls += 1,
            _ => {}
        }
        true
    }
}

// The shape of the value a body's tail produces, or the first construct that
// makes it unknown. Follows binder chains and transparent wrappers to the
// computation whose result is the body's result, then reads its shape without
// any dataflow: this is deliberately the zero-analysis baseline a real result
// fact would improve on, so every `unknown:` names the construct a smarter
// domain would have to see through.
fn tail_result(c: &Comp, params: &[Sym]) -> String {
    let mut tail = c;
    loop {
        tail = match tail {
            Comp::Bind(_, _, k) => k,
            Comp::Mask(_, b) => b,
            Comp::WithReuse { body, .. } => body,
            // A single-arm case is a projection, not a join: descend into the
            // arm the way a binder chain is descended (still zero dataflow).
            Comp::Case(_, arms) if arms.len() == 1 => &arms[0].1,
            _ => break,
        };
    }
    match tail {
        Comp::Lam(..) => "closure: returns a function".to_string(),
        Comp::Return(v) => match v {
            Value::Var(x) if params.contains(x) => {
                format!("alias: returns parameter `{}` unchanged", x.as_str())
            }
            Value::Var(_) => "unknown: returns a locally bound value".to_string(),
            Value::Int(_)
            | Value::I64(_)
            | Value::U64(_)
            | Value::Float(_)
            | Value::Bool(_)
            | Value::Unit
            | Value::Str(_) => "constant: returns a literal".to_string(),
            Value::Ctor(name, ..) => {
                format!("constructor: returns `{}`", name.as_str())
            }
            Value::Tuple(_) | Value::UnboxedTuple(_) | Value::UnboxedRecord(_) => {
                "product: returns a freshly built product".to_string()
            }
            Value::Thunk(_) => "closure: returns a thunk".to_string(),
        },
        Comp::Prim(..) | Comp::FloatBuiltin(..) | Comp::Neg(..) => {
            "scalar: returns a primitive arithmetic result".to_string()
        }
        Comp::If(..) => "unknown: joins over 2 branches".to_string(),
        Comp::Case(_, arms) => format!("unknown: joins over {} branches", arms.len()),
        Comp::Call(f, _) => format!("unknown: tail calls `{}`", f.as_str()),
        Comp::App(..) => "unknown: tail applies a computed function".to_string(),
        Comp::Do(..) | Comp::Handle { .. } => "unknown: effectful tail".to_string(),
        other => format!("unknown: tail is {}", other.kind()),
    }
}

// Render the fact sheet for a prelude-stripped optimized Core. Rows cover every
// named definition the optimizer sees, the entry file's own and any explicitly
// imported library module's; synthesized helpers (specializations, derived
// instances) are excluded from rows but still appear in `callees`, naming where
// a call actually lands.
fn optimizer_facts(
    core: &Core,
    summaries: &BTreeMap<Sym, FunctionSummary>,
    refusals: Refusals,
    arena: &ArenaFacts,
) -> Result<String, Error> {
    let mut functions: Vec<OptimizerFnFacts> = core
        .fns
        .iter()
        .filter(|f| !names::is_synthesized(f.name.as_str()))
        .map(|f| {
            let mut counts = OptimizerCounts::default();
            counts.walk_comp(&f.body);
            // Erasure preserves names, so every kept erased definition has a
            // summary computed from its typed twin.
            let summary = summaries.get(&f.name).ok_or_else(|| {
                Error::InternalInvariant(format!("no typed-core summary for `{}`", f.name.as_str()))
            })?;
            Ok(OptimizerFnFacts {
                name: f.name.as_str().to_string(),
                params: f.params.iter().map(|p| p.as_str().to_string()).collect(),
                size: counts.size,
                direct_calls: counts.direct_calls,
                indirect_calls: counts.indirect_calls,
                callees: counts.callees.into_iter().collect(),
                result: tail_result(&f.body, &f.params),
                summary: OptimizerFnSummary::render(summary),
            })
        })
        .collect::<Result<_, Error>>()?;
    functions.sort_by(|a, b| a.name.cmp(&b.name));
    pretty_json(&OptimizerFactsDoc {
        arena,
        refusals,
        schema: OPTIMIZER_FACTS_SCHEMA,
        compiler: COMPILER_VERSION,
        functions,
    })
}

// The schema tag heading every checked-HIR fixture. It versions the envelope so
// a committed fixture is self-describing and a reader can tell which layout it is
// parsing; bump it on any incompatible shape change.
const HIR_FIXTURE_SCHEMA: FormatTag = FormatTag::new("prism-hir-fixture-v2");

// The versioned schema tags heading the three front-end fixture seams. Each is
// self-describing and versioned so a committed export tells a
// reader (and a Prism-written front end) which layout it is parsing; bump on any
// incompatible shape change. Kept together because they are one family.
const TC_INPUT_SCHEMA: FormatTag = FormatTag::new("prism-tc-input-v1");
const TC_FACTS_SCHEMA: FormatTag = FormatTag::new("prism-tc-facts-v1");
const ELAB_INPUT_SCHEMA: FormatTag = FormatTag::new("prism-elab-input-v1");

// The producing compiler version, stamped into every versioned export envelope so
// a persisted fixture records which compiler emitted it. One home for the crate
// version so the front-end and syntax seams (and any future one) never re-type
// the `env!`.
pub(super) const COMPILER_VERSION: &str = env!("CARGO_PKG_VERSION");

// Render the identity export for the entry file's own definitions.
//
// The prelude is elided the way `dump core` elides it, so the artifact stays the
// size of the user's program rather than the size of the standard library.
//
// What the elided definitions contribute to identity is not dropped, only
// summarized: every symbol a kept body references but does not define is
// exported with its content hash, which is precisely the substituted form the
// encoder writes for it. A reader therefore reproduces the kept definitions'
// hashes from this artifact alone, the same way `hash_group` reproduces a stored
// group's hashes from its members plus its dependency hashes.
fn core_identity(
    core: &Core,
    metas: &BTreeMap<Sym, String>,
    hashes: &Hashes,
    prelude: &HashSet<Sym>,
) -> String {
    let defs: Vec<&CoreFn> = core
        .fns
        .iter()
        .filter(|f| !prelude.contains(&f.name))
        .collect();
    let kept: BTreeSet<Sym> = defs.iter().map(|f| f.name).collect();
    // Every symbol a kept body can hand to the encoder's reference resolver: a
    // call head or a first-class occurrence, gathered exactly as the hash's own
    // dependency scan gathers them.
    let mut referenced = BTreeSet::new();
    for f in &defs {
        let mut calls = Vec::new();
        calls_in(&f.body, &mut calls);
        referenced.extend(calls);
        referenced.extend(fv_comp(&f.body));
    }
    let external: Vec<(Sym, Digest)> = referenced
        .into_iter()
        .filter(|s| !kept.contains(s))
        .filter_map(|s| hashes.get(&s).map(|h| (s, h.clone())))
        .collect();
    // The recursive-group partition, callee-first, restricted to the kept
    // definitions. A component never straddles the boundary: the prelude does not
    // call into the entry file, so filtering keeps whole components.
    let groups: Vec<Vec<Sym>> = scc_groups(core)
        .into_iter()
        .map(|g| g.into_iter().filter(|s| kept.contains(s)).collect())
        .filter(|g: &Vec<Sym>| !g.is_empty())
        .collect();
    core_identity_json(
        &defs,
        |s| metas.get(&s).cloned().unwrap_or_default(),
        &groups,
        &external,
        COMPILER_VERSION,
    )
}

// The versioned checked-HIR fixture document: the schema tag, the checked
// declarations in source order, and every node the checker recorded a fact for,
// keyed by decimal NodeId. Serialized through derived structs and BTreeMaps so
// two runs are byte-identical.
#[derive(Serialize)]
struct HirFixture {
    schema: FormatTag,
    decls: Vec<HirDecl>,
    nodes: BTreeMap<u32, HirNode>,
}

#[derive(Serialize)]
struct HirDecl {
    name: String,
    scheme: String,
    effects: Vec<String>,
}

#[derive(Serialize)]
struct HirNode {
    #[serde(skip_serializing_if = "Option::is_none")]
    res: Option<HirRes>,
    #[serde(skip_serializing_if = "Option::is_none")]
    evidence: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    lane: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    ty: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    handler_residual: Option<HirHandlerResidual>,
}

/// The operation-local residual proof recorded for a checked handler. Effects
/// appear separately when the operation subset is opaque; `open_row` records
/// an unenumerable row tail.
#[derive(Serialize)]
struct HirHandlerResidual {
    forwarded_operations: Vec<String>,
    forwarded_effects: Vec<String>,
    residual_operations: Vec<String>,
    residual_effects: Vec<String>,
    open_row: bool,
}

// A node's resolution fact, tagged by kind so the three shapes share one field
// (`kind`) a reader dispatches on.
#[derive(Serialize)]
#[serde(tag = "kind")]
enum HirRes {
    #[serde(rename = "field")]
    Field {
        ctor: String,
        index: usize,
        arity: usize,
    },
    #[serde(rename = "unboxed")]
    Unboxed { index: usize, arity: usize },
    // A list literal that constructs a shape-indexed type: the constructor
    // elaboration wraps its element chain in.
    #[serde(rename = "shape_indexed")]
    ShapeIndexed { ctor: String },
    #[serde(rename = "paths")]
    Paths { chains: Vec<Vec<HirStep>> },
}

// One rebuild step of an update path: the constructor, the field's index, and
// the constructor arity.
#[derive(Serialize)]
struct HirStep {
    ctor: String,
    index: usize,
    arity: usize,
}

// Render a checked program's HIR fixture. Declarations come out in source order;
// nodes come out in ascending NodeId order (the BTreeMap key is the decimal id).
fn hir_fixture(checked: &Checked) -> Result<String, Error> {
    let fixture = HirFixture {
        schema: HIR_FIXTURE_SCHEMA,
        decls: hir_decls(checked),
        nodes: hir_nodes(checked),
    };
    pretty_json(&fixture)
}

// The checked declarations in source order, each carrying its principal scheme and
// canonicalized effect row. Shared by the HIR fixture and the `tc-facts` seam so
// the two renderings can never diverge.
fn hir_decls(checked: &Checked) -> Vec<HirDecl> {
    checked
        .defs
        .decls
        .iter()
        .map(|d| HirDecl {
            name: d.name.clone(),
            scheme: d.ty.show(),
            // Pin spelling order at the fixture boundary.
            effects: {
                let mut effects: Vec<String> =
                    d.effects.iter().map(|s| s.as_str().to_string()).collect();
                effects.sort_unstable();
                effects
            },
        })
        .collect()
}

// Every per-node checker fact keyed by decimal NodeId (ascending, the BTreeMap
// key). Shared by the HIR fixture and the `tc-facts` seam.
fn hir_nodes(checked: &Checked) -> BTreeMap<u32, HirNode> {
    checked
        .facts
        .iter()
        .map(|(id, refs)| {
            (
                id,
                HirNode {
                    res: refs.res.map(render_res),
                    evidence: refs.evidence.map(|ds| ds.iter().map(render_dict).collect()),
                    lane: refs.lane.map(Type::show),
                    ty: refs.ty.map(Type::show),
                    handler_residual: refs.handler_residual.map(render_handler_residual),
                },
            )
        })
        .collect()
}

fn render_handler_residual(residual: &HandlerResidual) -> HirHandlerResidual {
    let names = |symbols: &[Sym]| {
        symbols
            .iter()
            .map(|symbol| symbol.as_str().to_string())
            .collect()
    };
    HirHandlerResidual {
        forwarded_operations: names(residual.forwarded_operations()),
        forwarded_effects: names(residual.forwarded_effects()),
        residual_operations: names(residual.residual_operations()),
        residual_effects: names(residual.residual_effects()),
        open_row: residual.has_open_row(),
    }
}

// A resolution fact as its serializable projection.
fn render_res(res: &NodeRes) -> HirRes {
    match res {
        NodeRes::Field(field) => HirRes::Field {
            ctor: field.ctor.clone(),
            index: field.index,
            arity: field.arity,
        },
        NodeRes::UnboxedField(index, arity) => HirRes::Unboxed {
            index: *index,
            arity: *arity,
        },
        NodeRes::ShapeIndexed(ctor) => HirRes::ShapeIndexed {
            ctor: ctor.as_str().to_string(),
        },
        NodeRes::Paths(chains) => HirRes::Paths {
            chains: chains
                .iter()
                .map(|chain| {
                    chain
                        .iter()
                        .map(|step| HirStep {
                            ctor: step.ctor.clone(),
                            index: step.index,
                            arity: step.arity,
                        })
                        .collect()
                })
                .collect(),
        },
    }
}

/// Render the dictionary evidence in a checked program using the same
/// node identities and spelling as the tc-facts dump.
#[must_use]
pub fn node_evidence(checked: &Checked) -> BTreeMap<u32, Vec<String>> {
    checked
        .facts
        .iter()
        .filter_map(|(id, refs)| {
            refs.evidence
                .map(|ds| (id, ds.iter().map(render_dict).collect()))
        })
        .collect()
}

// A dictionary as compact deterministic text, e.g. `Global(showOrd, [Param(0)])`.
// A rendering, not a parse target: the fixture pins the evidence a future
// elaborator must reproduce, so stability matters more than round-tripping.
fn render_dict(dict: &Dict) -> String {
    match dict {
        Dict::Global(name, args) => format!("Global({name}, [{}])", render_dicts(args)),
        Dict::Param(i) => format!("Param({i})"),
        Dict::Super(inner, class, idx) => format!("Super({}, {class}, {idx})", render_dict(inner)),
        Dict::Tuple(comps) => format!("Tuple([{}])", render_dicts(comps)),
    }
}

fn render_dicts(dicts: &[Dict]) -> String {
    dicts.iter().map(render_dict).collect::<Vec<_>>().join(", ")
}

// The compact per-parameter borrow mask: `b` for a borrowed parameter, `-` for
// an owned one, and a lone `-` for a definition that takes no parameters.
fn borrow_mask(sig: Option<&Vec<bool>>) -> String {
    match sig {
        Some(bs) if !bs.is_empty() => bs.iter().map(|&b| if b { 'b' } else { '-' }).collect(),
        _ => "-".to_string(),
    }
}

// The front-end fixture seams (`tc-input`, `tc-facts`, `elab-input`).
//
// Each is a semantic, versioned, deterministic projection of the resolved-program
// boundary a Prism-written checker or elaborator would start from, mirroring the
// machinery of `core-json`/`core-hash`: serialized through derived structs and
// `BTreeMap`s so two runs (and two checkout roots) are byte-identical, and headed
// by a versioned schema tag and the producing compiler version.
//
// `tc-input` is the resolved declaration interface the checker reads. `tc-facts`
// is what the checker inferred. `elab-input` composes both, the input a Prism
// elaborator consumes. Spans are emitted relative to the user source (the byte
// offset of the built-in prelude is subtracted) so they are stable whether or not
// the prelude was prepended and independent of the prelude's length.

// A source span, as byte offsets into the user's own source.
#[derive(Serialize)]
struct TcSpan {
    start: usize,
    end: usize,
}

// One resolved import the user source opens: the dotted module path, the selective
// names bound (empty for a whole-module or glob import), and whether it is a glob.
#[derive(Serialize)]
struct TcImport {
    path: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    names: Vec<String>,
    glob: bool,
}

// One data constructor: its name, layout tag, field labels (empty when positional),
// and the rendered field types in declaration order.
#[derive(Serialize)]
struct TcCtor {
    name: String,
    tag: usize,
    fields: Vec<String>,
    args: Vec<String>,
}

// A resolved datatype declaration: name, type parameters, whether it is a newtype,
// its sorted deriving list, its constructors, and its source span.
#[derive(Serialize)]
struct TcData {
    name: String,
    params: Vec<String>,
    newtype: bool,
    deriving: Vec<String>,
    ctors: Vec<TcCtor>,
    span: TcSpan,
}

// One effect operation: name, resumption grade, rendered parameter types, and
// rendered return type.
#[derive(Serialize)]
struct TcOp {
    name: String,
    grade: &'static str,
    params: Vec<String>,
    ret: String,
}

// A resolved effect declaration: name, effect parameters, operations, and span.
#[derive(Serialize)]
struct TcEffect {
    name: String,
    params: Vec<String>,
    ops: Vec<TcOp>,
    span: TcSpan,
}

// One class method: its name and rendered signature.
#[derive(Serialize)]
struct TcMethod {
    name: String,
    ty: String,
}

// A resolved class declaration: name, the class parameter, sorted superclass
// names, methods sorted by name, and span.
#[derive(Serialize)]
struct TcClass {
    name: String,
    param: String,
    supers: Vec<String>,
    methods: Vec<TcMethod>,
    span: TcSpan,
}

// One instance-context constraint: the class and its rendered head type.
#[derive(Serialize)]
struct TcConstraint {
    class: String,
    ty: String,
}

// A resolved instance declaration: the class, its rendered head type, the defining
// module (empty for a root-program instance), and its sorted context constraints.
#[derive(Serialize)]
struct TcInstance {
    class: String,
    head: String,
    module: String,
    context: Vec<TcConstraint>,
}

// One function parameter: its name and whether it is borrowed.
#[derive(Serialize)]
struct TcParam {
    name: String,
    borrow: bool,
}

// A resolved function declaration: name, parameters, sorted constraint class names,
// the NodeId of its body (the key that ties it to the `tc-facts` node table), and
// its source span.
#[derive(Serialize)]
struct TcFunction {
    name: String,
    params: Vec<TcParam>,
    constraints: Vec<String>,
    body: u32,
    span: TcSpan,
}

// The resolved-program declaration interface, without the versioned envelope so it
// can be embedded verbatim inside `elab-input` as well as headed on its own.
#[derive(Serialize)]
struct TcInputBody {
    imports: Vec<TcImport>,
    types: Vec<TcData>,
    effects: Vec<TcEffect>,
    classes: Vec<TcClass>,
    instances: Vec<TcInstance>,
    functions: Vec<TcFunction>,
}

// The `tc-input` export: the versioned schema tag and compiler version, then the
// declaration interface.
#[derive(Serialize)]
struct TcInput {
    schema: FormatTag,
    compiler: &'static str,
    #[serde(flatten)]
    body: TcInputBody,
}

// The checker's output facts, without the versioned envelope so it can be embedded
// inside `elab-input`. Reuses the HIR fixture's declaration and node shapes.
#[derive(Serialize)]
struct TcFactsBody {
    decls: Vec<HirDecl>,
    nodes: BTreeMap<u32, HirNode>,
}

// The `tc-facts` export: the versioned schema tag and compiler version, then the
// checker facts.
#[derive(Serialize)]
struct TcFacts {
    schema: FormatTag,
    compiler: &'static str,
    #[serde(flatten)]
    body: TcFactsBody,
}

// The `elab-input` export: the versioned envelope, then the resolved declarations
// and the checker facts a Prism elaborator consumes together.
#[derive(Serialize)]
struct ElabInput {
    schema: FormatTag,
    compiler: &'static str,
    input: TcInputBody,
    facts: TcFactsBody,
}

// The compiler-injected control effects (`fail`, loop `break`/`continue`,
// function `return`) desugar adds to the resolved program. They are not user
// declarations, so the resolved-program seam excludes them, exactly as the module
// interface does (`src/driver/modules.rs`); the names are the canonical constants
// in `names.rs`, never re-spelled here.
fn is_control_effect(name: &str) -> bool {
    name == names::FAIL_EFFECT
        || name == names::BREAK_EFFECT
        || name == names::CONTINUE_EFFECT
        || name == names::RETURN_EFFECT
}

// A span rendered relative to the user's own source, so it is stable whether or
// not the built-in prelude was prepended (the CLI prepends it; `prism::dump` does
// not) and independent of the prelude's length.
const fn rel_span(span: Span, user_start: usize) -> TcSpan {
    TcSpan {
        start: span.start.saturating_sub(user_start),
        end: span.end.saturating_sub(user_start),
    }
}

// The user source's own imports, parsed from the source below the built-in prelude
// so a prepended prelude's own imports never leak in. Best-effort: an unparseable
// fragment yields no imports rather than an error, since the whole program already
// parsed to reach this dump.
fn user_imports(src: &str) -> Vec<TcImport> {
    let user = SourceMap::new(src).user();
    let Ok(parsed) = parse(user) else {
        return Vec::new();
    };
    let mut imports: Vec<TcImport> = parsed
        .program
        .imports
        .iter()
        .map(|import| {
            let mut names = import.names.clone().unwrap_or_default();
            names.sort_unstable();
            TcImport {
                path: import.path.join("."),
                names,
                glob: import.glob,
            }
        })
        .collect();
    imports.sort_by(|a, b| a.path.cmp(&b.path));
    imports
}

// A private declaration has a qualified name with a private separator.
// Test the local spelling for synthesis only after checking its owner.
fn source_key<'a>(name: &'a str, owner: Option<&str>) -> Option<&'a str> {
    let key = match owner {
        Some(module) if names::module_of(name) != module => return None,
        Some(_) => names::bare_name(name),
        None => name,
    };
    (!names::is_synthesized(key)).then_some(key)
}

// Build the resolved declaration interface. Structural shape (names, parameters,
// constructor field labels, operation grades, deriving, node ids, spans) comes
// from the resolved surface `program`; declared types (constructor field types,
// operation signatures, class-method and instance head types) come from the
// checked tables, rendered with the same deterministic `Type::show` the HIR
// fixture uses. Iteration follows the program's source order, so nothing depends
// on a `Sym`-keyed map's iteration order; the checked tables are only ever indexed by
// name.
fn tc_input_body(
    program: &Program<CorePhase>,
    checked: &Checked,
    src: &str,
    owner: Option<&str>,
) -> TcInputBody {
    let user_start = SourceMap::new(src).prelude_len();

    let types = program
        .types
        .iter()
        .map(|data| {
            let ctors = data
                .ctors
                .iter()
                .map(|ctor| {
                    let info = checked.defs.ctors.get(&ctor.name);
                    TcCtor {
                        name: ctor.name.clone(),
                        tag: info.map_or(0, |i| i.tag),
                        fields: ctor.fields.as_ref().map_or_else(Vec::new, |fs| {
                            fs.iter().map(|(name, _)| name.clone()).collect()
                        }),
                        args: info
                            .map_or_else(Vec::new, |i| i.args.iter().map(Type::show).collect()),
                    }
                })
                .collect();
            let mut deriving: Vec<String> =
                data.deriving.iter().map(|(name, _)| name.clone()).collect();
            deriving.sort_unstable();
            TcData {
                name: data.name.clone(),
                params: data.params.clone(),
                newtype: data.newtype,
                deriving,
                ctors,
                span: rel_span(data.span, user_start),
            }
        })
        .collect();

    let effects = program
        .effects
        .iter()
        .filter(|effect| !is_control_effect(&effect.name))
        .map(|effect| {
            let ops = effect
                .ops
                .iter()
                .map(|op| {
                    let info = checked.defs.eff_ops.get(&op.name);
                    TcOp {
                        name: op.name.clone(),
                        grade: op.grade.word(),
                        params: info
                            .map_or_else(Vec::new, |i| i.params.iter().map(Type::show).collect()),
                        ret: info.map_or_else(String::new, |i| i.ret.show()),
                    }
                })
                .collect();
            TcEffect {
                name: effect.name.clone(),
                params: effect.params.clone(),
                ops,
                span: rel_span(effect.span, user_start),
            }
        })
        .collect();

    let classes = program
        .classes
        .iter()
        .map(|class| {
            let mut methods: Vec<TcMethod> = checked
                .dispatch
                .classes
                .get(&Sym::new(&class.name))
                .map_or_else(Vec::new, |info| {
                    info.methods
                        .iter()
                        .map(|(name, ty)| TcMethod {
                            name: name.as_str().to_string(),
                            ty: ty.show(),
                        })
                        .collect()
                });
            methods.sort_by(|a, b| a.name.cmp(&b.name));
            let mut supers = class.supers.clone();
            supers.sort_unstable();
            TcClass {
                name: class.name.clone(),
                param: class.param.clone(),
                supers,
                methods,
                span: rel_span(class.span, user_start),
            }
        })
        .collect();

    let instances = program
        .instances
        .iter()
        .filter_map(|inst| {
            let info = checked.dispatch.instances.get(&Sym::new(&inst.name))?;
            let mut context: Vec<TcConstraint> = info
                .context
                .iter()
                .map(|(class, ty)| TcConstraint {
                    class: class.as_str().to_string(),
                    ty: ty.show(),
                })
                .collect();
            context.sort_by(|a, b| (&a.class, &a.ty).cmp(&(&b.class, &b.ty)));
            Some(TcInstance {
                class: info.class.as_str().to_string(),
                head: info.head.show(),
                module: info.module.clone(),
                context,
            })
        })
        .collect();

    let functions = program
        .fns
        .iter()
        .filter_map(|decl| {
            let name = source_key(&decl.name, owner)?;
            let params = decl
                .params
                .iter()
                .map(|p| TcParam {
                    name: p.name.clone(),
                    borrow: p.borrow,
                })
                .collect();
            let mut constraints: Vec<String> =
                decl.constraints.iter().map(|c| c.class.clone()).collect();
            constraints.sort_unstable();
            Some(TcFunction {
                name: name.to_owned(),
                params,
                constraints,
                body: decl.body.id.0,
                span: rel_span(decl.span, user_start),
            })
        })
        .collect();

    TcInputBody {
        imports: user_imports(src),
        types,
        effects,
        classes,
        instances,
        functions,
    }
}

const RESOLVED_SYNTAX_SCHEMA: FormatTag = FormatTag::new("prism-resolved-syntax-v2");

// The embedded source identity every node span indexes into: the exact
// user-relative text and its digest. Provenance, not required external state:
// a persisted artifact decodes without reading any file.
#[derive(Serialize)]
struct ResolvedSource {
    digest: String,
    text: String,
}

// The resolved-syntax envelope: the embedded source and each user function's
// body as a node-id-carrying tree. Every node's `id` is the same NodeId the
// `tc-facts` table keys on, so a Prism consumer traverses the structure here
// and joins the checker facts (type, resolution) there by id, without reading
// source files or Rust state.
#[derive(Serialize)]
struct ResolvedSyntax {
    schema: FormatTag,
    compiler: &'static str,
    source: ResolvedSource,
    functions: Vec<ResolvedFunction>,
    bindings: Vec<ResolvedBinding>,
}

#[derive(Serialize)]
struct ResolvedBinding {
    id: usize,
    name: String,
    span: [usize; 2],
    uses: Vec<[usize; 2]>,
}

#[derive(Serialize)]
struct ResolvedFunction {
    name: String,
    params: Vec<TcParam>,
    body: Box<RawValue>,
}

const TC_REJECTION_SCHEMA: FormatTag = FormatTag::new("prism-tc-rejection-v1");
// The two verdicts, spelled the way the artifact spells them.
const TC_STATUS_ACCEPTED: &str = "accepted";
const TC_STATUS_REJECTED: &str = "rejected";

// The checker's verdict on a program, with the resolved tree it judged. The
// accepted case is `resolved-syntax` plus a status; the rejected case is the
// half no other seam exports, since every other one returns nothing when the
// checker refuses. A Prism-written checker is diffed on both: same tree in,
// same accept-or-refuse out, and on a refusal the same code and span.
#[derive(Serialize)]
struct TcRejection {
    schema: FormatTag,
    compiler: &'static str,
    status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<RejectionRow>,
    source: ResolvedSource,
    functions: Vec<ResolvedFunction>,
}

// A refusal reduced to what a differential comparison can hold the two front
// ends to: the stable code, the phase that owns it, and the user-relative
// primary span. The rendered message is deliberately absent; wording is not a
// contract, and pinning it would make every diagnostic reword a fixture break.
#[derive(Serialize)]
struct RejectionRow {
    code: &'static str,
    phase: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    span: Option<[usize; 2]>,
}

// Spans in a diagnostic are absolute in the prelude-prefixed source; the
// artifact's are user-relative, like every other exported span. A diagnostic
// pointing inside the prelude has no user-relative position, so it reports
// none rather than an index into text the artifact does not carry.
fn rejection_row(error: &Error, base: usize) -> RejectionRow {
    let code = error.code();
    RejectionRow {
        code: code.as_str(),
        phase: code.phase().as_str(),
        span: error
            .primary_span()
            .filter(|span| span.start >= base)
            .map(|span| [span.start - base, span.end - base]),
    }
}

// The resolved Core-phase expression forms, as the stable kind strings a Prism
// consumer matches on. Sugar and Marker are `Never` in the Core phase (desugar
// removed them), so their arms are vacuous.
const fn resolved_kind(e: &Expr<CorePhase>) -> &'static str {
    match e {
        Expr::Int(_) => "int",
        Expr::Float(_) => "float",
        Expr::Char(_) => "char",
        Expr::Bool(_) => "bool",
        Expr::Unit => "unit",
        Expr::Str(_) => "str",
        Expr::Var(_) => "var",
        Expr::Hole(_) => "hole",
        Expr::Bin(..) => "bin",
        Expr::Neg(_) => "neg",
        Expr::If(..) => "if",
        Expr::Let(..) => "let",
        Expr::Lam(..) => "lam",
        Expr::Call(..) => "call",
        Expr::Pipe(..) => "pipe",
        Expr::Match(..) => "match",
        Expr::List(_) => "list",
        Expr::Tuple(_) => "tuple",
        Expr::FieldAccess(..) => "field",
        Expr::UnboxedTuple(_) => "unboxed-tuple",
        Expr::UnboxedRecord(_) => "unboxed-record",
        Expr::UnboxedField(..) => "unboxed-field",
        Expr::RecordCreate(..) => "record",
        Expr::RecordUpdate(..) => "record-update",
        Expr::RecordUpdatePath(..) => "record-update-path",
        Expr::Handle(..) => "handle",
        Expr::Mask(..) => "mask",
        Expr::Inst(..) => "inst",
        Expr::Index(..) => "index",
        Expr::IndexSet(..) => "index-set",
        Expr::Ann(..) => "ann",
        // Vacuous in the Core phase: desugar removed every sugar and marker.
        #[expect(
            clippy::uninhabited_references,
            reason = "Never is uninhabited in Core; arm is unreachable"
        )]
        Expr::Marker(never) | Expr::Sugar(never) => match *never {},
    }
}

// A function body sits inside the envelope object, its `functions` array and
// the function's own object.
const RESOLVED_BODY_DEPTH: usize = 3;

// What is left to write of the resolved tree: a node (the root, or a child
// flagged when it is its parent's first), or the end of a node's children.
enum Emit<'a> {
    Root(&'a S<Expr<CorePhase>>),
    Child(&'a S<Expr<CorePhase>>, bool),
    Close,
}

// The resolved expression tree under `e` as JSON text. Each node is an object
// carrying its NodeId (the join key into `tc-facts`), its expression-form
// kind, its user-relative span as a `[start, end]` array (matching the
// syntax-family artifacts and the Prism `Syntax.Source` span codec, not the
// `{start, end}` object form the tc-* seams use), and its immediate children
// in source order, omitted when there are none. The tree is the resolved
// Core-phase program (post-resolution, so references are resolved;
// pre-elaboration, so it is still surface-shaped and traversable), which the
// surface sugar forms have already been desugared out of. Children come from
// the AST's own child enumeration, so a new expression form is reached
// automatically without a second traversal to maintain.
fn resolved_node(e: &S<Expr<CorePhase>>, user_start: usize, layout: JsonLayout) -> Box<RawValue> {
    let mut text = SubtreeWriter::at(RESOLVED_BODY_DEPTH, layout);
    let mut pending = vec![Emit::Root(e)];
    while let Some(emit) = pending.pop() {
        let e = match emit {
            Emit::Root(e) => e,
            Emit::Child(e, first) => {
                text.member(first);
                e
            }
            Emit::Close => {
                text.close(']');
                text.close('}');
                continue;
            }
        };
        text.open('{');
        text.key(true, "id");
        text.scalar(&e.id.0);
        text.key(false, "kind");
        text.scalar(resolved_kind(&e.node));
        text.key(false, "span");
        text.open('[');
        for (first, at) in [(true, e.span.start), (false, e.span.end)] {
            text.member(first);
            text.scalar(&at.saturating_sub(user_start));
        }
        text.close(']');
        let start = pending.len();
        e.node
            .each_child(&mut |child| pending.push(Emit::Child(child, pending.len() == start)));
        if pending.len() == start {
            text.close('}');
        } else {
            text.key(false, "children");
            text.open('[');
            pending.insert(start, Emit::Close);
            pending[start + 1..].reverse();
        }
    }
    text.finish()
}

fn declarations_document(
    program: &Program<CorePhase>,
    checked: &Checked,
    src: &str,
    owner: Option<&str>,
    layout: JsonLayout,
) -> Result<String, Error> {
    layout.encode(&TcInput {
        schema: TC_INPUT_SCHEMA,
        compiler: COMPILER_VERSION,
        body: tc_input_body(program, checked, src, owner),
    })
}

/// Source-relative checker artifacts from a single checked tree.
#[derive(Debug)]
pub struct ModuleInputs {
    pub declarations: String,
    pub resolved: String,
}

/// Select the module by resolved owner, retaining its own byte coordinates.
///
/// Only declaration keys become local. Types and effect labels stay qualified.
///
/// # Errors
/// Propagates frontend and artifact encoding failures.
pub fn module_inputs(
    client: &str,
    roots: &[Root],
    cfg: &Config,
    module: &str,
    source: &str,
) -> Result<ModuleInputs, Error> {
    let (program, checked) = tooltip_checked_on(client, roots, cfg)?;
    module_documents(&program, &checked, source, Some(module), JsonLayout::Pretty)
}

/// Export a bootstrap packet and the independent Rust verdict from one check.
///
/// The declaration index uses constructor, operation and class tables, never
/// tooltips or the inferred answers the worker is being asked to reproduce.
/// A library target supplies its resolved owner and original source together.
///
/// # Errors
/// Propagates ordinary Rust rejection and packet encoding failures.
pub fn bootstrap_inputs(
    client: &str,
    roots: &[Root],
    cfg: &Config,
    library: Option<(&str, &str)>,
) -> Result<(Checked, ModuleInputs), Error> {
    checked_inputs(client, roots, cfg, library, JsonLayout::Pretty)
}

/// Encode the same documents as [`bootstrap_inputs`] without indentation for
/// the checker, whose JSON reader would otherwise scan each padding byte.
///
/// # Errors
/// Propagates frontend and packet encoding failures.
pub fn worker_inputs(
    client: &str,
    roots: &[Root],
    cfg: &Config,
    library: Option<(&str, &str)>,
) -> Result<(Checked, ModuleInputs), Error> {
    checked_inputs(client, roots, cfg, library, JsonLayout::Compact)
}

/// Compact surface syntax for both the target and its dependencies.
///
/// # Errors
/// Propagates parse and packet encoding failures.
pub fn worker_surface(src: &str) -> Result<String, Error> {
    super::dump_syntax::surface_syntax(src, JsonLayout::Compact)
}

fn checked_inputs(
    client: &str,
    roots: &[Root],
    cfg: &Config,
    library: Option<(&str, &str)>,
    layout: JsonLayout,
) -> Result<(Checked, ModuleInputs), Error> {
    let (program, checked) =
        run_front(client, roots, cfg, FrontRequest::Check)?.into_program_checked();
    let (module, source) = library.map_or((None, client), |(owner, text)| (Some(owner), text));
    let inputs = timing::timed_res(
        cfg.timing(),
        Phase::BootstrapEncode,
        client,
        || module_documents(&program, &checked, source, module, layout),
        |_| RowExtras::default(),
    )?;
    Ok((checked, inputs))
}

fn module_documents(
    program: &Program<CorePhase>,
    checked: &Checked,
    source: &str,
    owner: Option<&str>,
    layout: JsonLayout,
) -> Result<ModuleInputs, Error> {
    let declarations = declarations_document(program, checked, source, owner, layout)?;
    let resolved = if let Some(module) = owner {
        resolved_document(program, source, module, 0, layout)?
    } else {
        let map = SourceMap::new(source);
        resolved_document(program, map.user(), "", map.prelude_len(), layout)?
    };
    Ok(ModuleInputs {
        declarations,
        resolved,
    })
}

fn resolved_document(
    program: &Program<CorePhase>,
    user: &str,
    module: &str,
    base: usize,
    layout: JsonLayout,
) -> Result<String, Error> {
    // Project only the selected source region. Numbering is local to this
    // document and does not change when the prepended prelude grows.
    let relative = |s: Span| [s.start - base, s.end - base];
    let bindings = program
        .bindings
        .get(module)
        .into_iter()
        .flatten()
        .filter(|b| b.span.start >= base)
        .enumerate()
        .map(|(id, b)| {
            let mut references: Vec<_> = b
                .uses
                .iter()
                .copied()
                .filter(|s| s.start >= base)
                .map(relative)
                .collect();
            references.sort_unstable();
            references.dedup();
            ResolvedBinding {
                id,
                name: b.name.clone(),
                span: relative(b.span),
                uses: references,
            }
        })
        .collect();
    let doc = ResolvedSyntax {
        bindings,
        schema: RESOLVED_SYNTAX_SCHEMA,
        compiler: COMPILER_VERSION,
        source: ResolvedSource {
            digest: hash_hex(user).to_string(),
            text: user.to_string(),
        },
        functions: resolved_functions(program, module, base, layout),
    };
    layout.encode(&doc)
}

fn resolved_syntax_body(program: &Program<CorePhase>, src: &str) -> Vec<ResolvedFunction> {
    resolved_functions(
        program,
        "",
        SourceMap::new(src).prelude_len(),
        JsonLayout::Pretty,
    )
}

fn resolved_functions(
    program: &Program<CorePhase>,
    module: &str,
    user_start: usize,
    layout: JsonLayout,
) -> Vec<ResolvedFunction> {
    program
        .fns
        .iter()
        // Only the selected module has spans in the embedded source.
        // Imported spans are offsets in an independent module buffer.
        .filter(|decl| decl.span.start >= user_start)
        .filter_map(|decl| {
            Some(ResolvedFunction {
                name: source_key(&decl.name, Some(module))?.to_owned(),
                params: decl
                    .params
                    .iter()
                    .map(|p| TcParam {
                        name: p.name.clone(),
                        borrow: p.borrow,
                    })
                    .collect(),
                body: resolved_node(&decl.body, user_start, layout),
            })
        })
        .collect()
}

// Build the checker facts: the shared HIR declaration and node renderings under
// the front-end seam envelope.
fn tc_facts_body(checked: &Checked) -> TcFactsBody {
    TcFactsBody {
        decls: hir_decls(checked),
        nodes: hir_nodes(checked),
    }
}
