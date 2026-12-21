// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! The two versioned syntax seams: `dump syntax-tokens` and `dump surface-syntax`.
//!
//! Each is a deterministic, self-contained JSON export of what the lexer and
//! parser produce for one source file, the boundary a Prism-written lexer,
//! layout pass, or parser is diffed against. `syntax-tokens` carries the raw
//! token stream (post interpolation splitting, trivia stripped), the
//! post-layout stream the grammar actually consumes (virtual `v{`/`v}`/`v;`
//! tokens included, the synthetic head opener already spent), and the trivia
//! events. `surface-syntax` carries the semantic surface AST as one ordered
//! item list, reconstructed by declaration span so the internal family-vector
//! organization of [`Program`] never becomes public schema.
//!
//! Both envelopes embed the exact source text and its digest; every span is a
//! half-open byte range into that embedded text, so a persisted artifact needs
//! no external file. Token kinds use [`Token::wire_name`], the one canonical
//! vocabulary shared with the grammar's terminal aliases. Empty collections and
//! default flags are omitted, so a plain program stays small and a reader
//! treats absence as empty/default. Node ids are identity, not content, and are
//! never emitted; the parse-sugar bit is emitted as `synth` only when set.

use std::slice;

use marginalia::{BuiltinKind, Trivia, TriviaTable};
use prism_common::format::FormatTag;
use prism_common::worklist::{Descend, Stack, Stk};
use prism_syntax::coeffect::CoeffectFact;
use serde::Serialize;
use serde_json::value::RawValue;
use serde_json::{json, map, Map, Value};

use crate::core::hash::hex;
use crate::error::{Error, ErrorPhase, LexError, ParseError, SourceMap, SyntaxFault};
use crate::lex::{lex, lex_raw, LexSpanned};
use crate::parse::parse;
use crate::syntax::ast::{
    AliasDecl, Arm, CanonicalDecl, CatchArm, ClassDecl, Constraint, ConvDir, Converter, Ctor,
    CtorShape, DataDecl, Decl, EffLabel, EffOp, EffectDecl, ErrorDecl, Expr, HandlerArm,
    HandlerMode, ImportDecl, InstanceDecl, Kind, Marker, Migration, MigrationDir, MigrationRoute,
    Param, PathOp, PathStep, Pattern, PatternDecl, Program, Qualifier, Row, Rung, RungField, SExpr,
    Span, StableDecl, Suffix, Sugar, SugarArm, Surface, SynonymDecl, Total, Ty, S,
};

use super::dump::{JsonLayout, COMPILER_VERSION};

// The versioned schema tags heading the two syntax seams. Self-describing and
// versioned like the front-end seams; bump on any incompatible shape change.
pub(super) const SYNTAX_TOKENS_SCHEMA: FormatTag = FormatTag::new("prism-syntax-tokens-v1");
pub(super) const SURFACE_SYNTAX_SCHEMA: FormatTag = FormatTag::new("prism-surface-syntax-v2");
pub(super) const SYNTAX_DIAGNOSTICS_SCHEMA: FormatTag =
    FormatTag::new("prism-syntax-diagnostics-v1");

// The token-stream envelope: the embedded source, the raw and post-layout
// streams, and the trivia events, in stream order.
#[derive(Serialize)]
struct SyntaxTokens {
    schema: FormatTag,
    compiler: &'static str,
    source: SourceInfo,
    raw: Vec<TokenRow>,
    parse: Vec<TokenRow>,
    trivia: Vec<TriviaRow>,
}

// The surface-AST envelope: the embedded source and the ordered item list.
#[derive(Serialize)]
struct SurfaceSyntax {
    schema: FormatTag,
    compiler: &'static str,
    source: SourceInfo,
    items: Vec<Box<RawValue>>,
}

// An item sits inside the envelope object and its `items` array.
const ITEM_DEPTH: usize = 2;
const INDENT: &str = "  ";

// Raw subtrees bypass the envelope serializer. Match its whitespace policy
// while keeping tree traversal off the native stack.
pub(super) struct SubtreeWriter {
    text: String,
    depth: usize,
    layout: JsonLayout,
}

enum Members<'a> {
    Array(slice::Iter<'a, Value>),
    Object(map::Iter<'a>),
}

impl SubtreeWriter {
    // `depth` is the nesting of the position the text is spliced into.
    pub(super) const fn at(depth: usize, layout: JsonLayout) -> Self {
        Self {
            text: String::new(),
            depth,
            layout,
        }
    }

    pub(super) fn open(&mut self, bracket: char) {
        self.text.push(bracket);
        self.depth += 1;
    }

    pub(super) fn close(&mut self, bracket: char) {
        self.depth -= 1;
        self.line();
        self.text.push(bracket);
    }

    // Start the next member of the innermost open container.
    pub(super) fn member(&mut self, first: bool) {
        if !first {
            self.text.push(',');
        }
        self.line();
    }

    pub(super) fn key(&mut self, first: bool, key: &str) {
        self.member(first);
        self.scalar(key);
        self.text.push_str(match self.layout {
            JsonLayout::Pretty => ": ",
            JsonLayout::Compact => ":",
        });
    }

    // A value with no nesting of its own: a scalar or an empty container.
    pub(super) fn scalar<T: Serialize + ?Sized>(&mut self, value: &T) {
        self.text
            .push_str(&serde_json::to_string(value).unwrap_or_default());
    }

    fn line(&mut self) {
        if matches!(self.layout, JsonLayout::Compact) {
            return;
        }
        self.text.push('\n');
        for _ in 0..self.depth {
            self.text.push_str(INDENT);
        }
    }

    fn value(&mut self, root: &Value) {
        let mut open: Vec<(Members<'_>, bool)> = Vec::new();
        let mut next = Some(root);
        loop {
            match next.take() {
                Some(Value::Array(items)) if !items.is_empty() => {
                    self.open('[');
                    open.push((Members::Array(items.iter()), true));
                }
                Some(Value::Object(members)) if !members.is_empty() => {
                    self.open('{');
                    open.push((Members::Object(members.iter()), true));
                }
                Some(flat) => self.scalar(flat),
                None => {}
            }
            let Some((members, first)) = open.last_mut() else {
                return;
            };
            let bracket = match members {
                Members::Array(items) => {
                    next = items.next();
                    if next.is_some() {
                        self.member(*first);
                    }
                    ']'
                }
                Members::Object(members) => {
                    next = members.next().map(|(key, value)| {
                        self.key(*first, key);
                        value
                    });
                    '}'
                }
            };
            *first = false;
            if next.is_none() {
                self.close(bracket);
                open.pop();
            }
        }
    }

    pub(super) fn finish(self) -> Box<RawValue> {
        RawValue::from_string(self.text).unwrap_or_default()
    }
}

// Render one item at its place in the envelope, then take the tree apart
// without recursing through its nesting.
fn item_text(item: Value, layout: JsonLayout) -> Box<RawValue> {
    let mut text = SubtreeWriter::at(ITEM_DEPTH, layout);
    text.value(&item);
    let mut pending = vec![item];
    while let Some(value) = pending.pop() {
        match value {
            Value::Array(items) => pending.extend(items),
            Value::Object(members) => pending.extend(members.into_iter().map(|(_, v)| v)),
            _ => {}
        }
    }
    text.finish()
}

// The embedded source: exact text plus its digest, the identity every span
// indexes into.
#[derive(Serialize)]
struct SourceInfo {
    digest: String,
    text: String,
}

#[derive(Serialize)]
struct TokenRow {
    kind: &'static str,
    span: [usize; 2],
    #[serde(skip_serializing_if = "Option::is_none")]
    value: Option<String>,
}

#[derive(Serialize)]
struct TriviaRow {
    kind: &'static str,
    span: [usize; 2],
}

/// Render the `syntax-tokens` seam for one source file. The input may carry
/// the prepended prelude; the artifact commits to the user's own file, so
/// spans are user-relative and no prelude text enters the bytes.
///
/// # Errors
/// Fails on lex errors: a malformed input refuses the whole export rather than
/// yielding a partial artifact.
pub(super) fn syntax_tokens(src: &str) -> Result<String, Error> {
    let base = SourceMap::new(src).prelude_len();
    let src = &src[base..];
    let (raw, trivia) = lex_raw(src).map_err(|e| rebase_lex(&e, base))?;
    let (post, _) = lex(src).map_err(|e| rebase_lex(&e, base))?;
    let doc = SyntaxTokens {
        schema: SYNTAX_TOKENS_SCHEMA,
        compiler: COMPILER_VERSION,
        source: source_info(src),
        raw: token_rows(&raw),
        parse: token_rows(&post),
        trivia: trivia_rows(&trivia),
    };
    Ok(serde_json::to_string_pretty(&doc).unwrap_or_default())
}

/// Render the `surface-syntax` seam for one source file. The input may carry
/// the prepended prelude; the artifact commits to the user's own file, so
/// spans are user-relative and no prelude declarations enter the item list.
///
/// # Errors
/// Fails on lex or parse errors: a malformed input refuses the whole export
/// rather than yielding a partial artifact.
pub(super) fn surface_syntax(src: &str, layout: JsonLayout) -> Result<String, Error> {
    let base = SourceMap::new(src).prelude_len();
    let src = &src[base..];
    let program = parse(src).map_err(|e| rebase_parse(e, base))?.program;
    let doc = SurfaceSyntax {
        schema: SURFACE_SYNTAX_SCHEMA,
        compiler: COMPILER_VERSION,
        source: source_info(src),
        items: items(&program)
            .into_iter()
            .map(|item| item_text(item, layout))
            .collect(),
    };
    layout.encode(&doc)
}

// The seams lex/parse the user slice, so their error spans are user-relative;
// the caller renders errors against the full prelude-prefixed input. Rebase the
// span onto the full input so the rendered snippet points at the right bytes
// (the message text is already user-relative and stays correct).
const fn rebase_lex(e: &LexError, base: usize) -> LexError {
    match *e {
        LexError::Invalid { offset } => LexError::Invalid {
            offset: offset + base,
        },
        LexError::EmptyHole { offset } => LexError::EmptyHole {
            offset: offset + base,
        },
        LexError::UnterminatedHole { offset } => LexError::UnterminatedHole {
            offset: offset + base,
        },
        LexError::UnterminatedString { offset } => LexError::UnterminatedString {
            offset: offset + base,
        },
        LexError::NumberSeparator { offset } => LexError::NumberSeparator {
            offset: offset + base,
        },
    }
}

fn rebase_parse(e: ParseError, base: usize) -> ParseError {
    let rebase = |mut f: Box<SyntaxFault>| {
        f.span = Span::new(f.span.start + base, f.span.end + base);
        f
    };
    match e {
        ParseError::Syntax(f) => ParseError::Syntax(rebase(f)),
        ParseError::UnexpectedEof(f) => ParseError::UnexpectedEof(rebase(f)),
        ParseError::Depth(f) => ParseError::Depth(rebase(f)),
    }
}

fn source_info(src: &str) -> SourceInfo {
    SourceInfo {
        digest: hex(src).to_string(),
        text: src.to_string(),
    }
}

fn token_rows(tokens: &[LexSpanned]) -> Vec<TokenRow> {
    tokens
        .iter()
        .map(|(lo, t, hi)| TokenRow {
            kind: t.wire_name(),
            span: [*lo, *hi],
            value: t.wire_value(),
        })
        .collect()
}

fn trivia_rows(table: &TriviaTable) -> Vec<TriviaRow> {
    table
        .events()
        .iter()
        .map(|e| TriviaRow {
            kind: match &e.trivia {
                Trivia::Comment {
                    kind: BuiltinKind::Line,
                    ..
                } => "comment",
                Trivia::Comment {
                    kind: BuiltinKind::Block,
                    ..
                } => "block-comment",
                Trivia::BlankLine => "blank",
            },
            span: [e.span.start, e.span.end],
        })
        .collect()
}

// -------------------------------------------------------------------------
// Surface items
// -------------------------------------------------------------------------

// The ordered item list. `parse` distributes items into per-family vectors, so
// written order is reconstructed by sorting on each declaration's span start
// (top-level spans are disjoint). Visibility and deprecation live in the
// program's name-keyed side sets and are re-attached to the owning item here.
fn items(p: &Program) -> Vec<Value> {
    let mut rows: Vec<(usize, Value)> = Vec::new();
    for i in &p.imports {
        rows.push((i.span.start, import_item(i)));
    }
    for d in &p.types {
        rows.push((d.span.start, named(p, &d.name, data_item(d))));
    }
    for d in &p.effects {
        rows.push((d.span.start, named(p, &d.name, effect_item(d))));
    }
    for d in &p.errors {
        rows.push((d.span.start, named(p, &d.name, error_item(d))));
    }
    for d in &p.aliases {
        rows.push((d.span.start, named(p, &d.name, alias_item(d))));
    }
    for d in &p.synonyms {
        rows.push((d.span.start, named(p, &d.name, synonym_item(d))));
    }
    for d in &p.classes {
        rows.push((d.span.start, named(p, &d.name, class_item(d))));
    }
    for d in &p.instances {
        rows.push((d.span.start, instance_item(d)));
    }
    for d in &p.canonicals {
        rows.push((d.span.start, canonical_item(d)));
    }
    for d in &p.patterns {
        rows.push((d.span.start, named(p, &d.name, pattern_item(d))));
    }
    for d in &p.stable {
        rows.push((d.span.start, named(p, &d.name, stable_item(d))));
    }
    for d in &p.fns {
        let kind = if d.konst { "const" } else { "fn" };
        rows.push((d.span.start, named(p, &d.name, decl_value(d, kind))));
    }
    for d in &p.logic_fns {
        rows.push((d.span.start, named(p, &d.name, decl_value(d, "logic-fn"))));
    }
    rows.sort_by_key(|(lo, _)| *lo);
    rows.into_iter().map(|(_, v)| v).collect()
}

// Re-attach a named item's visibility and deprecation suggestion.
fn named(p: &Program, name: &str, mut v: Value) -> Value {
    let Some(o) = v.as_object_mut() else {
        return v;
    };
    if p.opaques.contains(name) {
        o.insert("vis".into(), json!("opaque"));
    } else if p.exports.contains(name) {
        o.insert("vis".into(), json!("pub"));
    }
    if let Some(msg) = p.deprecated.get(name) {
        o.insert("deprecated".into(), json!(msg));
    }
    v
}

// An object built from already-encoded members, each moved in. A nested value
// is never encoded a second time, so depth costs neither time nor native stack.
macro_rules! record {
    ($($key:literal: $value:expr),* $(,)?) => {{
        let mut m = Map::new();
        $(put(&mut m, $key, $value);)*
        Value::Object(m)
    }};
}

// The encodings of a sequence, in order. A loop because a closure cannot await.
macro_rules! each {
    ($items:expr, $item:pat => $value:expr) => {{
        let mut out = Vec::new();
        for $item in $items {
            out.push($value);
        }
        out
    }};
}

// An object carrying its node kind; every AST encoder starts here.
fn obj(kind: &str) -> Map<String, Value> {
    let mut m = Map::new();
    m.insert("kind".into(), json!(kind));
    m
}

fn sp(s: Span) -> Value {
    json!([s.start, s.end])
}

fn put(m: &mut Map<String, Value>, key: &str, v: Value) {
    m.insert(key.into(), v);
}

// Insert a list field, omitted when empty.
fn put_list(m: &mut Map<String, Value>, key: &str, vs: Vec<Value>) {
    if !vs.is_empty() {
        put(m, key, Value::Array(vs));
    }
}

fn put_strs(m: &mut Map<String, Value>, key: &str, ss: &[String]) {
    if !ss.is_empty() {
        put(m, key, json!(ss));
    }
}

fn put_flag(m: &mut Map<String, Value>, key: &str, set: bool) {
    if set {
        put(m, key, json!(true));
    }
}

fn import_item(i: &ImportDecl) -> Value {
    let mut m = obj("import");
    put(&mut m, "path", json!(i.path));
    if let Some(a) = &i.alias {
        put(&mut m, "alias", json!(a));
    }
    if let Some(ns) = &i.names {
        put(&mut m, "names", json!(ns));
    }
    put_flag(&mut m, "glob", i.glob);
    put_flag(&mut m, "reexport", i.reexport);
    put(&mut m, "span", sp(i.span));
    Value::Object(m)
}

fn data_item(d: &DataDecl) -> Value {
    let mut m = obj(if d.newtype { "newtype" } else { "data" });
    put(&mut m, "name", json!(d.name));
    put_strs(&mut m, "params", &d.params);
    put_list(
        &mut m,
        "param_kinds",
        d.param_kinds.iter().map(kind_value).collect(),
    );
    put_list(&mut m, "ctors", d.ctors.iter().map(ctor_value).collect());
    put_list(
        &mut m,
        "deriving",
        d.deriving
            .iter()
            .map(|(name, span)| json!({"name": name, "span": sp(*span)}))
            .collect(),
    );
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn ctor_value(c: &Ctor) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(c.name));
    put(&mut m, "span", sp(c.span));
    match c.shape() {
        CtorShape::Positional(args) => {
            put_list(&mut m, "args", args.iter().map(ty_value).collect());
        }
        CtorShape::Record(fields) => {
            put(
                &mut m,
                "fields",
                Value::Array(
                    fields
                        .iter()
                        .map(|(name, t)| record!("name": json!(name), "ty": ty_value(t)))
                        .collect(),
                ),
            );
        }
    }
    Value::Object(m)
}

fn effect_item(d: &EffectDecl) -> Value {
    let mut m = obj("effect");
    put(&mut m, "name", json!(d.name));
    put_strs(&mut m, "params", &d.params);
    put_list(&mut m, "ops", d.ops.iter().map(eff_op).collect());
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn eff_op(op: &EffOp) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(op.name));
    put_list(&mut m, "params", op.params.iter().map(ty_value).collect());
    put(&mut m, "ret", ty_value(&op.ret));
    put(&mut m, "span", sp(op.span));
    if !op.grade.is_default() {
        put(&mut m, "grade", json!(op.grade.word()));
    }
    Value::Object(m)
}

fn error_item(d: &ErrorDecl) -> Value {
    let mut m = obj("error");
    put(&mut m, "name", json!(d.name));
    put_list(&mut m, "params", d.params.iter().map(ty_value).collect());
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn alias_item(d: &AliasDecl) -> Value {
    let mut m = obj("effect-alias");
    put(&mut m, "name", json!(d.name));
    put_list(&mut m, "labels", d.labels.iter().map(eff_label).collect());
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn synonym_item(d: &SynonymDecl) -> Value {
    let mut m = obj("type-synonym");
    put(&mut m, "name", json!(d.name));
    put_strs(&mut m, "params", &d.params);
    put(&mut m, "ty", ty_value(&d.ty));
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn class_item(d: &ClassDecl) -> Value {
    let mut m = obj("class");
    put(&mut m, "name", json!(d.name));
    put(&mut m, "param", json!(d.param));
    put_strs(&mut m, "supers", &d.supers);
    put_list(
        &mut m,
        "methods",
        d.methods
            .iter()
            .map(|m| record!("name": json!(m.name), "span": sp(m.span), "ty": ty_value(&m.ty)))
            .collect(),
    );
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn instance_item(d: &InstanceDecl) -> Value {
    let mut m = obj("instance");
    put(&mut m, "name", json!(d.name));
    put(&mut m, "class", json!(d.class));
    put(&mut m, "head", ty_value(&d.head));
    put_list(
        &mut m,
        "context",
        d.context.iter().map(constraint_value).collect(),
    );
    put_list(
        &mut m,
        "methods",
        d.methods.iter().map(|f| decl_value(f, "fn")).collect(),
    );
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn canonical_item(d: &CanonicalDecl) -> Value {
    let mut m = obj("canonical");
    put(&mut m, "class", json!(d.class));
    put(&mut m, "head", ty_value(&d.head));
    put(&mut m, "name", json!(d.name));
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn pattern_item(d: &PatternDecl) -> Value {
    let mut m = obj("pattern");
    put(&mut m, "name", json!(d.name));
    put_strs(&mut m, "params", &d.params);
    put(&mut m, "for", json!(d.for_ty));
    put(&mut m, "view", expr_value(&d.view));
    if let Some(make) = &d.make {
        put(&mut m, "make", expr_value(make));
    }
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn stable_item(d: &StableDecl) -> Value {
    let mut m = obj("stable");
    put(&mut m, "name", json!(d.name));
    put_list(&mut m, "rungs", d.rungs.iter().map(rung_value).collect());
    put_list(
        &mut m,
        "converters",
        d.converters.iter().map(converter_value).collect(),
    );
    put_list(
        &mut m,
        "migrations",
        d.migrations.iter().map(migration_value).collect(),
    );
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn rung_value(r: &Rung) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(r.name));
    if let Some(base) = &r.base {
        put(&mut m, "base", json!(base));
    }
    put_list(&mut m, "fields", r.fields.iter().map(rung_field).collect());
    if let Some(frozen) = &r.frozen {
        put(&mut m, "frozen", json!(frozen));
    }
    put(&mut m, "span", sp(r.span));
    Value::Object(m)
}

fn rung_field(f: &RungField) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(f.name));
    put(&mut m, "ty", ty_value(&f.ty));
    if let Some(default) = &f.default {
        put(&mut m, "default", expr_value(default));
    }
    Value::Object(m)
}

fn converter_value(c: &Converter) -> Value {
    let mut m = Map::new();
    put(
        &mut m,
        "dir",
        json!(match c.dir {
            ConvDir::Upgrade => "upgrade",
            ConvDir::Downgrade => "downgrade",
        }),
    );
    put(&mut m, "from", json!(c.from));
    put(&mut m, "to", json!(c.to));
    put(&mut m, "base", expr_value(&c.base));
    put_list(
        &mut m,
        "overrides",
        c.overrides
            .iter()
            .map(|(name, e)| record!("name": json!(name), "value": expr_value(e)))
            .collect(),
    );
    put_strs(&mut m, "drop_loss", &c.drop_loss);
    put(&mut m, "span", sp(c.span));
    Value::Object(m)
}

fn migration_value(mig: &Migration) -> Value {
    let mut m = Map::new();
    put(&mut m, "from", json!(mig.from));
    put(&mut m, "to", json!(mig.to));
    put(
        &mut m,
        "route",
        match &mig.route {
            MigrationRoute::Auto => json!("auto"),
            MigrationRoute::Version(v) => record!(
                "upgrade": migration_dir(&v.upgrade),
                "downgrade": migration_dir(&v.downgrade),
            ),
        },
    );
    put(&mut m, "span", sp(mig.span));
    Value::Object(m)
}

fn migration_dir(d: &MigrationDir) -> Value {
    match d {
        MigrationDir::Auto => json!("auto"),
        MigrationDir::Expr(e) => expr_value(e),
    }
}

// -------------------------------------------------------------------------
// Declarations
// -------------------------------------------------------------------------

fn decl_value(d: &Decl, kind: &str) -> Value {
    let mut m = obj(kind);
    put(&mut m, "name", json!(d.name));
    put_list(&mut m, "params", d.params.iter().map(param_value).collect());
    if let Some(ret) = &d.ret {
        put(&mut m, "ret", ty_value(ret));
    }
    if let Some(labels) = &d.eff {
        let mut row = Map::new();
        put(
            &mut row,
            "labels",
            Value::Array(labels.iter().map(eff_label).collect()),
        );
        if let Some(tail) = &d.eff_tail {
            put(&mut row, "tail", json!(tail));
        }
        put(&mut m, "effects", Value::Object(row));
    }
    put_list(
        &mut m,
        "constraints",
        d.constraints.iter().map(constraint_value).collect(),
    );
    put(&mut m, "body", expr_value(&d.body));
    put_list(
        &mut m,
        "wheres",
        d.wheres
            .iter()
            .map(|(name, e)| record!("name": json!(name), "value": expr_value(e)))
            .collect(),
    );
    put_list(
        &mut m,
        "requires",
        d.requires.iter().map(expr_value).collect(),
    );
    put_list(
        &mut m,
        "ensures",
        d.ensures
            .iter()
            .map(|(binder, e)| record!("binder": json!(binder), "expr": expr_value(e)))
            .collect(),
    );
    if let Some(measure) = &d.decreases {
        put(&mut m, "decreases", expr_value(measure));
    }
    put_flag(&mut m, "test", d.test);
    match d.total {
        Total::No => {}
        Total::Prove => put(&mut m, "total", json!("prove")),
        Total::Assume => put(&mut m, "total", json!("assume")),
    }
    if let Some(word) = d.fip.render() {
        put(&mut m, "fip", json!(word));
    }
    put_flag(&mut m, "replayable", d.replayable);
    put_flag(&mut m, "no_alloc", d.no_alloc);
    put_flag(&mut m, CoeffectFact::BoundedStack.name(), d.bounded_stack);
    put_flag(&mut m, CoeffectFact::Linear.name(), d.linear);
    put(&mut m, "span", sp(d.span));
    Value::Object(m)
}

fn param_value(p: &Param) -> Value {
    Stack::new().enter(|stk| param_in(stk, p)).finish()
}

async fn param_in(stk: &mut Stk, p: &Param) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(p.name));
    // A pattern parameter's name is synthesized, so the pattern rides alongside
    // it; a consumer reconstructing the source reads the pattern when present.
    if let Some(pat) = &p.pat {
        put(&mut m, "pat", pattern_in(stk, pat).await);
    }
    if let Some(t) = &p.ty {
        put(&mut m, "ty", ty_in(stk, t).await);
    }
    put_flag(&mut m, "borrow", p.borrow);
    if let Some(default) = &p.default {
        put(&mut m, "default", expr_in(stk, default).await);
    }
    Value::Object(m)
}

fn constraint_value(c: &Constraint) -> Value {
    record!("class": json!(c.class), "ty": ty_value(&c.ty), "span": sp(c.span))
}

// -------------------------------------------------------------------------
// Types
// -------------------------------------------------------------------------

fn kind_value(k: &Kind) -> Value {
    Stack::new().enter(|stk| kind_in(stk, k)).finish()
}

async fn kind_in(stk: &mut Stk, k: &Kind) -> Value {
    match k {
        Kind::Type => json!("type"),
        Kind::Shape => json!("shape"),
        Kind::Row => json!("row"),
        Kind::Nat => json!("nat"),
        Kind::Fun(a, b) => record!(
            "from": stk.descend(|stk| kind_in(stk, a)).await,
            "to": stk.descend(|stk| kind_in(stk, b)).await,
        ),
    }
}

fn eff_label(l: &EffLabel) -> Value {
    Stack::new().enter(|stk| eff_label_in(stk, l)).finish()
}

async fn eff_label_in(stk: &mut Stk, l: &EffLabel) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(l.name));
    put_list(&mut m, "args", each!(&l.args, t => ty_in(stk, t).await));
    Value::Object(m)
}

async fn row_value(stk: &mut Stk, r: &Row) -> Value {
    let mut m = Map::new();
    match r {
        Row::Empty => put(&mut m, "labels", json!([])),
        Row::Cons(labels, tail) => {
            let labels = each!(labels, l => eff_label_in(stk, l).await);
            put(&mut m, "labels", Value::Array(labels));
            if let Some(t) = tail {
                put(&mut m, "tail", json!(t));
            }
        }
    }
    Value::Object(m)
}

fn ty_value(t: &Ty) -> Value {
    Stack::new().enter(|stk| ty_node(stk, t)).finish()
}

// Every nested type gets a heap frame, so type depth costs no native stack.
async fn ty_in(stk: &mut Stk, t: &Ty) -> Value {
    stk.descend(|stk| ty_node(stk, t)).await
}

async fn ty_node(stk: &mut Stk, t: &Ty) -> Value {
    match t {
        Ty::Int => json!({"kind": "int"}),
        Ty::I64 => json!({"kind": "i64"}),
        Ty::U64 => json!({"kind": "u64"}),
        Ty::Bool => json!({"kind": "bool"}),
        Ty::Unit => json!({"kind": "unit"}),
        Ty::Float => json!({"kind": "float"}),
        Ty::Char => json!({"kind": "char"}),
        Ty::Str => json!({"kind": "str"}),
        Ty::Var(name) => json!({"kind": "var", "name": name}),
        Ty::App(head, args) => {
            let mut m = obj("app");
            put(&mut m, "head", json!(head));
            put_list(&mut m, "args", each!(args, a => ty_in(stk, a).await));
            Value::Object(m)
        }
        // Desugar-internal; can never appear in a parse-time type, encoded for
        // totality so a walker over this function needs no unreachable arm.
        Ty::State(n) => json!({"kind": "state", "cell": n}),
        Ty::Forall(vars, body) => record!(
            "kind": json!("forall"),
            "vars": json!(vars),
            "ty": ty_in(stk, body).await,
        ),
        Ty::Fun(params, row, ret) => {
            let mut m = obj("fun");
            put_list(&mut m, "params", each!(params, p => ty_in(stk, p).await));
            put(&mut m, "effects", row_value(stk, row).await);
            put(&mut m, "ret", ty_in(stk, ret).await);
            Value::Object(m)
        }
        Ty::Con(name, args) => {
            let mut m = obj("con");
            put(&mut m, "name", json!(name));
            put_list(&mut m, "args", each!(args, a => ty_in(stk, a).await));
            Value::Object(m)
        }
        Ty::Tuple(items) => record!(
            "kind": json!("tuple"),
            "items": Value::Array(each!(items, t => ty_in(stk, t).await)),
        ),
        Ty::UnboxedTuple(items) => record!(
            "kind": json!("unboxed-tuple"),
            "items": Value::Array(each!(items, t => ty_in(stk, t).await)),
        ),
        Ty::UnboxedRecord(fields) => record!(
            "kind": json!("unboxed-record"),
            "fields": Value::Array(each!(fields, (name, ty) => record!(
                "name": json!(name),
                "ty": ty_in(stk, ty).await,
            ))),
        ),
        Ty::Shape(row) => record!("kind": json!("shape"), "row": row_value(stk, row).await),
        Ty::RowLit(row) => record!("kind": json!("row"), "row": row_value(stk, row).await),
        Ty::Nat(n) => json!({"kind": "nat", "value": n}),
        Ty::Coeffect(body, row) => record!(
            "kind": json!("usage"),
            "ty": ty_in(stk, body).await,
            "facts": json!(row.facts().iter().map(|f| f.name()).collect::<Vec<_>>()),
        ),
    }
}

// -------------------------------------------------------------------------
// Expressions
// -------------------------------------------------------------------------

fn expr_value(e: &SExpr) -> Value {
    Stack::new().enter(|stk| expr_in(stk, e)).finish()
}

// The spanned wrapper: every expression object carries its span; the
// parse-sugar bit appears as `synth` only when set. Node ids never appear.
// The node itself is encoded on a heap frame, so expression depth costs no
// native stack.
async fn expr_in(stk: &mut Stk, e: &SExpr) -> Value {
    let mut v = stk.descend(|stk| expr_node(stk, &e.node)).await;
    if let Some(o) = v.as_object_mut() {
        o.insert("span".into(), sp(e.span));
        if e.synth {
            o.insert("synth".into(), json!(true));
        }
    }
    v
}

async fn exprs(stk: &mut Stk, es: &[SExpr]) -> Vec<Value> {
    each!(es, e => expr_in(stk, e).await)
}

#[allow(clippy::too_many_lines)] // one arm per expression form; splitting would scatter the node vocabulary
async fn expr_node(stk: &mut Stk, e: &Expr) -> Value {
    match e {
        Expr::Int(i) => {
            let mut m = obj("int");
            put(&mut m, "value", json!(i.value.to_string()));
            match i.suffix {
                Suffix::None => {}
                Suffix::I64 => put(&mut m, "suffix", json!("i64")),
                Suffix::U64 => put(&mut m, "suffix", json!("u64")),
            }
            Value::Object(m)
        }
        // The shortest round-trip rendering, as a string: JSON numbers cannot
        // carry every f64 (non-finite values have no literal), and the decoded
        // value must be deterministic byte-for-byte.
        Expr::Float(x) => json!({"kind": "float", "value": format!("{x:?}")}),
        Expr::Char(c) => json!({"kind": "char", "value": c.to_string()}),
        Expr::Bool(b) => json!({"kind": "bool", "value": b}),
        Expr::Unit => json!({"kind": "unit"}),
        Expr::Str(s) => json!({"kind": "str", "value": s}),
        Expr::Var(name) => json!({"kind": "var", "name": name}),
        Expr::Hole(name) => json!({"kind": "hole", "name": name}),
        Expr::Bin(op, lhs, rhs) => record!(
            "kind": json!("bin"),
            "op": json!(op.spelling()),
            "lhs": expr_in(stk, lhs).await,
            "rhs": expr_in(stk, rhs).await,
        ),
        Expr::Neg(a) => record!("kind": json!("neg"), "expr": expr_in(stk, a).await),
        Expr::If(c, t, f) => record!(
            "kind": json!("if"),
            "cond": expr_in(stk, c).await,
            "then": expr_in(stk, t).await,
            "else": expr_in(stk, f).await,
        ),
        Expr::Let(name, value, body) => record!(
            "kind": json!("let"),
            "name": json!(name),
            "value": expr_in(stk, value).await,
            "body": expr_in(stk, body).await,
        ),
        Expr::Lam(params, body) => {
            let mut m = obj("lam");
            put_list(&mut m, "params", each!(params, p => param_in(stk, p).await));
            put(&mut m, "body", expr_in(stk, body).await);
            Value::Object(m)
        }
        Expr::Call(head, args) => {
            let mut m = obj("call");
            put(&mut m, "head", expr_in(stk, head).await);
            put_list(&mut m, "args", exprs(stk, args).await);
            Value::Object(m)
        }
        Expr::Pipe(lhs, rhs) => record!(
            "kind": json!("pipe"),
            "lhs": expr_in(stk, lhs).await,
            "rhs": expr_in(stk, rhs).await,
        ),
        Expr::Match(scrut, arms) => record!(
            "kind": json!("match"),
            "scrutinee": expr_in(stk, scrut).await,
            "arms": Value::Array(each!(arms, a => arm_value(stk, a).await)),
        ),
        Expr::List(items) => record!(
            "kind": json!("list"),
            "items": Value::Array(exprs(stk, items).await),
        ),
        Expr::Tuple(items) => record!(
            "kind": json!("tuple"),
            "items": Value::Array(exprs(stk, items).await),
        ),
        Expr::FieldAccess(base, name) => record!(
            "kind": json!("field"),
            "expr": expr_in(stk, base).await,
            "name": json!(name),
        ),
        Expr::UnboxedTuple(items) => record!(
            "kind": json!("unboxed-tuple"),
            "items": Value::Array(exprs(stk, items).await),
        ),
        Expr::UnboxedRecord(fields) => record!(
            "kind": json!("unboxed-record"),
            "fields": named_exprs(stk, fields).await,
        ),
        Expr::UnboxedField(base, name) => record!(
            "kind": json!("unboxed-field"),
            "expr": expr_in(stk, base).await,
            "name": json!(name),
        ),
        Expr::RecordCreate(name, fields) => record!(
            "kind": json!("record"),
            "name": json!(name),
            "fields": named_exprs(stk, fields).await,
        ),
        Expr::RecordUpdate(base, name, fields) => record!(
            "kind": json!("record-update"),
            "base": expr_in(stk, base).await,
            "name": json!(name),
            "fields": named_exprs(stk, fields).await,
        ),
        Expr::RecordUpdatePath(base, updates) => record!(
            "kind": json!("path-update"),
            "base": expr_in(stk, base).await,
            "updates": Value::Array(each!(updates, (steps, op) => record!(
                "path": path_steps(stk, steps).await,
                "op": path_op(stk, op).await,
            ))),
        ),
        Expr::Handle(body, arms, mode) => {
            let mut m = obj("handle");
            put(&mut m, "body", expr_in(stk, body).await);
            put_list(&mut m, "arms", each!(arms, a => handler_arm(stk, a).await));
            put_flag(&mut m, "partial", *mode == HandlerMode::Partial);
            Value::Object(m)
        }
        Expr::Mask(effect, body) => record!(
            "kind": json!("mask"),
            "effect": json!(effect),
            "body": expr_in(stk, body).await,
        ),
        Expr::Inst(base, args) => record!(
            "kind": json!("inst"),
            "expr": expr_in(stk, base).await,
            "args": json!(args),
        ),
        Expr::Index(base, index) => record!(
            "kind": json!("index"),
            "expr": expr_in(stk, base).await,
            "index": expr_in(stk, index).await,
        ),
        Expr::IndexSet(base, index, value) => record!(
            "kind": json!("index-set"),
            "expr": expr_in(stk, base).await,
            "index": expr_in(stk, index).await,
            "value": expr_in(stk, value).await,
        ),
        Expr::Ann(base, ty) => record!(
            "kind": json!("ann"),
            "expr": expr_in(stk, base).await,
            "ty": ty_in(stk, ty).await,
        ),
        Expr::Marker(m) => json!({
            "kind": "marker",
            "marker": match m {
                Marker::With => "with",
                Marker::Try => "try",
                Marker::Interp => "interp",
            },
        }),
        Expr::Sugar(s) => sugar_node(stk, s).await,
    }
}

async fn named_exprs(stk: &mut Stk, fields: &[(String, SExpr)]) -> Value {
    Value::Array(each!(fields, (name, e) => record!(
        "name": json!(name),
        "value": expr_in(stk, e).await,
    )))
}

#[allow(clippy::too_many_lines)] // one arm per sugar form; splitting would scatter the node vocabulary
async fn sugar_node(stk: &mut Stk, s: &Sugar<Surface>) -> Value {
    match s {
        Sugar::NamedHandle(name, body, arms) => {
            let mut m = obj("named-handle");
            put(&mut m, "name", json!(name));
            put(&mut m, "body", expr_in(stk, body).await);
            put_list(&mut m, "arms", each!(arms, a => handler_arm(stk, a).await));
            Value::Object(m)
        }
        Sugar::VarDecl(name, value, body) => record!(
            "kind": json!("var-decl"),
            "name": json!(name),
            "value": expr_in(stk, value).await,
            "body": expr_in(stk, body).await,
        ),
        Sugar::Assign(name, value) => record!(
            "kind": json!("assign"),
            "name": json!(name),
            "value": expr_in(stk, value).await,
        ),
        Sugar::IndexAssign(base, index, value) => record!(
            "kind": json!("index-assign"),
            "expr": expr_in(stk, base).await,
            "index": expr_in(stk, index).await,
            "value": expr_in(stk, value).await,
        ),
        Sugar::Throw(name, args) => {
            let mut m = obj("throw");
            put(&mut m, "name", json!(name));
            put_list(&mut m, "args", exprs(stk, args).await);
            Value::Object(m)
        }
        Sugar::TryCatch(body, arms) => record!(
            "kind": json!("try-catch"),
            "body": expr_in(stk, body).await,
            "arms": Value::Array(each!(arms, a => catch_arm(stk, a).await)),
        ),
        Sugar::For(binder, seq, quals, body) => {
            let mut m = obj("for");
            put(&mut m, "binder", json!(binder));
            put(&mut m, "seq", expr_in(stk, seq).await);
            put_list(&mut m, "quals", each!(quals, q => qualifier(stk, q).await));
            put(&mut m, "body", expr_in(stk, body).await);
            Value::Object(m)
        }
        Sugar::While(Some(cond), body) => record!(
            "kind": json!("while"),
            "cond": expr_in(stk, cond).await,
            "body": expr_in(stk, body).await,
        ),
        Sugar::While(None, body) => {
            record!("kind": json!("loop"), "body": expr_in(stk, body).await)
        }
        Sugar::Break => json!({"kind": "break"}),
        Sugar::Continue => json!({"kind": "continue"}),
        Sugar::Return(value) => {
            record!("kind": json!("return"), "value": expr_in(stk, value).await)
        }
        Sugar::Comp(head, binder, seq, quals) => {
            let mut m = obj("comprehension");
            put(&mut m, "head", expr_in(stk, head).await);
            put(&mut m, "binder", json!(binder));
            put(&mut m, "seq", expr_in(stk, seq).await);
            put_list(&mut m, "quals", each!(quals, q => qualifier(stk, q).await));
            Value::Object(m)
        }
        Sugar::Default(body, fallback) => record!(
            "kind": json!("default"),
            "expr": expr_in(stk, body).await,
            "fallback": expr_in(stk, fallback).await,
        ),
        Sugar::PathJoin(base, rest) => record!(
            "kind": json!("path_join"),
            "base": expr_in(stk, base).await,
            "rest": expr_in(stk, rest).await,
        ),
        Sugar::Cons(head, tail) => record!(
            "kind": json!("cons"),
            "head": expr_in(stk, head).await,
            "tail": expr_in(stk, tail).await,
        ),
        Sugar::Transact(body, fallback) => record!(
            "kind": json!("transact"),
            "body": expr_in(stk, body).await,
            "fallback": expr_in(stk, fallback).await,
        ),
        Sugar::Probe(name, body) => record!(
            "kind": json!("probe"),
            "name": json!(name),
            "body": expr_in(stk, body).await,
        ),
        Sugar::Reflect(kind, name) => {
            json!({"kind": "reflect", "decl": kind.as_str(), "name": name})
        }
        Sugar::OptChain(base, name) => record!(
            "kind": json!("opt-chain"),
            "expr": expr_in(stk, base).await,
            "name": json!(name),
        ),
        Sugar::Range(prefix, end) => record!(
            "kind": json!("range"),
            "prefix": Value::Array(exprs(stk, prefix).await),
            "end": expr_in(stk, end).await,
        ),
        Sugar::Compose(forward, lhs, rhs) => record!(
            "kind": json!("compose"),
            "dir": json!(if *forward { "forward" } else { "backward" }),
            "lhs": expr_in(stk, lhs).await,
            "rhs": expr_in(stk, rhs).await,
        ),
        Sugar::ReadPath(base, steps) => record!(
            "kind": json!("read-path"),
            "base": expr_in(stk, base).await,
            "path": path_steps(stk, steps).await,
        ),
    }
}

async fn arm_value(stk: &mut Stk, a: &Arm) -> Value {
    let mut m = Map::new();
    put(&mut m, "pat", pattern_in(stk, &a.pat).await);
    if let Some(g) = &a.guard {
        put(&mut m, "guard", expr_in(stk, g).await);
    }
    put(&mut m, "body", expr_in(stk, &a.body).await);
    Value::Object(m)
}

async fn handler_arm(stk: &mut Stk, a: &HandlerArm) -> Value {
    match a {
        HandlerArm::Return(binder, body) => record!(
            "kind": json!("return"),
            "binder": json!(binder),
            "body": expr_in(stk, body).await,
        ),
        HandlerArm::Op(op, params, resume, body) => record!(
            "kind": json!("op"),
            "op": json!(op),
            "params": json!(params),
            "resume": json!(resume),
            "body": expr_in(stk, body).await,
        ),
        HandlerArm::Sugar(SugarArm::Once(op, params, body)) => record!(
            "kind": json!("once"),
            "op": json!(op),
            "params": json!(params),
            "body": expr_in(stk, body).await,
        ),
        HandlerArm::Sugar(SugarArm::Val(name, body)) => record!(
            "kind": json!("val"),
            "name": json!(name),
            "body": expr_in(stk, body).await,
        ),
        HandlerArm::Finally(body) => {
            record!("kind": json!("finally"), "body": expr_in(stk, body).await)
        }
        HandlerArm::Sugar(SugarArm::Never(op, params, body)) => record!(
            "kind": json!("never"),
            "op": json!(op),
            "params": json!(params),
            "body": expr_in(stk, body).await,
        ),
    }
}

async fn catch_arm(stk: &mut Stk, a: &CatchArm) -> Value {
    let mut m = Map::new();
    put(&mut m, "name", json!(a.name));
    put_strs(&mut m, "binders", &a.binders);
    put(&mut m, "body", expr_in(stk, &a.body).await);
    put(&mut m, "span", sp(a.span));
    Value::Object(m)
}

async fn qualifier(stk: &mut Stk, q: &Qualifier) -> Value {
    match q {
        Qualifier::Guard(e) => {
            record!("kind": json!("guard"), "expr": expr_in(stk, e).await)
        }
        Qualifier::Bind(name, e) => record!(
            "kind": json!("bind"),
            "name": json!(name),
            "value": expr_in(stk, e).await,
        ),
    }
}

async fn path_steps(stk: &mut Stk, steps: &[PathStep]) -> Value {
    Value::Array(each!(steps, s => match s {
        PathStep::Field(name) => json!({"kind": "field", "name": name}),
        PathStep::Each => json!({"kind": "each"}),
        PathStep::Case(name) => json!({"kind": "case", "name": name}),
        PathStep::Index(e) => record!("kind": json!("index"), "expr": expr_in(stk, e).await),
        PathStep::Where(e) => record!("kind": json!("where"), "expr": expr_in(stk, e).await),
    }))
}

async fn path_op(stk: &mut Stk, op: &PathOp) -> Value {
    match op {
        PathOp::Set(e) => record!("kind": json!("set"), "expr": expr_in(stk, e).await),
        PathOp::Modify(e) => record!("kind": json!("modify"), "expr": expr_in(stk, e).await),
    }
}

// -------------------------------------------------------------------------
// Patterns
// -------------------------------------------------------------------------

async fn pattern_in(stk: &mut Stk, p: &S<Pattern>) -> Value {
    let mut v = stk.descend(|stk| pattern_node(stk, &p.node)).await;
    if let Some(o) = v.as_object_mut() {
        o.insert("span".into(), sp(p.span));
        if p.synth {
            o.insert("synth".into(), json!(true));
        }
    }
    v
}

async fn pattern_node(stk: &mut Stk, p: &Pattern) -> Value {
    match p {
        Pattern::Wild => json!({"kind": "wild"}),
        Pattern::Var(name) => json!({"kind": "var", "name": name}),
        Pattern::Int(i) => {
            let mut m = obj("int");
            put(&mut m, "value", json!(i.value.to_string()));
            match i.suffix {
                Suffix::None => {}
                Suffix::I64 => put(&mut m, "suffix", json!("i64")),
                Suffix::U64 => put(&mut m, "suffix", json!("u64")),
            }
            Value::Object(m)
        }
        Pattern::Float(x) => json!({"kind": "float", "value": format!("{x:?}")}),
        Pattern::Char(c) => json!({"kind": "char", "value": c.to_string()}),
        Pattern::Bool(b) => json!({"kind": "bool", "value": b}),
        Pattern::Ctor(name, args) => {
            let mut m = obj("ctor");
            put(&mut m, "name", json!(name));
            put_list(&mut m, "args", each!(args, a => pattern_in(stk, a).await));
            Value::Object(m)
        }
        Pattern::Tuple(items) => record!(
            "kind": json!("tuple"),
            "items": Value::Array(each!(items, p => pattern_in(stk, p).await)),
        ),
        Pattern::Record(name, fields, rest) => {
            let mut m = obj("record");
            put(&mut m, "name", json!(name));
            let fields = each!(fields, (field, pat) => record!(
                "name": json!(field),
                "pat": pattern_in(stk, pat).await,
            ));
            put_list(&mut m, "fields", fields);
            put_flag(&mut m, "rest", *rest);
            Value::Object(m)
        }
        Pattern::Or(alts) => record!(
            "kind": json!("or"),
            "alts": Value::Array(each!(alts, p => pattern_in(stk, p).await)),
        ),
    }
}

// The diagnostics envelope: the embedded source and every syntax-boundary
// diagnostic the lexer or parser produced for it, in source order. An accepted
// file exports an empty list, so acceptance and refusal share one schema.
#[derive(Serialize)]
struct SyntaxDiagnostics {
    schema: FormatTag,
    compiler: &'static str,
    source: SourceInfo,
    diagnostics: Vec<DiagnosticRow>,
}

// One diagnostic: the stable append-only code, the phase that raised it, the
// primary half-open byte span (a lex fault is a caret, `lo == hi`), and the
// rendered message. `expected` carries the parser's canonical expectation set
// when it has one; related spans are reserved (always present, possibly empty)
// so existing readers accept populated lists without a schema change.
#[derive(Serialize)]
struct DiagnosticRow {
    code: &'static str,
    phase: &'static str,
    span: [usize; 2],
    message: String,
    expected: Vec<String>,
    related: Vec<[usize; 2]>,
}

/// Render the `syntax-diagnostics` seam for one source file: lex, then parse,
/// and report every syntax-boundary refusal against the user-relative source.
/// A file that lexes and parses cleanly exports the empty diagnostic list.
#[must_use]
pub(super) fn dump_syntax_diagnostics(full: &str) -> String {
    let base = SourceMap::new(full).prelude_len();
    let user = &full[base..];
    let mut diagnostics = Vec::new();
    match lex(user) {
        Err(e) => {
            let at = e.offset();
            diagnostics.push(DiagnosticRow {
                code: e.code(),
                phase: ErrorPhase::Lex.as_str(),
                span: [at, at],
                message: e.to_string(),
                expected: Vec::new(),
                related: Vec::new(),
            });
        }
        Ok(_) => {
            if let Err(e) = parse(user) {
                let span = e.span();
                diagnostics.push(DiagnosticRow {
                    code: e.code(),
                    phase: ErrorPhase::Parse.as_str(),
                    span: [span.start, span.end],
                    message: e.to_string(),
                    expected: e.expected().to_vec(),
                    related: Vec::new(),
                });
            }
        }
    }
    let doc = SyntaxDiagnostics {
        schema: SYNTAX_DIAGNOSTICS_SCHEMA,
        compiler: COMPILER_VERSION,
        source: source_info(user),
        diagnostics,
    };
    serde_json::to_string_pretty(&doc).unwrap_or_default()
}
