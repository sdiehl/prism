pub use prism_common::limits::MAX_NESTING;
use std::collections::{BTreeMap, BTreeSet};

use lalrpop_util::ParseError::{
    ExtraToken, InvalidToken, UnrecognizedEof, UnrecognizedToken, User,
};
use marginalia::{Span, TriviaTable};

use crate::ast::NameSites;
use crate::ast::{Expr, Item, Program, Vis, S};
use crate::error::{LexError, ParseError, SourceMap};
use crate::grammar::ProgramParser;
use crate::lex::{lex, lex_raw, LexSpanned, Token};
use crate::ExprParser;

#[derive(Debug)]
pub struct ParseResult {
    pub program: Program,
    pub trivia: TriviaTable,
}

// Cap on how many expected tokens a syntax error lists before eliding the rest.
const MAX_EXPECTED_SHOWN: usize = 8;

// Refuse hostile nesting before the parser builds any tree: one linear pass
// over the token stream, refusing at the first token that crosses the budget.
// Nothing deep exists at that point, so the refusal allocates nothing that then
// needs deep destruction. The scan is a bound, not a validator: an unbalanced
// stream passes here and fails in the parser with its ordinary diagnostic.
fn check_nesting(tokens: &[LexSpanned]) -> Result<(), ParseError> {
    let mut depth = 0_usize;
    for (start, token, end) in tokens {
        match token {
            Token::LParen
            | Token::LBrace
            | Token::LBracket
            | Token::VOpen
            | Token::InterpStart(_) => {
                depth += 1;
                if depth > MAX_NESTING {
                    return Err(ParseError::depth(Span::new(*start, *end)));
                }
            }
            Token::RParen | Token::RBrace | Token::RBracket | Token::VClose => {
                depth = depth.saturating_sub(1);
            }
            Token::InterpEnd(_) => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    Ok(())
}

fn from_lex(src: &str, e: &LexError) -> ParseError {
    ParseError::syntax(
        Span::new(e.offset(), e.offset()),
        format!("{e} at {}", SourceMap::new(src).at(e.offset())),
        Vec::new(),
    )
}

/// # Errors
/// Fails on lex or syntax errors.
pub fn parse_expr(src: &str) -> Result<S<Expr>, ParseError> {
    let (tokens, _) = lex_raw(src).map_err(|e| from_lex(src, &e))?;
    check_nesting(&tokens)?;
    ExprParser::new()
        .parse(tokens)
        .map_err(|e| from_lalrpop(src, &e))
}

/// Whether `src` fails to parse as an expression only because it ends early.
///
/// An interactive caller uses this to keep reading more lines. An open string,
/// unfinished interpolation, or a parse that wants more tokens at EOF all count.
#[must_use]
pub fn incomplete(src: &str) -> bool {
    match lex_raw(src) {
        Err(LexError::UnterminatedString { .. } | LexError::UnterminatedHole { .. }) => true,
        Err(_) => false,
        Ok((tokens, _)) => matches!(
            ExprParser::new().parse(tokens),
            Err(lalrpop_util::ParseError::UnrecognizedEof { .. })
        ),
    }
}

/// # Errors
/// Fails on lex or syntax errors.
pub fn parse(src: &str) -> Result<ParseResult, ParseError> {
    let (tokens, trivia) = lex(src).map_err(|e| from_lex(src, &e))?;
    parse_tokens(src, tokens, trivia)
}

/// Parse a candidate layout stream only after validating it against the
/// authoritative lexer. Retain Rust trivia for reflection.
///
/// # Errors
/// Rejects lex errors, token differences and invalid syntax.
pub fn parse_verified(src: &str, candidate: Vec<LexSpanned>) -> Result<ParseResult, ParseError> {
    let (reference, trivia) = lex(src).map_err(|e| from_lex(src, &e))?;
    if reference != candidate {
        return Err(ParseError::syntax(
            Span::default(),
            "worker layout differs from source".into(),
            Vec::new(),
        ));
    }
    parse_tokens(src, candidate, trivia)
}

fn parse_tokens(
    src: &str,
    tokens: Vec<LexSpanned>,
    trivia: TriviaTable,
) -> Result<ParseResult, ParseError> {
    check_nesting(&tokens)?;
    let names = tokens
        .iter()
        .filter_map(|(start, tok, _)| match tok {
            Token::Ident(name) | Token::UIdent(name) => Some((*start, name.clone())),
            _ => None,
        })
        .collect();
    let mut locals = Vec::new();
    let items = ProgramParser::new()
        .parse(&mut locals, tokens)
        .map_err(|e| from_lalrpop(src, &e))?;
    let mut types = Vec::new();
    let mut effects = Vec::new();
    let mut errors = Vec::new();
    let mut aliases = Vec::new();
    let mut synonyms = Vec::new();
    let mut classes = Vec::new();
    let mut instances = Vec::new();
    let mut canonicals = Vec::new();
    let mut patterns = Vec::new();
    let mut fns = Vec::new();
    let mut logic_fns = Vec::new();
    let mut stable = Vec::new();
    let mut imports = Vec::new();
    let mut exports = BTreeSet::new();
    let mut opaques = BTreeSet::new();
    let mut deprecated = BTreeMap::new();
    // A `deprecated "..."` item attaches to the next declaration, so carry it
    // across the loop step. Set once, consumed by the following named decl.
    let mut pending_dep: Option<(Span, String)> = None;
    for (vis, item) in items {
        if let Item::Deprecated(span, msg) = item {
            if pending_dep.is_some() {
                return Err(ParseError::syntax(
                    span,
                    "a `deprecated` annotation must be followed by a declaration".into(),
                    Vec::new(),
                ));
            }
            pending_dep = Some((span, msg));
            continue;
        }
        let name = export_name(&item).map(str::to_owned);
        if let Some((dspan, dmsg)) = pending_dep.take() {
            match &name {
                Some(n) => {
                    deprecated.insert(n.clone(), dmsg);
                }
                None => {
                    return Err(ParseError::syntax(
                        dspan,
                        "a `deprecated` annotation must precede a named declaration".into(),
                        Vec::new(),
                    ));
                }
            }
        }
        if vis != Vis::Priv {
            if let Some(name) = &name {
                exports.insert(name.clone());
                if vis == Vis::Opaque {
                    opaques.insert(name.clone());
                }
            }
        }
        match item {
            Item::Import(mut i) => {
                // `pub import` re-exports; the parse-time export set stays own-only
                // (re-exports are propagated during resolution).
                i.reexport = vis == Vis::Pub;
                imports.push(i);
            }
            Item::Data(d) => types.push(d),
            Item::Effect(e) => effects.push(e),
            Item::Error(e) => errors.push(e),
            Item::Alias(a) => aliases.push(a),
            Item::Synonym(s) => synonyms.push(s),
            Item::Class(c) => classes.push(c),
            Item::Instance(i) => instances.push(i),
            Item::Canonical(c) => canonicals.push(c),
            Item::Pattern(p) => patterns.push(p),
            Item::Fn(f) => fns.push(f),
            Item::LogicFn(f) => logic_fns.push(f),
            Item::Stable(s) => stable.push(s),
            Item::Deprecated(..) => unreachable!("attached to the next decl above"),
        }
    }
    if let Some((span, _)) = pending_dep {
        return Err(ParseError::syntax(
            span,
            "a `deprecated` annotation must be followed by a declaration".into(),
            Vec::new(),
        ));
    }
    Ok(ParseResult {
        program: Program {
            sites: NameSites {
                tokens: names,
                locals: locals.into_iter().map(|s| s.start).collect(),
            },
            bindings: BTreeMap::new(),
            standard_types: BTreeSet::new(),
            types,
            effects,
            errors,
            aliases,
            synonyms,
            classes,
            instances,
            stable,
            canonicals,
            patterns,
            fns,
            logic_fns,
            imports,
            exports,
            opaques,
            deprecated,
            // Filled by name resolution, which is where the prelude's import
            // scope and the user's own binders are both in hand.
            prelude_captures: BTreeMap::new(),
            prelude_end: SourceMap::new(src).prelude_len(),
        },
        trivia,
    })
}

// The name a `pub` item exports. Instances are always global, so `pub` on one
// is a no-op rather than an export.
fn export_name(item: &Item) -> Option<&str> {
    match item {
        Item::Data(d) => Some(&d.name),
        Item::Effect(e) => Some(&e.name),
        Item::Error(e) => Some(&e.name),
        Item::Alias(a) => Some(&a.name),
        Item::Synonym(s) => Some(&s.name),
        Item::Class(c) => Some(&c.name),
        Item::Pattern(p) => Some(&p.name),
        Item::Fn(f) | Item::LogicFn(f) => Some(&f.name),
        Item::Stable(s) => Some(&s.name),
        Item::Instance(_) | Item::Canonical(_) | Item::Import(_) | Item::Deprecated(..) => None,
    }
}

// LALRPOP reports a terminal by its grammar-source alias spelling, so the
// lambda alias arrives escaped; every other alias is already the token wire
// name the `syntax-tokens` artifact uses.
fn wire_name(raw: &str) -> String {
    let t = raw.trim_matches('"');
    if t == r"\\" {
        "\\".into()
    } else {
        t.into()
    }
}

// The canonical expectation set: token wire names, deduplicated and sorted so
// the set does not depend on grammar table order and survives harmless grammar
// refactors byte-identically.
fn canonical_expected(expected: &[String]) -> Vec<String> {
    let mut names: Vec<String> = expected.iter().map(|e| wire_name(e)).collect();
    names.sort_unstable();
    names.dedup();
    names
}

fn expected_name(raw: &str) -> String {
    match raw.trim_matches('"') {
        "v{" => "start of block".into(),
        "v}" => "end of block".into(),
        "v;" => "end of statement".into(),
        "ident" => "identifier".into(),
        "uid" => "uppercase identifier".into(),
        "int" => "integer literal".into(),
        "float" => "float literal".into(),
        "str" | "istart" | "imid" | "iend" => "string literal".into(),
        r"\\" => r"'\'".into(),
        t => format!("'{t}'"),
    }
}

fn expected_list(expected: &[String]) -> String {
    let mut names: Vec<String> = Vec::new();
    for e in expected {
        let n = expected_name(e);
        if !names.contains(&n) {
            names.push(n);
        }
    }
    let tail = if names.len() > MAX_EXPECTED_SHOWN {
        ", ..."
    } else {
        ""
    };
    names.truncate(MAX_EXPECTED_SHOWN);
    format!("{}{tail}", names.join(", "))
}

fn from_lalrpop(
    src: &str,
    e: &lalrpop_util::ParseError<usize, Token, (Span, String)>,
) -> ParseError {
    let map = SourceMap::new(src);
    match e {
        InvalidToken { location } => ParseError::syntax(
            Span::new(*location, *location),
            "invalid token".into(),
            Vec::new(),
        ),
        UnrecognizedEof { location, expected } => {
            let mut msg = format!("unexpected end of input at {}", map.at(*location));
            if !expected.is_empty() {
                msg = format!("{msg}, expected {}", expected_list(expected));
            }
            ParseError::eof(
                Span::new(*location, *location),
                msg,
                canonical_expected(expected),
            )
        }
        UnrecognizedToken { token, expected } => {
            // A keyword where a name belongs is a common and confusing mistake —
            // `let stable = 1` — and "unexpected" reads as though the word were a
            // typo. Say what is actually wrong instead.
            let msg = if Token::is_keyword(token.1.text()) {
                format!(
                    "{} is a keyword, so it cannot be used as a name here ({})",
                    token.1,
                    map.at(token.0)
                )
            } else {
                format!(
                    "unexpected {} at {}, expected {}",
                    token.1,
                    map.at(token.0),
                    expected_list(expected)
                )
            };
            ParseError::syntax(
                Span::new(token.0, token.2),
                msg,
                canonical_expected(expected),
            )
        }
        ExtraToken { token } => ParseError::syntax(
            Span::new(token.0, token.2),
            format!("extra token {}", token.1),
            Vec::new(),
        ),
        User { error: (span, msg) } => ParseError::syntax(*span, msg.clone(), Vec::new()),
    }
}

#[cfg(test)]
mod keyword_tests {
    use super::{parse, parse_verified};
    use crate::lex::lex;

    #[test]
    fn verified_stream_rejects_stale_spans() {
        let source = "fn f() = 1";
        let (mut tokens, _) = lex(source).unwrap();
        parse_verified(source, tokens.clone()).unwrap();
        tokens.pop();
        assert!(parse_verified(source, tokens).is_err());
    }

    // A keyword where a name belongs is a natural mistake — `let stable = 1` — and
    // "unexpected" read as though the word were a typo, listing `(`, an identifier
    // and a qual that the author never wanted. The message should name the actual
    // problem instead.
    #[test]
    fn a_keyword_in_a_binding_position_names_itself() {
        let err = parse(
            r"fn main() =
  let stable = 1
  stable
",
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("'stable' is a keyword"), "message was: {msg}");
        assert!(
            !msg.contains("unexpected"),
            "message still says unexpected: {msg}"
        );
    }

    // The old wording must survive for tokens that genuinely are unexpected, since
    // it is the right thing to say about them.
    #[test]
    fn an_ordinary_unexpected_token_still_reads_as_unexpected() {
        let err = parse("fn main() = 1 +\n").unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("unexpected"), "message was: {msg}");
    }
}

#[cfg(test)]
mod nesting_tests {
    use super::{parse, parse_expr, MAX_NESTING};

    fn parens(depth: usize) -> String {
        format!("{}1{}", "(".repeat(depth), ")".repeat(depth))
    }

    // The budget is a refusal before any tree exists, so a hostile source one
    // level past it answers the stable depth code instead of exhausting the
    // stack. The refusal must not depend on the stream ever balancing: the
    // closers below are never reached.
    #[test]
    fn hostile_nesting_is_refused_with_the_depth_code() {
        let err = parse_expr(&parens(MAX_NESTING + 1)).unwrap_err();
        assert_eq!(err.code(), "E7102");
        let src = format!("fn f() : Int = {}", parens(MAX_NESTING + 1));
        let err = parse(&src).unwrap_err();
        assert_eq!(err.code(), "E7102");
    }

    // At the budget itself the scan stays silent and the parser builds the
    // tree, so the bound is exactly `MAX_NESTING`, not one below it.
    #[test]
    fn nesting_at_the_budget_still_parses() {
        parse_expr(&parens(MAX_NESTING)).expect("an expression at the budget parses");
    }
}
