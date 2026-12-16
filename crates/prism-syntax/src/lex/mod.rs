mod token;

pub mod highlight;

use token::LexFail;
pub use token::Token;
pub(crate) use token::{starts_raw, RAW_CLOSE};

use std::convert::Infallible;

use logos::Logos;
use marginalia::{TriviaLexer, TriviaTable};
use offsides::{Layout, LayoutConfig, LayoutLexer, LayoutMode, OpenerRule};

use crate::error::LexError;

pub type LexSpanned = (usize, Token, usize);

const fn opens_block(t: &Token) -> bool {
    matches!(
        t,
        Token::Eq
            | Token::Then
            | Token::Else
            | Token::FatArrow
            | Token::Of
            | Token::With
            | Token::Handler
            | Token::Fn
            | Token::Try
            | Token::Catch
            | Token::Transact
            | Token::Do
            | Token::Where
            // `loop <block>` opens directly; `while cond do <block>` opens at `do`.
            | Token::Loop
            // The synthetic head opener (see `inject_decl_openers`): a `class`,
            // `instance`, or `effect` body is the indented block after it.
            | Token::VHead
    )
}

// The declaration keywords whose body is a bare-indent layout block: `class`,
// `instance`, `effect`. Their heads end the line with no trailing block-opener
// keyword, so `inject_decl_openers` splices a `VHead` where the elided `where`
// would sit.
const fn opens_decl_body(t: &Token) -> bool {
    matches!(t, Token::Class | Token::Instance | Token::Effect)
}

// Whether the source between two adjacent tokens stays on one line, i.e. the
// second token has not moved to a fresh line.
fn same_line(src: &str, prev_hi: usize, next_lo: usize) -> bool {
    !src[prev_hi..next_lo].contains('\n')
}

// Splice a synthetic `VHead` opener after each `class`/`instance`/`effect` head
// so its following indented members lex as a layout body. The head runs to the
// last token sharing the keyword's line; the opener is a zero-width token at the
// head's end. In brace form (`class Foo(a) {`) the `{` is the head's last token,
// so the opener lands inside the bracket group where the layout pass ignores it,
// leaving the brace to be reported by the grammar's flip rule.
fn inject_decl_openers(clean: Vec<LexSpanned>, src: &str) -> Vec<LexSpanned> {
    let mut out = Vec::with_capacity(clean.len() + 8);
    let mut it = clean.into_iter().peekable();
    while let Some((lo, tok, hi)) = it.next() {
        let head = opens_decl_body(&tok);
        let mut end = hi;
        out.push((lo, tok, hi));
        if head {
            while let Some(&(next_lo, _, next_hi)) = it.peek() {
                if same_line(src, end, next_lo) {
                    let n = it.next().expect("peeked");
                    end = next_hi;
                    out.push(n);
                } else {
                    break;
                }
            }
            out.push((end, Token::VHead, end));
        }
    }
    out
}

// `LexFail` offsets are absolute within the lexed slice; `base` is the
// slice's offset in `src` and `tok` the failing token's start.
const fn lift(e: LexFail, base: usize, tok: usize) -> LexError {
    match e {
        LexFail::Invalid => LexError::Invalid { offset: base + tok },
        LexFail::Hole { offset } => LexError::UnterminatedHole {
            offset: base + offset,
        },
        LexFail::Str { offset } => LexError::UnterminatedString {
            offset: base + offset,
        },
        LexFail::NumberSep { offset } => LexError::NumberSeparator {
            offset: base + offset,
        },
    }
}

// Interpolated literals split recursively, so a hole may itself contain one.
fn emit(
    start: usize,
    end: usize,
    tok: Token,
    src: &str,
    out: &mut Vec<LexSpanned>,
) -> Result<(), LexError> {
    // A raw literal has no holes to split: a brace in its body is a brace.
    if matches!(tok, Token::StringLit(_))
        && !token::starts_raw(src, start)
        && token::has_hole(&src[start + 1..end - 1])
    {
        split_interp(start, end, src, out)
    } else {
        out.push((start, tok, end));
        Ok(())
    }
}

// `"a {x} b"` splits into InterpStart("a ") / hole tokens / InterpEnd(" b").
// Segments are recooked here and hole text is re-lexed at its absolute offset,
// so spans inside holes point at the real source and the layout pass never
// sees a string-internal `{`.
fn split_interp(
    start: usize,
    end: usize,
    src: &str,
    out: &mut Vec<LexSpanned>,
) -> Result<(), LexError> {
    let inner: Vec<(usize, char)> = src[start + 1..end - 1]
        .char_indices()
        .map(|(i, c)| (start + 1 + i, c))
        .collect();
    let mut i = 0;
    let mut seg = String::new();
    let mut seg_from = start;
    let mut first = true;
    while i < inner.len() {
        let (p, c) = inner[i];
        match c {
            '\\' => {
                let &(ep, ec) = inner.get(i + 1).ok_or(LexError::Invalid { offset: p })?;
                seg.push(token::unescape(ec).ok_or(LexError::Invalid { offset: ep })?);
                i += 2;
            }
            '{' => {
                // The hole runs to its matching `}`, found by the shared automaton
                // so a nested string literal's quotes and braces are not miscounted.
                let Some((close, next)) = token::Scanner::scan_hole(&inner, i + 1) else {
                    return Err(LexError::UnterminatedHole { offset: p });
                };
                if src[p + 1..close].trim().is_empty() {
                    return Err(LexError::EmptyHole { offset: p });
                }
                let text = std::mem::take(&mut seg);
                let tok = if first {
                    Token::InterpStart(text)
                } else {
                    Token::InterpMid(text)
                };
                out.push((seg_from, tok, p + 1));
                first = false;
                for (res, sp) in Token::lexer(&src[p + 1..close]).spanned() {
                    match res {
                        Ok(t) => emit(p + 1 + sp.start, p + 1 + sp.end, t, src, out)?,
                        Err(e) => return Err(lift(e, p + 1, sp.start)),
                    }
                }
                seg_from = close;
                i = next;
            }
            c => {
                seg.push(c);
                i += 1;
            }
        }
    }
    out.push((seg_from, Token::InterpEnd(seg), end));
    Ok(())
}

/// # Errors
/// Fails on invalid tokens or unterminated strings.
pub fn lex_raw(src: &str) -> Result<(Vec<LexSpanned>, TriviaTable), LexError> {
    let mut split = Vec::new();
    for (res, span) in Token::lexer(src).spanned() {
        match res {
            Ok(tok) => emit(span.start, span.end, tok, src, &mut split)?,
            Err(e) => return Err(lift(e, 0, span.start)),
        }
    }
    let mut trivia = TriviaLexer::new(split.into_iter().map(Ok::<_, usize>), src);
    let mut clean = Vec::new();
    for item in &mut trivia {
        match item {
            Ok(t) => clean.push(t),
            Err(offset) => return Err(LexError::Invalid { offset }),
        }
    }
    let table = trivia.into_table();
    Ok((clean, table))
}

/// # Errors
/// Fails on invalid tokens, unterminated strings, or layout errors.
pub fn lex(src: &str) -> Result<(Vec<LexSpanned>, TriviaTable), LexError> {
    let (clean, table) = lex_raw(src)?;
    let clean = inject_decl_openers(clean, src);
    Ok((layout(src, layout_positions(src, clean)), table))
}

// Preserve a real token's start alongside the position used for indentation.
// Virtual tokens take their positions from the layout engine.
struct LayoutToken {
    start: Option<usize>,
    token: Token,
}

impl Layout for LayoutToken {
    fn v_open() -> Self {
        Self {
            start: None,
            token: Token::VOpen,
        }
    }
    fn v_close() -> Self {
        Self {
            start: None,
            token: Token::VClose,
        }
    }
    fn v_sep() -> Self {
        Self {
            start: None,
            token: Token::VSemi,
        }
    }
}

type LayoutItem = (usize, LayoutToken, usize);

// Conditional openers and indentation comparisons only inspect a column
// on the first token of a line. Offsides scans the whole line prefix for
// every lookup, so use column zero for interior tokens. Ends stay exact
// for multiline tokens and virtual separators and closes. A virtual open
// always uses a line's first token.
fn layout_positions(src: &str, tokens: Vec<LexSpanned>) -> impl Iterator<Item = LayoutItem> + '_ {
    let mut previous = None;
    let mut line_start = 0;
    tokens.into_iter().map(move |(lo, token, hi)| {
        let mut position = lo;
        if let Some(prev) = previous.replace(lo) {
            if let Some(newline) = src[prev..lo].rfind('\n') {
                line_start = prev + newline + 1;
            } else {
                position = line_start;
            }
        }
        (
            position,
            LayoutToken {
                start: Some(lo),
                token,
            },
            hi,
        )
    })
}

fn layout(src: &str, tokens: impl Iterator<Item = LayoutItem>) -> Vec<LexSpanned> {
    let cfg = LayoutConfig::new(|t: &LayoutToken| opens_block(&t.token))
        .with_mode(LayoutMode::Eager)
        .with_opener_rule(OpenerRule::Conditional)
        .with_brackets(
            |t| matches!(t.token, Token::LParen | Token::LBracket | Token::LBrace),
            |t| matches!(t.token, Token::RParen | Token::RBracket | Token::RBrace),
        )
        .with_carry_openers(|t| matches!(t.token, Token::Fn));
    let input = tokens.map(Ok::<_, Infallible>);
    LayoutLexer::new(input, src, cfg)
        .filter_map(|item| {
            let Ok((lo, LayoutToken { start, token }, hi)) = item;
            (token != Token::VHead).then_some((start.unwrap_or(lo), token, hi))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::fmt::Write;

    use super::{inject_decl_openers, layout, layout_positions, lex, lex_raw, LayoutToken};

    const BINDINGS: usize = 4_000;

    #[test]
    fn nested_let_column_work_is_bounded_by_source_bytes() {
        let mut src = String::from("fn main() =\n  ");
        for i in 0..BINDINGS {
            write!(src, "let x{i} = {i} in ").unwrap();
        }
        src.push_str("()");
        let (tokens, _) = lex_raw(&src).unwrap();
        let tokens = layout_positions(&src, tokens);
        // Each lookup scans from the preceding newline. No two lookups
        // should pay for the same byte of a long line.
        let prefix_bytes: usize = tokens
            .map(|(lo, _, _)| {
                let prefix = &src[..lo];
                prefix.len() - prefix.rfind('\n').map_or(0, |i| i + 1)
            })
            .sum();
        assert!(prefix_bytes <= src.len(), "{prefix_bytes} bytes scanned");
    }

    #[test]
    fn layout_matches_original_offsets_including_virtual_tokens() {
        for src in [
            "  fn main() =\r\n\t\tlet x = 1 in x\r\n",
            "class Show(a)\n  fn show(x : a) : String\nfn f(x) = x",
            "fn f(x) =\n  if x then\n    \"λ {x}\"\n  else\n    \"ok\"",
            "fn f(\n  x : Int,\n  y : Int\n) =\n  x + y",
            "fn g() =\n  let s = \"\"\"\n    text\n    \"\"\"\n  s",
        ] {
            let (raw, _) = lex_raw(src).unwrap();
            let original = inject_decl_openers(raw, src)
                .into_iter()
                .map(|(lo, token, hi)| {
                    (
                        lo,
                        LayoutToken {
                            start: Some(lo),
                            token,
                        },
                        hi,
                    )
                });
            let expected = layout(src, original);
            assert_eq!(lex(src).unwrap().0, expected, "{src}");
        }
    }
}
