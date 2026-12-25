pub(crate) use token::integer_base;
mod token;

pub mod highlight;

use token::LexFail;
pub use token::Token;
pub(crate) use token::{starts_raw, RAW_CLOSE};

use std::convert::Infallible;

use logos::{Logos, SpannedIter};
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

// Whether a token is an interpolated literal. A raw literal has no holes to
// split: a brace in its body is a brace.
fn interpolates(start: usize, end: usize, tok: &Token, src: &str) -> bool {
    matches!(tok, Token::StringLit(_))
        && !token::starts_raw(src, start)
        && token::has_hole(&src[start + 1..end - 1])
}

// A hole may itself contain an interpolated literal, so the literals being
// split are kept on a stack, innermost last.
fn emit(
    start: usize,
    end: usize,
    tok: Token,
    src: &str,
    out: &mut Vec<LexSpanned>,
) -> Result<(), LexError> {
    if !interpolates(start, end, &tok, src) {
        out.push((start, tok, end));
        return Ok(());
    }
    let mut open = vec![Interp::new(start, end, src)];
    while let Some(lit) = open.last_mut() {
        let Some((hole, base)) = &mut lit.hole else {
            if lit.scan(src, out)? {
                open.pop();
            }
            continue;
        };
        match hole.next() {
            Some((Ok(t), sp)) => {
                let (lo, hi) = (*base + sp.start, *base + sp.end);
                if interpolates(lo, hi, &t, src) {
                    open.push(Interp::new(lo, hi, src));
                } else {
                    out.push((lo, t, hi));
                }
            }
            Some((Err(e), sp)) => return Err(lift(e, *base, sp.start)),
            None => lit.hole = None,
        }
    }
    Ok(())
}

// `"a {x} b"` splits into InterpStart("a ") / hole tokens / InterpEnd(" b").
// Segments are recooked here and hole text is re-lexed at its absolute offset,
// so spans inside holes point at the real source and the layout pass never
// sees a string-internal `{`.
struct Interp<'s> {
    inner: Vec<(usize, char)>,
    end: usize,
    i: usize,
    seg: String,
    seg_from: usize,
    first: bool,
    // The hole being lexed and its offset in the source.
    hole: Option<(SpannedIter<'s, Token>, usize)>,
}

impl<'s> Interp<'s> {
    fn new(start: usize, end: usize, src: &str) -> Self {
        let inner = src[start + 1..end - 1]
            .char_indices()
            .map(|(i, c)| (start + 1 + i, c))
            .collect();
        Self {
            inner,
            end,
            i: 0,
            seg: String::new(),
            seg_from: start,
            first: true,
            hole: None,
        }
    }

    // Cook literal text up to the next hole, which is left open for the caller
    // to lex. True once the closing segment is out.
    fn scan(&mut self, src: &'s str, out: &mut Vec<LexSpanned>) -> Result<bool, LexError> {
        while self.i < self.inner.len() {
            let (p, c) = self.inner[self.i];
            match c {
                '\\' => {
                    let &(ep, ec) = self
                        .inner
                        .get(self.i + 1)
                        .ok_or(LexError::Invalid { offset: p })?;
                    self.seg
                        .push(token::unescape(ec).ok_or(LexError::Invalid { offset: ep })?);
                    self.i += 2;
                }
                '{' => {
                    // The hole runs to its matching `}`, found by the shared automaton
                    // so a nested string literal's quotes and braces are not miscounted.
                    let Some((close, next)) = token::Scanner::scan_hole(&self.inner, self.i + 1)
                    else {
                        return Err(LexError::UnterminatedHole { offset: p });
                    };
                    if src[p + 1..close].trim().is_empty() {
                        return Err(LexError::EmptyHole { offset: p });
                    }
                    let text = std::mem::take(&mut self.seg);
                    let tok = if self.first {
                        Token::InterpStart(text)
                    } else {
                        Token::InterpMid(text)
                    };
                    out.push((self.seg_from, tok, p + 1));
                    self.first = false;
                    self.hole = Some((Token::lexer(&src[p + 1..close]).spanned(), p + 1));
                    self.seg_from = close;
                    self.i = next;
                    return Ok(false);
                }
                c => {
                    self.seg.push(c);
                    self.i += 1;
                }
            }
        }
        out.push((
            self.seg_from,
            Token::InterpEnd(std::mem::take(&mut self.seg)),
            self.end,
        ));
        Ok(true)
    }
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
            r"class Show(a)
  fn show(x : a) : String
fn f(x) = x",
            r#"fn f(x) =
  if x then
    "λ {x}"
  else
    "ok""#,
            r"fn f(
  x : Int,
  y : Int
) =
  x + y",
            r#"fn g() =
  let s = """
    text
    """
  s"#,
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
