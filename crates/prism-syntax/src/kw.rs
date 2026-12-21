//! Canonical source spellings for every fixed token.

pub const FN: &str = "fn";
pub const FIP: &str = "fip";
pub const FBIP: &str = "fbip";
pub const REPLAYABLE: &str = "replayable";
pub const LOGIC: &str = "logic";
pub const REQUIRES: &str = "requires";
pub const ENSURES: &str = "ensures";
pub const TEST: &str = "test";
pub const TOTAL: &str = "total";
pub const ASSUME: &str = "assume";
pub const DECREASES: &str = "decreases";
// The optic literal head, `#path a.b.c`. The `#` sigil is what makes the form
// recognizable: an expression may not otherwise begin with `#` followed by a
// name, so one token past the sigil decides the literal. The word itself stays an
// ordinary identifier everywhere, and needs no reservation.
pub const PATH: &str = "path";
pub const DEPRECATED: &str = "deprecated";
pub const PUB: &str = "pub";
pub const IMPORT: &str = "import";
pub const AS: &str = "as";
pub const TYPE: &str = "type";
pub const NEWTYPE: &str = "newtype";
pub const STABLE: &str = "stable";
pub const UPGRADE: &str = "upgrade";
pub const DOWNGRADE: &str = "downgrade";
pub const DROP_LOSS: &str = "drop_loss";
pub const FROZEN: &str = "frozen";
// The migration-table block and its route words. All three are contextual
// idents (recognized only in a `stable` block body), never reserved words, so a
// program may still use `migrations`, `version`, or `auto` as ordinary names
// elsewhere.
pub const MIGRATIONS: &str = "migrations";
pub const VERSION: &str = "version";
pub const AUTO: &str = "auto";
// The three ground kinds as they are spelled in a `: Kind` parameter
// annotation. `Type` is the default and so is never printed by the formatter,
// but the parser still accepts it, so all three live together here.
pub const KIND_TYPE: &str = "Type";
pub const KIND_SHAPE: &str = "Shape";
pub const KIND_ROW: &str = "Row";
pub const KIND_NAT: &str = "Nat";
pub const OPAQUE: &str = "opaque";
pub const EFFECT: &str = "effect";
pub const ERROR: &str = "error";
pub const THROW: &str = "throw";
pub const TRY: &str = "try";
pub const CATCH: &str = "catch";
pub const TRANSACT: &str = "transact";
pub const PROBE: &str = "probe";
// `reflect fn f` / `reflect type T`: a contextual ident, never a reserved word,
// so a program may still use `reflect` as an ordinary name. Only the `fn` or
// `type` that must follow makes the form recognizable.
pub const REFLECT: &str = "reflect";
pub const ALIAS: &str = "alias";
pub const CLASS: &str = "class";
pub const INSTANCE: &str = "instance";
pub const CANONICAL: &str = "canonical";
pub const PATTERN: &str = "pattern";
pub const VIEW: &str = "view";
pub const MAKE: &str = "make";
pub const DERIVING: &str = "deriving";
pub const WHERE: &str = "where";
pub const GIVEN: &str = "given";
pub const HANDLE: &str = "handle";
pub const WITH: &str = "with";
pub const HANDLER: &str = "handler";
pub const PARTIAL: &str = "partial";
pub const MASK: &str = "mask";
pub const VAL: &str = "val";
pub const RETURN: &str = "return";
pub const RESUME: &str = "resume";
pub const FINALLY: &str = "finally";
pub const LET: &str = "let";
pub const VAR: &str = "var";
pub const BORROW: &str = "borrow";
pub const IN: &str = "in";
pub const FOR: &str = "for";
pub const WHILE: &str = "while";
pub const LOOP: &str = "loop";
pub const BREAK: &str = "break";
pub const CONTINUE: &str = "continue";
pub const DO: &str = "do";
pub const IF: &str = "if";
pub const THEN: &str = "then";
pub const ELSE: &str = "else";
pub const ELIF: &str = "elif";
pub const MATCH: &str = "match";
pub const OF: &str = "of";
pub const EACH: &str = "each";
pub const FORALL: &str = "forall";
pub const TRUE: &str = "true";
pub const FALSE: &str = "false";
pub const USING: &str = "using";

pub const TY_INT: &str = "Int";
pub const TY_BOOL: &str = "Bool";
pub const TY_UNIT: &str = "Unit";
pub const TY_FLOAT: &str = "Float";
pub const TY_CHAR: &str = "Char";
pub const TY_STRING: &str = "String";
pub const TY_I64: &str = "I64";
pub const TY_U64: &str = "U64";
pub const TY_OR_NULL: &str = "OrNull";
pub const CTOR_NULL: &str = "Null";
pub const CTOR_THIS: &str = "This";
pub const OR_NULL_TAG: usize = 0;
pub const OR_THIS_TAG: usize = 1;

/// Whether `name` is one of the wired nullable's constructors.
///
/// Every consumer (codegen layout, reuse pairing) treats the pair as a unit:
/// the one datatype whose native form carries no cell, so the two names share
/// one predicate instead of being re-tested at each site.
#[must_use]
pub fn is_or_null_ctor(name: &str) -> bool {
    name == CTOR_NULL || name == CTOR_THIS
}

pub const ARROW: &str = "->";
pub const LARROW: &str = "<-";
pub const FAT_ARROW: &str = "=>";
pub const EQ_DOT: &str = "==.";
pub const NE_DOT: &str = "/=.";
pub const LE_DOT: &str = "<=.";
pub const GE_DOT: &str = ">=.";
pub const LT_DOT: &str = "<.";
pub const GT_DOT: &str = ">.";
pub const EQ_EQ: &str = "==";
pub const NE: &str = "/=";
pub const LE: &str = "<=";
pub const GE: &str = ">=";
pub const LT: &str = "<";
pub const GT: &str = ">";
pub const EQ: &str = "=";
pub const AMP_AMP: &str = "&&";
pub const PIPE_PIPE: &str = "||";
pub const PIPE_RIGHT: &str = "|>";
pub const COMP_RIGHT: &str = ">>";
pub const COMP_LEFT: &str = "<<";
pub const BAR: &str = "|";
pub const LAMBDA: &str = "\\";
pub const PLUS_DOT: &str = "+.";
pub const MINUS_DOT: &str = "-.";
pub const PLUS_EQ: &str = "+=";
pub const MINUS_EQ: &str = "-=";
pub const STAR_EQ: &str = "*=";
pub const PERCENT_EQ: &str = "%=";
pub const PLUS: &str = "+";
pub const MINUS: &str = "-";
pub const STAR_DOT: &str = "*.";
pub const STAR: &str = "*";
pub const SLASH_DOT: &str = "/.";
pub const SLASH: &str = "/";
pub const PERCENT: &str = "%";
pub const CARET: &str = "^";
pub const COLON_EQ: &str = ":=";
pub const COLON_COLON: &str = "::";
pub const PATH_JOIN: &str = "</>";
pub const COLON: &str = ":";
pub const BANG: &str = "!";
pub const AT: &str = "@";
pub const HASH: &str = "#";
pub const DOT_DOT: &str = "..";
pub const DOT: &str = ".";
pub const QUESTION_QUESTION: &str = "??";
pub const QUESTION_DOT: &str = "?.";
pub const QUESTION: &str = "?";
pub const TILDE: &str = "~";

pub const LPAREN: &str = "(";
pub const RPAREN: &str = ")";
pub const LBRACE: &str = "{";
pub const RBRACE: &str = "}";
pub const LBRACKET: &str = "[";
pub const RBRACKET: &str = "]";
pub const COMMA: &str = ",";

pub const LINE_COMMENT: &str = "--";
