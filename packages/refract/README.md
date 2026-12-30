# Refract

An LR(1) parser and lexer generator for Prism. A `.lr` grammar compiles to a Prism module of typed reductions and packed tables. Refract's own parser is generated from [Grammar.lr](src/Refract/Grammar.lr).

## Install

Run from this directory to build the `refract` command.

```sh
prism src/Main.pr -o refract
refract Calc.lr Calc.pr
```

The generated module imports `Refract.Runtime`, so the project that uses it needs this package.

## Usage

A grammar names the token type, then defines rules. Actions are Prism expressions.

```text
use Token (..);

grammar;

extern {
    type Error = String;

    enum Token {
        "num" => Number(<Int>),
        "+" => Plus,
        "*" => Times,
        "/" => Divide,
    }
}

pub Expr: Int = {
    #[precedence(level="0")]
    <"num">,

    #[precedence(level="1")] #[assoc(side="left")]
    <a:Expr> "*" <b:Expr> => a * b,
    <a:Expr> "/" <b:Expr> =>?
        if b == 0 then Err("division by zero") else Ok(a / b),

    #[precedence(level="2")] #[assoc(side="left")]
    <a:Expr> "+" <b:Expr> => a + b,
};
```

Each `pub` rule becomes a function. `Expr` gives `parse_expr`, which takes a list of `(start, token, end)` and returns `Result(Int, ParseError(String))`. [Calc.lr](src/Refract/Example/Calc.lr) and [Token.pr](src/Refract/Example/Token.pr) are a complete example.

| Syntax                     | Meaning                                                     |
| -------------------------- | ----------------------------------------------------------- |
| `use M (..);`              | import a module into the generated one                      |
| `"x" => Pattern(<T>)`      | a terminal, the tokens it matches and the values it carries |
| `Name: T = { ... };`       | a rule of type `T`                                          |
| `<x:S>`, `<S>`             | bind a symbol by name, or select it                         |
| `<>`                       | the selected values, inside an action                       |
| `S?`, `S*`, `S+`, `(...)`  | option, list, nonempty list, group                          |
| `Comma<T>`                 | a rule with parameters                                      |
| `@L`, `@R`                 | the source position before or after                         |
| `=> e`, `=>? e`            | an action, or one that returns `Result` and can refuse      |
| `#[precedence(level="n")]` | lower levels bind tighter                                   |
| `#[assoc(side="left")]`    | `left`, `right`, `none` or `all`                            |
| `#[inline]`                | expand the rule where it is used                            |

Without an action, a rule returns its selected symbols, or all of them, as a tuple when there are several. Every constructor of the token type must have a terminal. A rule without braces must end with `;`.

Conflicts are errors. Each names the symbols read so far, the next terminal and the two choices. Precedence levels rewrite the grammar and never silence a conflict.

### Lexers

A `lexer` block adds `tokenize`, which turns text into the tokens the parsers take. A grammar without rules gives a module that is only a lexer.

```text
lexer code {
    skip r"\s+",
    skip r"--.*",
    "+",
    "{" push code,
    "}" pop,
    r"[a-z_]\w*" => Name(<>),
    r"\"[^\"{]*\{" push hole => Opened(<>),
    r"\"[^\"{]*" =>? Err("unterminated string"),
}

lexer hole extends code {
    r"\}[^\"{]*\"" pop => Closed(<>),
}
```

| Syntax              | Meaning                                                      |
| ------------------- | ------------------------------------------------------------ |
| `"+"`               | match this text and give the terminal of that name           |
| `r"[a-z]+" => e`    | match a regex, `<>` is the matched text                      |
| `=>? e`             | an action that returns `Result` and can refuse               |
| `skip r"\s+"`       | match and give no token                                      |
| `push m`, `pop`     | enter mode `m` after the match, or return to the mode before |
| `lexer m extends n` | a mode with the rules of `n`, which lose ties to its own     |

The first block is the mode a text starts in. The longest match wins. On a tie a quoted literal beats a regex, and then the first rule wins. A rule that can never win is an error.

Regexes have classes, groups, `|`, `*`, `+`, `?`, `{n,m}`, `.`, `\d`, `\w`, `\s` and `\u{2192}`. Classes range over codepoints. `\w` and `\d` are ASCII.

[Template.lr](src/Refract/Example/Template.lr) reads strings with nested holes, and [Lexer.lr](src/Refract/Prism/Lexer.lr) is the lexer of Prism.

### Comments and layout

| Syntax in `extern`            | Meaning                                                             |
| ----------------------------- | ------------------------------------------------------------------- |
| `comment "doc" "line";`       | terminals the parser skips, which `trivia` returns with blank lines |
| `layout { open = "v{"; ... }` | insert block tokens by indentation before parsing                   |

[Outline.lr](src/Refract/Example/Outline.lr) puts both rules to work. It reads names and nested groups, one item per line at the top level. Keep the raw tokens for `trivia` before parsing. The parser skips comments before it inserts layout tokens.

The [outline formatter](tests/Outline.pr) passes each item's byte range to `Syntax.Trivia.Attach`. Inline comments stay with the item on their left. A comment inside an empty pair of parentheses belongs to the pair. `Syntax.Trivia.Render` turns these slots into `Syntax.Pretty` documents.

## Check

```sh
prism test . --fail-if-no-tests
tests/verify.sh
```

The script regenerates the committed parsers and compares them byte for byte.
