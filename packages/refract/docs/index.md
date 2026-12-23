# refract

An LR(1) parser generator whose grammar format is parsed by its own output.

## Modules

- [Main](./main.md)
- [Refract.Automaton](./refract-automaton.md) - From lexer rules to one minimal automaton. Every mode is a start state of it. The construction goes straight from positions in the patterns to a deterministic automaton, so there are no empty transitions to follow.
- [Refract.Emit](./refract-emit.md) - The printer for generated parsers. The module it writes needs only `Refract.Runtime` and whatever the grammar's own `use` lines name.
- [Refract.Example.Calc](./refract-example-calc.md)
- [Refract.Example.Piece](./refract-example-piece.md) - Tokens for the template grammar, whose strings hold expressions.
- [Refract.Example.Template](./refract-example-template.md)
- [Refract.Example.Token](./refract-example-token.md) - Tokens and arithmetic for the calculator grammar.
- [Refract.Expand](./refract-expand.md) - Expansion of a grammar into plain productions. Macros, repetition, groups, options, precedence tiers and inline rules all disappear here, and each production keeps a small recipe for its value.
- [Refract.Layout](./refract-layout.md) - The offside rule. Indentation becomes open, separator and close tokens, so a grammar for an indented language is an ordinary bracketed grammar.
- [Refract.Lex](./refract-lex.md) - The grammar lexer. Embedded Prism (actions, types, token patterns, imports) is one `Raw` token, found by balancing brackets, so the grammar never needs to understand it.
- [Refract.Parser](./refract-parser.md)
- [Refract.Prism.Lexer](./refract-prism-lexer.md)
- [Refract.Prism.Literal](./refract-prism-literal.md) - The values of Prism's literals. An offset in an error counts from the start of the literal.
- [Refract.Prism.Parser](./refract-prism-parser.md)
- [Refract.Prism.Sugar](./refract-prism-sugar.md) - What the actions of the Prism grammar build. Everything here is a pure function of trees and spans, so the grammar stays a page of productions.
- [Refract.Regex](./refract-regex.md) - Regular expressions over bytes. A pattern is written over codepoints, and each class becomes the byte sequences of its UTF-8 encoding.
- [Refract.Runtime](./refract-runtime.md) - The driver every generated parser runs on. The parse stack is an ordinary heap list, so nesting depth in the input costs memory, never machine stack.
- [Refract.Scanner](./refract-scanner.md) - The driver every generated lexer runs on: longest match over a packed automaton, with a stack of modes.
- [Refract.Syntax](./refract-syntax.md) - The grammar tree a `.lr` file parses to.
- [Refract.Table](./refract-table.md) - LR(1) tables. States whose lookaheads cannot introduce a new conflict are merged as they are found, so a grammar keeps full LR(1) power at close to LALR size.
- [Refract.Trivia](./refract-trivia.md) - Comments and blank lines. They leave the token stream before parsing and come back attached to source ranges, so a formatter loses nothing.
- [Refract](./refract.md) - An LR(1) parser generator. A `.lr` grammar compiles to a Prism module of typed reductions and packed tables, with a lexer if the grammar has one.
