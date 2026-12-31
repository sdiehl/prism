# compiler-clones

Find repeated function implementations and subexpressions in Prism source. From this package directory run

```sh
prism test .
prism src/Main.pr -o compiler-clones
./compiler-clones ../../lib/std 12 30
```

The scanner takes a file or directory, followed by an optional minimum node count and result limit (defaults 12 and 30). A fourth argument, `exact`, `alpha` or `near`, prints only that kind from the ranked results. Directories are recursive. Pass only source trees you want analyzed. Reports use one-based lines and byte columns. Parse or file errors exit 2.

- **exact** groups identical surface subtrees, retaining binder spellings.
- **alpha** also accepts changes to binder names. Lexical distance distinguishes a shadowed variable from its outer binding. Mixed groups appear once as alpha.
- **near** uses anti-unification. Each numbered parameter represents an operator or subtree that differs. A repeated pair shares a parameter. Substituting the left or right values reconstructs the corresponding normalized tree.

The score for a repeated group is its node count times the number of additional copies. Near pairs score one point per shared node minus the number of distinct parameters. Nested findings covered by a larger result are suppressed. Scores estimate repeated structure, not lines saved or speedup.

Near search tries up to 12 subsequent representatives in each matching skeleton and immediate-child bucket. It requires at least 75% shared nodes and at most three distinct parameters. It can miss matches. Keep these findings advisory.

This is surface analysis. It ignores comments, positions, declaration names, return signatures and contracts. It includes parameter annotations. Explicit imports use their written origins and wildcard imports retain a search context. Open subtrees are compared under the surrounding lexical distances. The scanner does not resolve the full module graph or prove type, effect or capture safety. Use the compiler's Core hashes for the exact behaviour gate.
