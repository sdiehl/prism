# Book example checks

Run `docs/scripts/build-book.sh check` with a standalone documentation compiler. Set `PRISM_DOC_IMAGE` to its directory. The preprocessor uses four workers and a 30-second limit per example by default. Override these with `PRISM_DOC_JOBS` and `PRISM_DOC_TIMEOUT`. Set `PRISM_DOC_CACHE` to a directory or `off` to recheck without reading or writing reports. Use `prism,no_cache` on a runnable fence whose inputs are outside the evaluator's fixed trace. Changing an output fence always rechecks the expected text. Run `bash docs/scripts/test-book.sh` to exercise include expansion and strict failures.

The strict build also checks the compiler chapter's Core tabs against the frontend at `-O0`. After reviewing a printer or elaboration change, refresh the selected definitions with `python3 docs/scripts/core-examples.py "$PRISM_DOC_IMAGE/bin/frontend" --write`.

The book build tests the grammar anchors, keywords and operator grouping with the self-hosted parser. It runs the CLI tour in a temporary workspace with a fresh home. To run those checks separately, use `python3 compiler/tests/grammar.py "$PRISM_DOC_IMAGE/bin/frontend"` and `python3 compiler/tests/book_cli.py "$PRISM_DOC_IMAGE/bin/prism"`.
