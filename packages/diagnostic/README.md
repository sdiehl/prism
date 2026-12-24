# Diagnostic

Build a report from validated byte ranges in one or more source files.

```prism
import Diagnostic (..)
import Data.SourceMap (source_file, span_of)

fn main() =
  let file = source_file("Main.pr", "let answer = true")
  match span_of(file, 13, 17) of
    None => ()
    Some(span) =>
      report_error("E001", "Expected Int")
        |> primary(span, "Found Bool")
        |> help("Use an integer literal")
        |> plain_report
        |> println
```

Use `render_report` with a Terminal mode for command-line tools. `json_report` preserves codes, paths, byte offsets and suggested replacements. Text reports mark the first line of each range and count four columns per tab and one per other Unicode scalar.

[API reference](docs/index.md)
