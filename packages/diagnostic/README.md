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

Use `render_report` with a Terminal mode for command-line tools. `json_report` preserves codes, paths, byte offsets and suggested replacements. Text reports group labels by file and show both ends of multiline ranges. Columns use four-cell tab stops and approximate terminal widths for common combining marks and wide characters. JSON locations remain byte offsets.

[API reference](docs/index.md)
