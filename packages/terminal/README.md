# Terminal

Render styled fragments or plain text from the same Prism values.

```prism
import Terminal (..)

fn main() =
  let tty = getenv("STDOUT_TTY") == "1"
  let mode = color_mode(Auto, tty, getenv("TERM"), getenv("NO_COLOR"))
  println(render_spans(mode, [([Bold, Foreground(Red)], "error"), ([], ": missing file")]))
```

The renderer is pure. Supply the terminal status of the destination separately for stdout and stderr. Pass `false` when unknown. For the example above a POSIX shell can supply the stdout status at launch.

```sh
if [ -t 1 ]; then export STDOUT_TTY=1; else export STDOUT_TTY=0; fi
exec ./example
```

Run the check inside the launcher, after any redirection. `Auto` uses plain text for a redirected stream, a nonempty `NO_COLOR` or `TERM=dumb`. `Always` and `Never` override that choice. For JSON or log files choose `Plain`. Plain rendering preserves input bytes including any existing escape sequences. Pass unstyled text and combine attributes in one list.

[API reference](docs/index.md)
