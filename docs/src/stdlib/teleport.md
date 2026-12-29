# Teleport

<!-- Generated from lib/std/Teleport.pr by the self-hosted compiler. -->

Send a checked closure to a host running the same compiled program.

`seal` encodes the closure's code reference and portable captures.
The receiver already has the code. It calls `land` to run the closure
with those captures. The sender's stack and handlers stay on the sender.

`teleport` hands the envelope to the installed `Placement` handler.
`run_here` lands it locally. A TCP handler can write a frame and return
before the receiver has even checked it.

## Types

### `MoveError`

```prism,def,h-1b1d17f34b553701eeae6de21989e1a37a506ee1f869467ccdc0dfa43596769a
type MoveError
  = Unportable
  | Malformed
  | Foreign
  | Unsupported
  | Uncertified
  | Bracketed
  | Undelivered
  deriving (Eq, Show)
```

Why a computation could not be placed.

`Malformed` indicates a damaged or invalid envelope. `Foreign` means
the target or program differs. `Uncertified` covers a missing portability
marker, an unknown closure layout or a duplicate landing in this process.
`Unsupported` covers a runtime or capture layout that cannot be encoded.

`Unportable` and `Bracketed` name portability and pending cleanup
refusals. A transport can return `Undelivered` if placement fails.

## Effects

### `Placement`

```prism,def,h-43e245a32d3e7e75a755627dd9857953402bf01d33449d47ee1431cfad252e72
effect Placement
  place(Bytes) : Result(Unit, MoveError)
```

Where a sealed computation goes.

The handler decides what delivery means. For a socket write, `Ok(())`
means the frame was written. To confirm acceptance, the transport needs
an acknowledgement from the receiver.

## Functions and Values

### `seal`

```prism,sig,h-86728fdb54dfee1820e2a5469fd5a71daf1abfe1e942034c4900c0ce0fd49667
seal : forall a. ((() -> a ! {IO}) @ {once, portable}) -> Result(Wire.Bytes, Teleport.MoveError) ! {IO}
```

Freeze a portable, single-use closure into an envelope.

The compiler checks `@ once` and `@ portable`. The native runtime needs
an encoding for every capture in the closure.

```prism,no_run,mod=Teleport
fn elsewhere() : Unit ! {IO} = println("elsewhere")

fn main() : Unit ! {IO} =
  match seal(elsewhere) of
    Err(x) => println(show(x))
    Ok(_envelope) => println("sealed")
```

### `land`

```prism,sig,h-1b8752323e357e1af319c64677338d1a60e53191772de1e8f4bda341ab9d62ee
land : (Wire.Bytes) -> Result(Unit, Teleport.MoveError) ! {IO}
```

Decode an envelope and run it to completion here.

The native runtime checks the checksum, target, program identity and
capture layout before calling the closure. Output goes to this host.
The checksum cannot authenticate the sender. Only accept work from
trusted peers. The receiver runs it with this program's capabilities.

```prism,no_run,mod=Teleport
fn elsewhere() : Unit ! {IO} = println("elsewhere")

fn main() : Unit ! {IO} =
  match seal(elsewhere) of
    Err(x) => println(show(x))
    Ok(envelope) =>
      match land(envelope) of
        Err(x) => println(show(x))
        Ok(_done) => ()
```

### `teleport`

```prism,sig,h-c5dcf01ce1f75ab6f8f60d5a657a8d72b3da63943838aead617595cea347e042
teleport : forall a. ((() -> a ! {IO}) @ {once, portable}) -> Result(Unit, Teleport.MoveError) ! {IO, Teleport.Placement}
```

Seal a portable, single-use closure and place it.

The result is the handler's delivery status. The closure's result stays
at the destination.

Capturing a local closure is refused at compile time: it is bound to the
runtime that built it, so the closure could not move to a fresh one (a local
whose value has a portable type, such as an `Int` read at runtime, may be
captured):

```prism,compile_fail,mod=Teleport
let n = read_int()
let scale = \(x) -> x * n
teleport(\() -> scale(7))
```

### `run_here`

```prism,sig,h-31c0fe9422f98d0bb3d0f730f2e25c076981693f54d6cfd6d7642abb924bc7da
run_here : forall e0 a. (() -> a ! {Teleport.Placement, IO | e0}) -> a ! {IO | e0}
```

Run `action` with placement landing in this process.

The handler calls `land` on the sealed bytes before answering `place`.
This exercises encoding and decoding without a second process.

```prism,no_run,mod=Teleport
fn suffix() : Unit ! {IO} = println("landed")

fn main() : Unit ! {IO} =
  let _before = println("sealed")
  println(show(run_here(\() -> teleport(suffix))))
```

This prints `sealed`, then `landed`, then `Ok(())`.
