import Codecs

open PrismExtract

theorem decode_preserves_result {α : Type}
    (r : PrismExtract.Result α PrismExtract.Syntax.Codec.Error.CodecError) :
    PrismExtract.Syntax.Codec.run_decode 1 (fun _ =>
      PrismExtract.Syntax.Codec.Read.ok_or_bail 1 r) = .ok r := by
  cases r <;> rfl

def main (args : List String) : IO Unit := do
  for doc in args do
    match observe 1024 doc with
    | .ok text => IO.println text
    | _ => throw (IO.userError "decoder failed outside its handler")
