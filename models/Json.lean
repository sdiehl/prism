import Prism
import Lean.Data.Json

/- Decode the self-hosted compiler's prism.typed-core prefix streams. The
compiler checks types before export. The CEK erases type and row annotations,
but we still consume their full grammar to keep term boundaries unambiguous.
This executable translation is outside the machine proofs. -/
namespace Prism.Json

open Lean (Json)

def jBinOp : String → Except String BinOp
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "div" => .ok .div
  | "rem" => .ok .rem
  | "eq" => .ok .eq
  | "ne" => .ok .ne
  | "lt" => .ok .lt
  | "le" => .ok .le
  | "gt" => .ok .gt
  | "ge" => .ok .ge
  | "and" => .ok .and
  | "or" => .ok .or
  | "addf" => .ok .addf
  | "subf" => .ok .subf
  | "mulf" => .ok .mulf
  | "divf" => .ok .divf
  | "eqf" => .ok .eqf
  | "nef" => .ok .nef
  | "ltf" => .ok .ltf
  | "lef" => .ok .lef
  | "gtf" => .ok .gtf
  | "gef" => .ok .gef
  | s => .error s!"unknown binop {s}"

def jNegLane : String → Except String NegLane
  | "Int" => .ok .int
  | "I64" => .ok .i64
  | "Float" => .ok .float
  | s => .error s!"unknown neg lane {s}"

private abbrev Read := StateT (List Json) (Except String)

private def token : Read Json := do
  let x :: xs ← get | throw "unexpected end of Core stream"
  set xs
  return x

private def word : Read String := do liftM (← token).getStr?
private def count : Read Nat := do liftM (← token).getNat?
private def flag : Read Bool := do liftM (← token).getBool?

private def expect (s : String) : Read Unit := do
  let t ← word
  unless s == t do throw s!"expected {s}, found {t}"

private def vector {α} (read : Read α) : Read (List α) := do
  let mut xs := []
  for _ in [:← count] do xs := (← read) :: xs
  return xs.reverse

private def many {α} (read : Read α) : Read Unit := do
  for _ in [:← count] do discard read

private def binder : Read Unit := do
  match ← word with
  | "Type" | "Row" => discard word
  | t => throw s!"unknown binder {t}"

mutual
private partial def sourceTy : Read Unit := do
  match ← word with
  | "Unit" | "Int" | "Str" | "Bool" | "Float" | "Char" | "I64" | "U64" => pure ()
  | "Nat" => discard count
  | "Var" => discard word
  | "Con" => discard word; many sourceTy
  | "Tuple" | "UnboxedTuple" => many sourceTy
  | "UnboxedRecord" => many (discard word *> sourceTy)
  | "OrNull" => sourceTy
  | "Fun" => many sourceTy; row; sourceTy
  | "Forall" | "RowForall" => discard word; sourceTy
  | "Row" => row
  | "App" => sourceTy; sourceTy
  | t => throw s!"unknown source type {t}"

private partial def row : Read Unit := do
  match ← word with
  | "Empty" => pure ()
  | "Var" => discard word
  | "Extend" => discard word; many sourceTy; row
  | t => throw s!"unknown row {t}"
end

private def typeArg : Read Unit := do
  match ← word with
  | "Type" => sourceTy
  | "Row" => row
  | t => throw s!"unknown type argument {t}"

mutual
private partial def ty : Read Unit := do
  match ← word with
  | "Source" => sourceTy
  | "Thunk" => ty; row
  | "Function" => signature
  | t => throw s!"unknown Core type {t}"

private partial def signature : Read Unit := do
  many binder
  many ty
  ty
  row
end

private def binding : Read String := do
  let x ← word
  ty
  expect "Identity"
  return x

private def fieldPat : Read Pat := do
  if ← flag then return .var (← binding) else return .wild

private def pattern : Read Pat := do
  match ← word with
  | "Wild" => return .wild
  | "Var" => return .var (← binding)
  | "Tuple" => return .tuple (← vector fieldPat)
  | "Ctor" =>
    let name ← word
    many typeArg
    return .ctor name (← vector fieldPat)
  | t => throw s!"unknown pattern {t}"

private def operation : Read String := do
  let name ← word
  many typeArg
  return name

mutual
private partial def value : Read Value := do
  ty
  match ← word with
  | "Unit" => return .unit
  | "Str" => return .str (← word)
  | "Tuple" => return .tuple (← vector value)
  -- Literal widths are erased. Fixed-width arithmetic is outside this model.
  | "Int" | "I64" | "U64" => return .int (← liftM (← token).getInt?)
  | "Bool" => return .bool (← flag)
  | "Var" => return .var (← operation)
  | "Ctor" =>
    let name ← word
    let tag ← count
    many typeArg
    return .ctor name tag (← vector value)
  | "Thunk" => return .thunk (← comp)
  | t => throw s!"unknown value {t}"

private partial def clause : Read HandleOp := do
  return .mk (← operation) (← vector binding) (← binding) (← comp)

private partial def comp : Read Comp := do
  ty
  row
  match ← word with
  | "Return" => return .ret (← value)
  | "Bind" => return .bind (← comp) (← binding) (← comp)
  | "Force" => return .force (← value)
  | "Lam" => return .lam (← vector binding) (← comp)
  | "App" =>
    let callee ← comp
    many typeArg
    return .app callee (← vector value)
  | "If" => return .ite (← value) (← comp) (← comp)
  | "Case" => return .case (← value) (← vector (do return (← pattern, ← comp)))
  | "Call" => return .call (← operation) (← vector value)
  | "Do" => return .doOp (← operation) (← vector value)
  | "Mask" => return .mask (← vector word) (← comp)
  | "Handle" =>
    let body ← comp
    let x ← if ← flag then some <$> binding else pure none
    let ret ← if ← flag then some <$> comp else pure none
    if ← flag then throw "finally is outside the CEK fragment"
    let ops ← vector clause
    -- Forwarded operations have no clause. CEK searches the outer handlers.
    many (discard word *> discard word *> many sourceTy)
    return .handle body x ret ops
  | "Prim" => return .prim (← liftM (jBinOp (← word).toLower)) (← value) (← value)
  | "Neg" => return .neg (← liftM (jNegLane (← word))) (← value)
  | "StrBuiltin" =>
    let name ← operation
    let args ← vector value
    match name, args with
    | "ParseFloat", [.str s] =>
      let n ← liftM (Lean.Json.parse s >>= (·.getNum?))
      return .ret (.float n.toFloat)
    | "ShowInt", _ | "ShowFloat", _ | "ShowU64", _ | "ShowI64", _ | "Concat", _ =>
      return .err (.str name)
    | _, _ => throw s!"unsupported builtin {name}"
  | "Io" =>
    -- The native wrapper prints the observed value. Reaching its display
    -- primitives from the computation under test must fail, never return Unit.
    let name ← word
    many value
    return .err (.str name)
  | t => throw s!"unsupported computation {t}"
end

private def definition : Read CoreFn := do
  let name ← word
  let params ← vector binding
  let body ← comp
  signature
  unless (← count) == 0 do throw "unexpected function metadata"
  return ⟨name, params, body⟩

private def declarations (version : Nat) : Read Unit := do
  let param := if version == 4 then binder else discard word
  many (discard word *> many param *> many (discard word *> many sourceTy))
  if version >= 3 then
    many (discard word *> discard word *> many word *> many param *> many sourceTy *> sourceTy)

private def decode {α} (read : Read α) (j : Json) : Except String α := do
  let (result, rest) ← read.run (← j.getArr?).toList
  unless rest.isEmpty do throw "trailing Core tokens"
  return result

def coreOfJson (src : String) : Except String Core := do
  let j ← Lean.Json.parse src
  let version ← match ← (← j.getObjVal? "schema").getStr? with
    | "prism.typed-core/1" => pure 1
    | "prism.typed-core/2" => pure 2
    | "prism.typed-core/3" => pure 3
    | "prism.typed-core/4" => pure 4
    | s => throw s!"unknown Core schema {s}"
  if version > 1 then decode (declarations version) (← j.getObjVal? "declarations")
  let fs ← (← (← j.getObjVal? "functions").getArr?).toList.mapM fun f => do
    decode definition (← f.getObjVal? "tokens")
  return ⟨fs⟩

end Prism.Json
