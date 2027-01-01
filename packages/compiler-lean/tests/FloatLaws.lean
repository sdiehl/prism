import Floats

open PrismExtract

-- These reductions hold for arbitrary inputs, including infinities and NaNs.
example (x y : Float) : (arithmetic x y).1.toModel = Float.Model.add x.toModel y.toModel := rfl

example (x y : Float) : (arithmetic x y).2.1.toModel = Float.Model.sub x.toModel y.toModel := rfl
example (x y : Float) : (arithmetic x y).2.2.1.toModel = Float.Model.mul x.toModel y.toModel := rfl
example (x y : Float) : (arithmetic x y).2.2.2.1.toModel = Float.Model.div x.toModel y.toModel := rfl
example (x y : Float) : (arithmetic x y).2.2.2.2.2.toModel = Float.Model.neg x.toModel := rfl
example (x y : Float) : (relations x y).1 = Float.Model.beq x.toModel y.toModel := rfl

-- Primitive comparison is unordered on NaN. The Eq and Ord instances
-- put NaNs in one equivalence class after all other values.
example : relations Float.nan Float.nan ==
    (false, true, false, false, false, false, true, 0) := by decide +kernel
example : relations Float.nan Float.inf ==
    (false, true, false, false, false, false, false, 1) := by decide +kernel
example : relations Float.inf Float.nan ==
    (false, true, false, false, false, false, false, -1) := by decide +kernel
example : relations 0 (-0) ==
    (true, false, false, true, false, true, true, 0) := by decide +kernel

private def remBits (x y : Float) := (arithmetic x y).2.2.2.2.1.toBits

example : remBits 3 2 = (1 : Float).toBits := by decide +kernel
example : remBits (-4) 2 = 0x8000000000000000 := by decide +kernel
example : remBits (Float.ofBits 5) (Float.ofBits 3) = 2 := by decide +kernel
example : remBits (Float.ofBits 0x7fefffffffffffff) (Float.ofBits 1) = 0 := by decide +kernel
example : (samples.map Float.toBits).take 4 = [0, 0x8000000000000000, 0x3ff0000000000000,
    0xbff0000000000000] := by decide +kernel

-- Complete input is required. Invalid negatives return positive zero.
example : (dynamic "-.5e+2").toBits = (-50 : Float).toBits := by decide +kernel
example : (dynamic "-0e800").toBits = 0x8000000000000000 := by decide +kernel
example : (dynamic "-1e-900").toBits = 0x8000000000000000 := by decide +kernel
example : (dynamic "5e-324").toBits = 1 := by decide +kernel
example : (dynamic "9007199254740993").toBits = 0x4340000000000000 := by decide +kernel
example : (dynamic "9007199254740995").toBits = 0x4340000000000002 := by decide +kernel
example : (dynamic "1.7976931348623157e308").toBits = 0x7fefffffffffffff := by decide +kernel
example : (dynamic "1e99999").toBits = Float.inf.toBits := by decide +kernel
example : (dynamic " -InFiNiTy ").toBits = (-Float.inf).toBits := by decide +kernel
example : (dynamic "-NaN").isNaN = true := by decide +kernel
example : (dynamic "-1e+").toBits = 0 := by decide +kernel
example : (dynamic "2\x00x").toBits = 0 := by decide +kernel

example : decimal Float.nan = "nan" := by decide +kernel
example : decimal (-Float.inf) = "-inf" := by decide +kernel
example : decimal (-0) = "-0" := by decide +kernel
-- At 2^-1017 the lower neighbor is closer. A shorter decimal can round
-- back, but the nearest 16-digit candidate cannot.
example : decimal (Float.ofBits 0x60000000000000) = "7.1202363472230444e-307" := by decide +kernel
example : decimal (Float.ofBits 1) = "5e-324" := by decide +kernel
example : decimal (Float.ofBits 0x7fefffffffffffff) = "1.7976931348623157e+308" := by decide +kernel
example : decimal (dynamic "0.0001") = "0.0001" := by decide +kernel
example : decimal (dynamic "0.00001") = "1e-05" := by decide +kernel
example : decimal (dynamic "1e15") = "1000000000000000" := by decide +kernel
example : decimal (dynamic "1e16") = "1e+16" := by decide +kernel

private def bits (x : Float) := if x.isNaN then "nan" else toString x.toBits

private def emit (xs : List Float) : IO Unit := do
  IO.println (String.intercalate " " (xs.map decimal))
  IO.println (String.intercalate " " (xs.map bits))

def main (inputs : List String) : IO Unit := do
  for x in samples do
    for y in samples do
      let (a, b, c, d, r, n) := arithmetic x y
      emit [a, b, c, d, r, n]
      IO.println (repr (relations x y))
  for text in inputs do
    emit [dynamic text]
