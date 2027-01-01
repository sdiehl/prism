import Handlers

open PrismExtract

def main (args : List String) : IO Unit := do
  let numbers := args.map String.toInt!
  for a in numbers do
    for b in numbers do
      let (x, y) := exchange a b
      let (s, t) := write_read a b
      let (u, v) := adjusted a b
      let next := update a b
      let result := recover a b
      let (seen, restored) := scoped_write a b
      let (atRead, events) := resume_trace a b
      IO.println s!"{x} {y} {s} {t} {u} {v} {next} {result} {seen} {restored} {atRead} {events} {matched a b} {forwarded a}"
