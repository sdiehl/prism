import Subject

namespace PrismExtract

-- Build the same tree from the input on each side. The functions under
-- test come from the freshly extracted module.
def observe (row : String) : Option String := do
  let n :: xs ← (row.splitOn " ").mapM String.toInt? | none
  let tree := xs.foldl (fun t x => Structures.Tree.Fork (Structures.singleton x) t)
                (Structures.Tree.Leaf n)
  let first ← Structures.first_leaf tree
  let .Wrap (.Leaf boxed) := Structures.box_leaf n | none
  let (a, b) := Structures.swap_pair (n, first)
  return String.intercalate
           "|" [
           toString (Data.List.append xs xs.reverse),
           toString (Data.List.take n xs),
           toString (Data.List.drop n xs),
           toString (Lists.recombine n xs),
           toString (Structures.size tree),
           toString first,
           toString (Structures.classify n),
           toString a,
           toString b,
           toString (Structures.keep_left n first),
           toString (Structures.increment n),
           toString boxed
         ]

end PrismExtract

def main (rows : List String) : IO Unit := do
  for row in rows do
    let some result := PrismExtract.observe row | throw (IO.userError "invalid observation")
    IO.println result
