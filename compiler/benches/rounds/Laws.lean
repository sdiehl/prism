-- The model starts after resolution. Initializers cannot use or rebind k.
-- A suspended computation exposes all its possible resumptions.
inductive Run (α : Type) where
  | done (a : α)
  | stop
  | ask (event : Nat) (resume : Nat → Run α)

def bind (t : Run α) (f : α → Run β) : Run β :=
  match t with
  | .done a => f a
  | .stop => .stop
  | .ask e r => .ask e fun n => bind (r n) f

theorem tailLet (init : Run α) (body : α → Run β) (k : β → Run γ) :
    bind init (fun a => bind (body a) k) = bind (bind init body) k := by
  induction init with
  | done => rfl
  | stop => rfl
  | ask e r ih => exact congrArg (Run.ask e) (funext ih)

-- Encode a forest by its first node and remaining siblings. The hit
-- records a matching variable's type. A matching node hides its children.
inductive Forest (α : Type) where
  | empty
  | node (hit : Option α) (children rest : Forest α)

def occurrences : Forest α → List α
  | .empty => []
  | .node (some t) _ rest => t :: occurrences rest
  | .node none children rest => occurrences children ++ occurrences rest

def firstUse : Forest α → Option α
  | .empty => none
  | .node (some t) _ _ => some t
  | .node none children rest =>
    match firstUse children with
    | none => firstUse rest
    | found => found

theorem firstWitness (f : Forest α) : firstUse f = (occurrences f).head? := by
  induction f with
  | empty => rfl
  | node hit children rest ih ir =>
    cases hit with
    | some => rfl
    | none =>
      simp only [firstUse, occurrences, ih, ir]
      cases occurrences children <;> rfl

#print axioms tailLet
#print axioms firstWitness
