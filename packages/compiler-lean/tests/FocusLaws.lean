import Lens

open PrismExtract

theorem update_preserves_second (n : Int) :
    focus 16 n = .ok (n + 1, (n + 1, -n)) := rfl

#print axioms update_preserves_second
