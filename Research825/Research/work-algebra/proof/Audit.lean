import Witness

-- Audit interface written directly in the quantifier order of the source.
example :
    ∃ diamond : Fin 377 → Fin 377 → Fin 377,
      (∀ x y, x = diamond y (diamond x (diamond (diamond y x) y))) ∧
      ¬ (∀ x, x = diamond (diamond (diamond x x) x) x) :=
  E677.counterexample

example (h :
    ∀ (T : Type) (diamond : T → T → T),
      (∃ n : Nat, ∃ f : Fin n → T, ∀ t, ∃ i, f i = t) →
      (∀ x y, x = diamond y (diamond x (diamond (diamond y x) y))) →
      ∀ x, x = diamond (diamond (diamond x x) x) x) : False :=
  E677.not255 (h (Fin 377) E677.op ⟨377, id, fun t => ⟨t, rfl⟩⟩ E677.eq677)
