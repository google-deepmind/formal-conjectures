/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.Wikipedia.PebblingNumberConjecture

/-! Local accounting for arbitrary vertex weights on the actual pebbling relation. -/
namespace Batch097
open PebblingNumberConjecture

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B : PebbleDistribution V}

def mass (f : V → ℕ) (D : PebbleDistribution V) := ∑ u, D u * f u

theorem account (f : V → ℕ) (h : IsPebblingMove G A B) :
    ∃ v w, G.Adj v w ∧ mass f B + 2 * f v = mass f A + f w := by
  obtain ⟨v, w, hv, adj, rfl⟩ := h
  refine ⟨v, w, adj, ?_⟩
  have point (u : V) :
      (if u = w then A u + 1 else if u = v then A u - 2 else A u) * f u +
        (if u = v then 2 * f v else 0) =
      A u * f u + (if u = w then f w else 0) := by
    by_cases hw : u = w
    · subst u
      simp [adj.ne.symm, add_mul]
    by_cases he : u = v
    · subst u
      simp only [hw, eq_self, ↓reduceIte, add_zero]
      rw [← add_mul, Nat.sub_add_cancel hv]
    simp [he, hw]
  have hs := congrArg (fun g : V → ℕ => ∑ u, g u) (funext point)
  simpa [mass, Finset.sum_add_distrib] using hs

theorem path_bound (f : V → ℕ) (hf : ∀ v w, G.Adj v w → f w ≤ 2 * f v)
    (h : IsReachable G A B) : mass f B ≤ mass f A := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => exact le_rfl
  | step p move ih =>
    obtain ⟨v, w, adj, e⟩ := account f move
    have := hf v w adj
    omega

#print axioms account
#print axioms path_bound
end Batch097
