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
import FormalConjectures.Wikipedia.RudinsConjecture

/-! The N=6 counterexample of PR 5512, with a uniform mod-five bound. -/

namespace Batch105
open RudinsConjecture

def allowed (x : ℕ) : Prop := x = 0 ∨ x = 1 ∨ x = 4

instance (x : ℕ) : Decidable (allowed x) := by unfold allowed; infer_instance

theorem residue {x : ℕ} (hx : IsSquare x) : allowed (x % 5) := by
  obtain ⟨y, rfl⟩ := hx
  rw [Nat.mul_mod]
  have h : y % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize y % 5 = r at *
  interval_cases r <;> decide

def hits (q a : ℕ) := (Finset.range 6).filter fun n => IsSquare (q * n + a)

theorem count (q a : ℕ) : Q 6 q a = (hits q a).card := by
  have h : {n : ℕ | n < 6 ∧ IsSquare (q * n + a)} = (↑(hits q a) : Set ℕ) := by
    ext n
    simp [hits]
  rw [Q, h, Set.ncard_coe_finset]

def cover (q a : ℕ) :=
  (Finset.range 6).filter fun n => allowed ((q * (n % 5) % 5 + a) % 5)

theorem bound (q a : ℕ) (hq : q % 5 ≠ 0) : Q 6 q a ≤ 4 := by
  have h : ∀ i j : Fin 5, i.val ≠ 0 → (cover i.val j.val).card ≤ 4 := by decide +kernel
  rw [count]
  refine (Finset.card_le_card ?_).trans (h ⟨q % 5, Nat.mod_lt _ (by decide)⟩
    ⟨a % 5, Nat.mod_lt _ (by decide)⟩ hq)
  intro n hn
  obtain ⟨hn,hs⟩ := Finset.mem_filter.mp hn
  have hr := residue hs
  rw [Nat.add_mod, Nat.mul_mod] at hr
  exact Finset.mem_filter.mpr ⟨hn, hr⟩

theorem counterexample :
    ∃ q a : ℕ, IsNontrivial q a ∧ Q 6 q a = Qmax 6 ∧ q ≠ 24 := by
  let S := {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q 6 q a = m}
  have hw : IsNontrivial 120 49 := by unfold IsNontrivial; decide
  have hc : Q 6 120 49 = 4 := by rw [count]; decide +kernel
  have hm : 4 ∈ S := ⟨120, 49, hw, hc⟩
  have hb : BddAbove S := by
    refine ⟨6, ?_⟩
    rintro m ⟨q, a, _, rfl⟩
    rw [count]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range 6)
  have hl : 4 ≤ Qmax 6 := le_csSup hb hm
  by_cases he : Qmax 6 = 4
  · exact ⟨120, 49, hw, hc.trans he.symm, by decide⟩
  have hs : Qmax 6 ∈ S := Nat.sSup_mem (s := S) ⟨4, hm⟩ hb
  obtain ⟨q, a, ha, hq⟩ := hs
  refine ⟨q, a, ha, hq, ?_⟩
  rintro rfl
  have := bound 24 a (by decide)
  omega

#print axioms residue
#print axioms count
#print axioms bound
#print axioms counterexample
end Batch105
