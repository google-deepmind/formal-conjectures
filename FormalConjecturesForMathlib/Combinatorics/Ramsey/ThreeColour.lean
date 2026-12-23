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
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Ineq

/-!
# A three-colour Ramsey bound

For a colouring `col : Sym2 V → Fin 3` of the pairs of a type `V` and sizes `f : Fin 3 → ℕ`,
every finite set `T` with `3 ^ (f 0 + f 1 + f 2) ≤ T.card` contains, for some colour `i`, a
subset of size `f i` all of whose pairs have colour `i`. This is the three-colour Ramsey bound
$R(a, b, c) \le 3^{a+b+c}$.

The proof is the usual induction. Pick `v ∈ T`. One of the three colour classes of
`T.erase v` (by the colour of the pair with `v`) has at least `3 ^ k` elements. Recurse in it
with that colour's size decreased by one.
-/

@[expose] public section

namespace Combinatorics

/-- **Three-colour Ramsey bound.** Let `col : Sym2 V → Fin 3` colour the pairs of `V` and let
`f : Fin 3 → ℕ`. If `3 ^ (f 0 + f 1 + f 2) ≤ T.card`, then for some colour `i` there is
`s ⊆ T` with `s.card = f i` such that every pair of distinct elements of `s` has colour `i`. -/
theorem exists_monochromatic_of_three_pow_le_card {V : Type*} [DecidableEq V]
    (col : Sym2 V → Fin 3) (f : Fin 3 → ℕ) (T : Finset V)
    (hT : 3 ^ (f 0 + f 1 + f 2) ≤ T.card) :
    ∃ i : Fin 3, ∃ s ⊆ T, s.card = f i ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → col s(x, y) = i := by
  generalize hf : f 0 + f 1 + f 2 = k at hT
  induction k generalizing f T with
  | zero => exact ⟨0, ∅, T.empty_subset, by rw [Finset.card_empty]; omega, by simp⟩
  | succ k ih =>
    by_cases hz : ∃ i, f i = 0
    · obtain ⟨i, hi⟩ := hz
      exact ⟨i, ∅, T.empty_subset, by rw [Finset.card_empty, hi], by simp⟩
    push Not at hz
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    obtain ⟨v, hv⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have hcard : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv
    -- One colour class of `T.erase v` has at least `3 ^ k` elements.
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun w ↦ col s(v, w))
      (s := T.erase v) (t := Finset.univ) (fun x _ ↦ Finset.mem_univ _)
    rw [Fin.sum_univ_three] at hsum
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, 3 ^ k ≤ ((T.erase v).filter (fun w ↦ col s(v, w) = i)).card := by
      by_contra! hcon
      have a0 := hcon 0
      have a1 := hcon 1
      have a2 := hcon 2
      omega
    have hf' : Function.update f i (f i - 1) 0 + Function.update f i (f i - 1) 1
        + Function.update f i (f i - 1) 2 = k := by
      have b0 := hz 0
      have b1 := hz 1
      have b2 := hz 2
      fin_cases i <;> simp [Function.update] <;> omega
    obtain ⟨j, s, hsT, hsc, hmono⟩ := ih _ _ hf' hi
    have hsub : s ⊆ T := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hsT hx))
    have hcol : ∀ x ∈ s, col s(v, x) = i := fun x hx ↦ (Finset.mem_filter.mp (hsT hx)).2
    by_cases hji : j = i
    · -- The recursion returned colour `i`: add `v`.
      subst hji
      have hvs : v ∉ s := fun h ↦ by simpa using Finset.mem_of_mem_filter _ (hsT h)
      refine ⟨j, insert v s, Finset.insert_subset hv hsub, ?_, ?_⟩
      · have := hz j
        rw [Finset.card_insert_of_notMem hvs, hsc, Function.update_self]
        omega
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hcol y hy'
        · rw [Sym2.eq_swap]
          exact hcol x hx'
        · exact hmono x hx' y hy' hxy
    · exact ⟨j, s, hsub, by rw [hsc, Function.update_of_ne hji], hmono⟩

end Combinatorics
