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

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Matroid $f$-vectors, $h$-vectors, and pure order ideals of monomials

This file defines `monomialDegree`, `IsPureOrderIdeal`, and the `Matroid.fVector` and
`Matroid.hVector` of a finite matroid, together with basic API lemmas.
-/

open Finset

/-- The total degree of a monomial `m : Fin d → ℕ`, given by the sum of its exponents. -/
def monomialDegree {d : ℕ} (m : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, m j

/-- A finite set `O` of monomials in `d` variables is a **pure order ideal of degree `s`** if
it is nonempty, closed under divisibility (`m' ≤ m`), and every maximal element of `O` has
total degree `s`. -/
def IsPureOrderIdeal {d : ℕ} (O : Finset (Fin d → ℕ)) (s : ℕ) : Prop :=
  O.Nonempty ∧
  (∀ m ∈ O, ∀ m' : Fin d → ℕ, m' ≤ m → m' ∈ O) ∧
  (∀ m ∈ O, (∀ m' ∈ O, m ≤ m' → m' = m) → monomialDegree m = s)

/-- Every pure order ideal contains the zero monomial, so it has exactly one monomial of
degree $0$. -/
lemma isPureOrderIdeal_card_degree_zero {d s : ℕ} {O : Finset (Fin d → ℕ)}
    (hO : IsPureOrderIdeal O s) :
    (O.filter fun m => monomialDegree m = 0).card = 1 := by
  obtain ⟨⟨m₀, hm₀⟩, hdown, _⟩ := hO
  have h0 : (0 : Fin d → ℕ) ∈ O := hdown m₀ hm₀ 0 (fun _ => Nat.zero_le _)
  have heq : (O.filter fun m => monomialDegree m = 0) = {0} := by
    ext m
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, hdeg⟩
      funext j
      have hsum : ∑ i : Fin d, m i = 0 := hdeg
      exact (Finset.sum_eq_zero_iff.mp hsum) j (mem_univ j)
    · rintro rfl
      exact ⟨h0, by simp [monomialDegree]⟩
  rw [heq, card_singleton]

/-- The singleton `{0}` is a pure order ideal of degree $0$ in $0$ variables. -/
lemma isPureOrderIdeal_zero :
    IsPureOrderIdeal ({(0 : Fin 0 → ℕ)} : Finset (Fin 0 → ℕ)) 0 := by
  refine ⟨⟨0, mem_singleton_self _⟩, ?_, ?_⟩
  · intro m hm m' _
    rw [mem_singleton] at hm ⊢
    exact Subsingleton.elim m' 0
  · intro m hm _
    rw [mem_singleton] at hm
    subst hm
    simp [monomialDegree]

namespace Matroid

/-- The `i`-th entry of the **$f$-vector** of a finite matroid `M`: the number of independent
subsets of `E` of cardinality `i`. -/
noncomputable def fVector {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) (i : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun I : Finset E => M.Indep (I : Set E) ∧ I.card = i).card

/-- The `k`-th entry of the **$h$-vector** of a finite matroid `M` of rank `r = M.eRank.toNat`,
defined by $h_k(M) = \sum_{i=0}^k (-1)^{k-i} \binom{r - i}{k - i} f_i(M)$. -/
noncomputable def hVector {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - i) * ((M.eRank.toNat - i).choose (k - i) : ℤ) * (fVector M i : ℤ)

/-- Every finite matroid has $f_0(M) = 1$ (only the empty set is independent of size $0$). -/
lemma fVector_zero {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) :
    fVector M 0 = 1 := by
  classical
  unfold fVector
  have heq : (Finset.univ.filter fun I : Finset E => M.Indep (I : Set E) ∧ I.card = 0) = {∅} := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Finset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨by simp, rfl⟩
  rw [heq, card_singleton]

/-- Every finite matroid has $h_0(M) = 1$. -/
lemma hVector_zero {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) :
    hVector M 0 = 1 := by
  simp [hVector, fVector_zero]

end Matroid
