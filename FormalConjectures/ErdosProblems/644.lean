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

public import FormalConjecturesUtil

/-!
# Erdős Problem 644

*References:*
- [erdosproblems.com/644](https://www.erdosproblems.com/644)
- [EFKT92] Erdős, P. and Fon-Der-Flaass, D. and Kostochka, A. V. and Tuza, Zs., Small transversals in
  uniform hypergraphs. Siberian Adv. Math. (1992), 82-88.
- [FKW99] Fon-Der-Flaass, D. G. and Kostochka, A. V. and Woodall, D. R., Transversals in uniform
  hypergraphs with property (7,2). Discrete Math. 207 (1999), 277-284.
-/

@[expose] public section

namespace Erdos644

open Filter Asymptotics

/-- For $r \geq 3$, the transversal bound satisfies $f(k,r) \leq 2k$. -/
@[category textbook, AMS 5]
theorem erdos_644.variants.elementary_upper_bound (k r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound k r 2 ≤ ((2 * k : ℕ) : ℕ∞) :=
  Hypergraph.subfamilyTransversalBound_le_mul (by omega)

/-- The extremal parameter is finite, so its conversion to $\mathbb{N}$ loses no value. -/
@[category test, AMS 5]
theorem transversalBound_lt_top (k r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound k r 2 < ⊤ :=
  lt_of_le_of_lt (erdos_644.variants.elementary_upper_bound k r hr)
    (ENat.natCast_lt_top (2 * k))

/-- For $r \geq 3$, the extremal transversal parameter $f(k, r)$ is nondecreasing in $k$. -/
@[category test, AMS 5]
theorem erdos_644.variants.mono_k {k₁ k₂ r : ℕ} (hr : 3 ≤ r) (hk : k₁ ≤ k₂) :
    (Hypergraph.subfamilyTransversalBound k₁ r 2).toNat ≤
      (Hypergraph.subfamilyTransversalBound k₂ r 2).toNat :=
  ENat.toNat_le_toNat (Hypergraph.subfamilyTransversalBound_mono_k hk)
    (transversalBound_lt_top k₂ r hr).ne

/-- For every $r \geq 3$, $f(1, r) = 2$. -/
@[category test, AMS 5]
theorem erdos_644.variants.one_left (r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound 1 r 2 = 2 := by
  refine le_antisymm (by simpa using erdos_644.variants.elementary_upper_bound 1 r hr) ?_
  simpa using Hypergraph.le_subfamilyTransversalBound_of_completeUniform
    (n := 2) (k := 1) (q := r) (a := 2) (by omega)
    fun E hu _ ↦ ⟨Finset.univ, by simp, fun e heE ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hu e heE]; omega)
      exact ⟨v, Finset.mem_univ v, hv⟩⟩

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 3) = 2k$ for all $k \geq 1$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_three (k : ℕ) (hk : 1 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 3 2 = ((2 * k : ℕ) : ℕ∞) := by
  refine le_antisymm (erdos_644.variants.elementary_upper_bound k 3 le_rfl) ?_
  have hsub : 3 * k - 1 - k + 1 = 2 * k := by omega
  simpa [hsub] using
    Hypergraph.le_subfamilyTransversalBound_of_completeUniform (n := 3 * k - 1) (by omega)
      fun E hu hE ↦ Hypergraph.hasFiniteTransversal_two_of_card_le_three hk (by simp; omega) hu hE

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 4) = \lceil \frac{3}{2}k \rceil$ for all $k \geq 2$.

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/erdos-644-hypergraph-transversal-four-lean` (commit `5d2f202`).
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_four (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 4 2 = (((3 * k + 1) / 2 : ℕ) : ℕ∞) := by
  sorry

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 5) = \lceil \frac{5}{4}k \rceil$ for all $k \geq 3$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_five (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 = (((5 * k + 3) / 4 : ℕ) : ℕ∞) := by
  sorry

/--
At $k = 2$, $f(2, 5) = 3$, matching the ceiling formula $\lceil \frac{5 \cdot 2}{4} \rceil = 3$.
-/
@[category test, AMS 5]
theorem erdos_644.variants.two_five :
    Hypergraph.subfamilyTransversalBound 2 5 2 = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using Hypergraph.subfamilyTransversalBound_le_add_one (k := 2) (q := 5) (by omega)
  · simpa using Hypergraph.le_subfamilyTransversalBound_of_lt_choose
      (n := 4) (k := 2) (q := 5) (by omega) (by decide)

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 6) = k$ for all $k \geq 2$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  sorry

/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that
$f(k, 7) \leq \lceil \frac{7}{8}k \rceil$ for all $k \geq 8$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.seven_eighths_upper_bound (k : ℕ) (hk : 8 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 7 2 ≤ (((7 * k + 7) / 8 : ℕ) : ℕ∞) := by
  sorry

/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that $f(4m, 7) \geq 3m + 1$ for all
$m \geq 4$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.four_m_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ((3 * m + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound (4 * m) 7 2 := by
  sorry

/--
Let $f(k,r)$ be minimal such that if $A_1,A_2,\ldots$ is a family of sets, all of size $k$, such
that for every collection of $r$ of the $A_is$ there is some pair $\{x,y\}$ which intersects all of
the $A_j$, then there is some set of size $f(k,r)$ which intersects all of the sets $A_i$. Is it
true that
$$f(k,7)=(1+o(1))\frac{3}{4}k?$$
-/
@[category research open, question, AMS 5]
theorem erdos_644.parts.i :
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ (3 / 4 : ℝ) * k) := by
  sorry

/--
Is it true that for any $r\geq 3$ there exists some constant $c_r$ such that
$$f(k,r)=(1+o(1))c_rk?$$
-/
@[category research open, question, AMS 5]
theorem erdos_644.parts.ii :
    ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, 0 < c ∧
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ c * k) := by
  sorry

end Erdos644
