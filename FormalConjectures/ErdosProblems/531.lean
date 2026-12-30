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
# Erdős Problem 531

The problem asks to estimate the two-colour Folkman number $F(k)$. We read this as asking for
$F(k)$ up to a constant factor, with the unknown function `erdos_531.answer`. The known lower
bounds are recorded as variants.

*References:*
- [erdosproblems.com/531](https://www.erdosproblems.com/531)
- [Er73] Erdős, P., _Problems and results on combinatorial number theory_. A survey of
  combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo., 1971)
  (1973), 117-138.
- [ErSp89] Erdős, P. and Spencer, J., _Monochromatic sumsets_. J. Combin. Theory Ser. A 50
  (1989), 162-163.
- [GRS90] Graham, R. L., Rothschild, B. L. and Spencer, J. H., _Ramsey theory_, 2nd ed., Wiley
  (1990).
- [BENTW17] Balogh, J., Eberhard, S., Narayanan, B., Treglown, A. and Wagner, A. Z., _An improved
  lower bound for Folkman's theorem_. Bull. Lond. Math. Soc. 49 (2017), 745-747.
  [arXiv:1703.02473](https://arxiv.org/abs/1703.02473)
-/

@[expose] public section

open Filter

open scoped Asymptotics

namespace Erdos531

/-- All nonempty subset sums of `A` receive the same colour under `χ`. -/
def SubsetSumsMonochromatic (χ : ℕ → Bool) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ T ⊆ A, S.Nonempty → T.Nonempty → χ (∑ a ∈ S, a) = χ (∑ a ∈ T, a)

/-- Every two-colouring of $\{1, \ldots, N\}$ has a set $A$ of $k$ positive integers whose nonempty
subset sums all lie in $\{1, \ldots, N\}$ and have the same colour. A colouring of
$\{1, \ldots, N\}$ is given by any `χ : ℕ → Bool`, since only the colours of $1, \ldots, N$ are
used. -/
def Forces (k N : ℕ) : Prop :=
  ∀ χ : ℕ → Bool, ∃ A : Finset ℕ, A.card = k ∧ (∀ a ∈ A, 0 < a) ∧ ∑ a ∈ A, a ≤ N ∧
    SubsetSumsMonochromatic χ A

/-- The two-colour Folkman number $F(k)$, the least $N$ such that `Forces k N` holds. It is well
defined by Folkman's theorem, `erdos_531.variants.folkman`. -/
noncomputable def F (k : ℕ) : ℕ :=
  sInf {N | Forces k N}

/-- `Forces k N` is monotone in `N`, so $F(k)$ is a threshold. -/
@[category API, AMS 5 11]
theorem forces_mono {k N M : ℕ} (h : Forces k N) (hNM : N ≤ M) : Forces k M := by
  intro χ
  obtain ⟨A, hcard, hpos, hsum, hmono⟩ := h χ
  exact ⟨A, hcard, hpos, hsum.trans hNM, hmono⟩

/-- For $k = 1$ the set $A = \{1\}$ works in $\{1\}$. -/
@[category test, AMS 5 11]
theorem forces_one_one : Forces 1 1 := by
  intro χ
  refine ⟨{1}, by simp, by simp, by simp, ?_⟩
  intro S hS T hT hSne hTne
  rw [Finset.subset_singleton_iff] at hS hT
  rcases hS with rfl | rfl
  · simp at hSne
  rcases hT with rfl | rfl
  · simp at hTne
  rfl

/-- No positive integer has all its subset sums in the empty interval. -/
@[category test, AMS 5 11]
theorem not_forces_one_zero : ¬ Forces 1 0 := by
  intro h
  obtain ⟨A, hcard, hpos, hsum, -⟩ := h fun _ ↦ true
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
  simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hpos hsum
  omega

/-- $F(1) = 1$. -/
@[category test, AMS 5 11]
theorem F_one : F 1 = 1 := by
  refine le_antisymm (Nat.sInf_le forces_one_one) (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  have hmem : F 1 ∈ {N | Forces 1 N} := Nat.sInf_mem ⟨1, forces_one_one⟩
  rw [h0] at hmem
  exact not_forces_one_zero hmem

/-- Colour $\{1, \ldots, 8\}$ by membership in $\{1, 2, 4, 8\}$. Then no two distinct $a, b$ have
$a$, $b$ and $a + b \le 8$ of the same colour, so `Forces 2 8` fails. -/
@[category test, AMS 5 11]
theorem not_forces_two_eight : ¬ Forces 2 8 := by
  intro h
  obtain ⟨A, hcard, hpos, hsum, hmono⟩ := h fun n ↦ decide (n ∈ ({1, 2, 4, 8} : Finset ℕ))
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have h1 := hmono {a} (by simp) {b} (by simp [Finset.subset_iff]) (by simp) (by simp)
  have h2 := hmono {a} (by simp) {a, b} subset_rfl (by simp) (by simp)
  have ha := hpos a (by simp)
  have hb := hpos b (by simp)
  rw [Finset.sum_pair hab] at hsum h2
  simp only [Finset.sum_singleton] at h1 h2
  have ha' : a ≤ 7 := by omega
  have hb' : b ≤ 7 := by omega
  interval_cases a <;> interval_cases b <;> simp_all

def erdos_531.answer : ℕ → ℝ := sorry

/--
Let $F(k)$ be the minimal $N$ such that if we two-colour $\{1, \ldots, N\}$ there is a set $A$ of
size $k$ such that all subset sums $\sum_{a \in S} a$ (for $\emptyset \ne S \subseteq A$) are
monochromatic. Estimate $F(k)$.

As in [BENTW17], the subset sums must lie in $\{1, \ldots, N\}$, so that their colours are
defined.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_531 : (fun k ↦ (F k : ℝ)) =Θ[atTop] erdos_531.answer := by
  sorry

/--
Folkman's theorem: for every $k$ some $N$ satisfies `Forces k N`, so $F(k)$ exists. It was proved
by Folkman and by Sanders, and it also follows from Rado's theorem; see [GRS90].
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000031"]
theorem erdos_531.variants.folkman (k : ℕ) : ∃ N, Forces k N := by
  sorry

/--
Erdős and Spencer [ErSp89] proved $F(k) \ge 2^{c k^2 / \log k}$ for some constant $c > 0$.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000031"]
theorem erdos_531.variants.erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k := by
  sorry

/--
Balogh, Eberhard, Narayanan, Treglown and Wagner [BENTW17] proved $F(k) \ge 2^{2^{k-1}/k}$.
They state the bound for all $k \in \mathbb{N}$. With $A \subseteq \{1, \ldots, N\}$ as here,
$F(1) = 1$ (`F_one`), so we require $k \ge 2$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000001"]
theorem erdos_531.variants.bentw (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) - 1) / k) ≤ F k := by
  sorry

end Erdos531
