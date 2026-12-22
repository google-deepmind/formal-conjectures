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
# Talagrand's combinatorics problem

Let $0 \\leq \\delta \\leq 1/2$ and let $P$ be the product measure on $\{0,1\}^N$ that gives mass
$\\delta$ to $1$ in each coordinate. Points of $\{0,1\}^N$ are identified with subsets of
$\{1, \dots, N\}$. For a family $D$ of subsets and an integer $q$, write $D^{(q)}$ for the
subsets that cannot be covered by $q$ members of $D$. For a subset $I$, write $B(I)$ for the
subsets that contain $I$.

Talagrand asks whether there is a number $q$, independent of $N$ and $\\delta$, such that every
family $D$ with $P(D) \\geq 1 - 1/q$ admits a family $\\mathcal{G}$ of subsets with
$D^{(q)} \\subseteq \\bigcup_{I \\in \\mathcal{G}} B(I)$ and
$\\sum_{I \\in \\mathcal{G}} \\delta^{|I|} \\leq 1/2$. He offers \$1000 for a proof, and also for
the weaker statement in which $\\delta$ is replaced by some $\\delta'$ depending only on
$\\delta$. For $\\delta = 1/2$ the statement holds with $q = 2$.

*References:*
- M. Talagrand, *Make \$1000 from simple combinatorics*,
  https://michel.talagrand.net/prizes/combinatorics/combinatorics.tex
- M. Talagrand, *Are many small sets explicitly small?*, STOC 2010, 13–35.
- Issue https://github.com/google-deepmind/formal-conjectures/issues/1854
-/

@[expose] public section

open Finset

namespace TalagrandCombinatorics

/-- The product measure $P$ of a family `D` of subsets of `Fin N`: each element of `Fin N`
belongs to a random subset independently with probability `δ`. -/
def prodMeasure (δ : ℝ) {N : ℕ} (D : Finset (Finset (Fin N))) : ℝ :=
  ∑ x ∈ D, δ ^ x.card * (1 - δ) ^ (N - x.card)

/-- `D^{(q)}`: the subsets `x` of `Fin N` that cannot be covered by `q` members of `D`. -/
def uncovered (q : ℕ) {N : ℕ} (D : Finset (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {x | ∀ s : Fin q → Finset (Fin N), (∀ k, s k ∈ D) → ¬ x ⊆ univ.biUnion s}

/-- `B(I)`: the subsets of `Fin N` that contain `I`. -/
def upperSet {N : ℕ} (I : Finset (Fin N)) : Set (Finset (Fin N)) :=
  {x | I ⊆ x}

/--
**Talagrand's combinatorics problem.** Is there a number $q$, independent of $N$ and
$\\delta$, such that for every family $D$ with $P(D) \\geq 1 - 1/q$ there is a family
$\\mathcal{G}$ of subsets with $D^{(q)} \\subseteq \\bigcup_{I \\in \\mathcal{G}} B(I)$ and
$\\sum_{I \\in \\mathcal{G}} \\delta^{|I|} \\leq 1/2$?
-/
@[category research open, question, AMS 5 60]
theorem talagrand_combinatorics :
    ∃ q : ℕ, 0 < q ∧ ∀ (N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ D : Finset (Finset (Fin N)), 1 - 1 / (q : ℝ) ≤ prodMeasure δ D →
        ∃ G : Finset (Finset (Fin N)),
          uncovered q D ⊆ ⋃ I ∈ G, upperSet I ∧ ∑ I ∈ G, δ ^ I.card ≤ 1 / 2 := by
  sorry

/--
**Talagrand's combinatorics problem, weaker form.** Is there a number $q$, independent of $N$
and $\\delta$, and a function $\\delta' $ of $\\delta$ only, such that for every family $D$ with
$P(D) \\geq 1 - 1/q$ there is a family $\\mathcal{G}$ of subsets with
$D^{(q)} \\subseteq \\bigcup_{I \\in \\mathcal{G}} B(I)$ and
$\\sum_{I \\in \\mathcal{G}} \\delta'^{|I|} \\leq 1/2$?
-/
@[category research open, question, AMS 5 60]
theorem talagrand_combinatorics_weak :
    ∃ q : ℕ, 0 < q ∧ ∃ δ' : ℝ → ℝ, ∀ (N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ D : Finset (Finset (Fin N)), 1 - 1 / (q : ℝ) ≤ prodMeasure δ D →
        ∃ G : Finset (Finset (Fin N)),
          uncovered q D ⊆ ⋃ I ∈ G, upperSet I ∧ ∑ I ∈ G, δ' δ ^ I.card ≤ 1 / 2 := by
  sorry


/-- $P$ is a probability measure: $P(\{0,1\}^N) = 1$. -/
@[category test, AMS 5 60]
theorem prodMeasure_univ (δ : ℝ) (N : ℕ) :
    prodMeasure δ (univ : Finset (Finset (Fin N))) = 1 := by
  unfold prodMeasure
  rw [show (univ : Finset (Finset (Fin N))) = (univ : Finset (Fin N)).powerset from
    powerset_univ.symm]
  rw [sum_powerset_apply_card (fun k => δ ^ k * (1 - δ) ^ (N - k))]
  simp only [card_fin, nsmul_eq_mul]
  rw [show (∑ x ∈ range (N + 1), (N.choose x : ℝ) * (δ ^ x * (1 - δ) ^ (N - x))) =
    ∑ m ∈ range (N + 1), δ ^ m * (1 - δ) ^ (N - m) * (N.choose m) from
    sum_congr rfl fun m _ => by ring]
  rw [← add_pow]
  ring

/-- The empty set is covered by any single member of a nonempty family $D$, so it is not in
$D^{(1)}$. -/
@[category test, AMS 5 60]
theorem empty_notMem_uncovered_one {N : ℕ} {D : Finset (Finset (Fin N))} (hD : D.Nonempty) :
    (∅ : Finset (Fin N)) ∉ uncovered 1 D := by
  obtain ⟨d, hd⟩ := hD
  intro h
  exact h (fun _ => d) (fun _ => hd) (empty_subset _)

/-- If $D$ contains the full set $\{1, \dots, N\}$, then every set is covered by one member of
$D$, so $D^{(q)}$ is empty for $q \\geq 1$. -/
@[category test, AMS 5 60]
theorem uncovered_eq_empty_of_univ_mem {N q : ℕ} (hq : 0 < q) {D : Finset (Finset (Fin N))}
    (hD : (univ : Finset (Fin N)) ∈ D) : uncovered q D = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  refine h (fun _ => univ) (fun _ => hD) ?_
  obtain ⟨k⟩ := Fin.pos_iff_nonempty.mp hq
  exact (subset_univ x).trans (subset_biUnion_of_mem (u := fun _ : Fin q => univ) (mem_univ k))

/-- $I \\in B(I)$. -/
@[category test, AMS 5 60]
theorem self_mem_upperSet {N : ℕ} (I : Finset (Fin N)) : I ∈ upperSet I :=
  show I ⊆ I from subset_rfl

end TalagrandCombinatorics
