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
# Ben Green's Open Problem 10

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.10)
- [BeLe96] Bergelson, V. and Leibman, A., *Polynomial extensions of van der Waerden's and
  Szemerédi's theorems*. J. Amer. Math. Soc. 9 (1996), 725--753.
- [BrGo20] Briët, J. and Gopi, S., *Gaussian width bounds with applications to arithmetic
  progressions in random settings*. Int. Math. Res. Not. IMRN 2020, no. 22, 8673--8696.
  [arXiv:1711.05624](https://arxiv.org/abs/1711.05624)
- [BrCS24] Briët, J. and Castro-Silva, D., *On the threshold for Szemerédi's theorem with random
  differences*. Electron. J. Combin. 31 (2024), no. 4, Paper No. 4.8.
  [arXiv:2304.03234](https://arxiv.org/abs/2304.03234)
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace Green10

/--
`IsSetOfRecurrence r S` says that $S \subseteq \mathbb{N}$ is a set of $r$-recurrence: the
conclusion of Szemerédi's theorem for progressions of length $r + 1$ holds with the common
difference restricted to $S$. That is, for every $\delta > 0$ and all large $N$, every set
$A \subseteq \{1, \dots, N\}$ with $|A| \ge \delta N$ contains $x, x + d, \dots, x + rd$ for some
$d \in S$ with $d > 0$.
-/
def IsSetOfRecurrence (r : ℕ) (S : Set ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N, δ * N ≤ (A.card : ℝ) →
    ∃ x d, d ∈ S ∧ 0 < d ∧ ∀ i ≤ r, x + i * d ∈ A

/--
`IsRandomSet p S` says that `S` is a random subset of $\mathbb{N}$ on the probability space `Ω`
in which the events $n \in S$ are independent and $\mathbb{P}(n \in S) = p(n)$.
-/
structure IsRandomSet {Ω : Type*} [MeasureSpace Ω] (p : ℕ → ℝ) (S : Ω → Set ℕ) : Prop where
  /-- Each event $n \in S$ is measurable. -/
  measurableSet (n : ℕ) : MeasurableSet {ω | n ∈ S ω}
  /-- The events $n \in S$ are independent. -/
  indep : ProbabilityTheory.iIndepSet (fun n ↦ {ω | n ∈ S ω}) ℙ
  /-- The event $n \in S$ has probability $p(n)$. -/
  prob (n : ℕ) : ℙ {ω | n ∈ S ω} = ENNReal.ofReal (p n)

/-- The empty set is not a set of $1$-recurrence. -/
@[category test, AMS 5 11]
theorem not_isSetOfRecurrence_empty : ¬ IsSetOfRecurrence 1 ∅ := by
  intro h
  obtain ⟨N, hN⟩ := (h 1 one_pos).exists
  obtain ⟨x, d, hd, -⟩ := hN (Finset.Icc 1 N) subset_rfl (by simp)
  exact hd

def green_10.answer : Set (ℕ → ℝ) := sorry

/--
Let $S \subset \mathbb{N}$ be random. Under what conditions is Roth's theorem for progressions of
length 3 true with common differences in $S$? [Gr24]

We take the model in which the events $n \in S$ are independent with $\mathbb{P}(n \in S) = p(n)$,
see `IsRandomSet`, and ask for the set of $p : \mathbb{N} \to [0, 1]$ for which $S$ is almost
surely a set of $2$-recurrence, see `IsSetOfRecurrence`.

The best known bounds, due to Briët and Gopi [BrGo20] and Briët and Castro-Silva [BrCS24], are
proved for random subsets of $\mathbb{Z}/N\mathbb{Z}$ or $\{1, \dots, N\}$ with high
probability. They are not formalised here.
-/
@[category research open, question value, AMS 5 11 60]
theorem green_10 :
    {p : ℕ → ℝ | (∀ n, p n ∈ Set.Icc 0 1) ∧
      ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] (S : Ω → Set ℕ),
        IsRandomSet p S → ∀ᵐ ω, IsSetOfRecurrence 2 (S ω)} = green_10.answer := by
  sorry

/--
The most optimistic conjecture, recorded in [Gr24]: if $n$ lies in $S$ with probability
$\omega(n)/n$, where $\omega(n) \to \infty$, then $S$ is almost surely a set of $r$-recurrence
for all $r \ge 1$.

We write the hypothesis as $n \cdot \mathbb{P}(n \in S) \to \infty$.
-/
@[category research open, AMS 5 11 60]
theorem green_10.variants.optimistic {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Icc 0 1)
    (hω : Tendsto (fun n : ℕ ↦ n * p n) atTop atTop) (S : Ω → Set ℕ) (hS : IsRandomSet p S) :
    ∀ᵐ ω, ∀ r, 1 ≤ r → IsSetOfRecurrence r (S ω) := by
  sorry

/--
**Bergelson and Leibman** [BeLe96]: Roth's theorem holds with common differences restricted to
the cubes $S = \{1^3, 2^3, 3^3, \dots\}$, as noted in [Gr24].
-/
@[category research solved, AMS 5 11]
theorem green_10.variants.cubes : IsSetOfRecurrence 2 (Set.range fun n : ℕ ↦ (n + 1) ^ 3) := by
  sorry

end Green10
