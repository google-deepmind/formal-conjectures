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
# Permutations which change the value of a convergent series

*Reference:* [mathoverflow/452771](https://mathoverflow.net/questions/452771)
asked by user [*Et-*](https://mathoverflow.net/users/510498/et)

For a permutation $\sigma$ of $\mathbb{N}$, when is there a convergent series $\sum a_n$ of reals
such that the rearranged series $\sum a_{\sigma(n)}$ also converges, but to a different value?

An interval is a finite set of consecutive integers. The asker proves (by the Cauchy criterion)
that the following condition on $\sigma$ must fail for such a series to exist: there is an
increasing filtration $S_0 \subseteq S_1 \subseteq \cdots$ of $\mathbb{N}$ such that, for a
single bound $K$, every $S_i$ and every image $\sigma(S_i)$ is a union of at most $K$ intervals.
The question is whether the failure of this condition is also sufficient.

Indices start at $0$, and a series converges to $s$ when its partial sums tend to $s$.
-/

@[expose] public section

namespace Mathoverflow452771

/-- `S` is a union of at most `K` intervals of consecutive natural numbers. -/
def IsUnionOfIntervals (K : ℕ) (S : Set ℕ) : Prop :=
  ∃ m ≤ K, ∃ l r : Fin m → ℕ, S = ⋃ j, Set.Icc (l j) (r j)

/-- The asker's interval-filtration condition: an increasing filtration of `ℕ` by sets `S i`
such that each `S i` and each `σ '' S i` is a union of at most `K` intervals. -/
def IntervalCondition (σ : Equiv.Perm ℕ) : Prop :=
  ∃ K : ℕ, ∃ S : ℕ → Set ℕ, Monotone S ∧ (⋃ i, S i) = Set.univ ∧
    ∀ i, IsUnionOfIntervals K (S i) ∧ IsUnionOfIntervals K (σ '' S i)

/-- The series `∑ a n` converges to `s`. -/
def SeriesTendsTo (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds s)

@[category test, AMS 40]
theorem isUnionOfIntervals_empty (K : ℕ) : IsUnionOfIntervals K ∅ :=
  ⟨0, Nat.zero_le K, Fin.elim0, Fin.elim0, by simp⟩

/-- The identity permutation satisfies the interval condition (take `S i = [0, i]`). -/
@[category test, AMS 40]
theorem intervalCondition_refl : IntervalCondition (Equiv.refl ℕ) := by
  refine ⟨1, fun i => Set.Icc 0 i, fun a b h => Set.Icc_subset_Icc le_rfl h, ?_, fun i => ?_⟩
  · ext n
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨n, Nat.zero_le n, le_rfl⟩
  · have h : IsUnionOfIntervals 1 (Set.Icc 0 i) := ⟨1, le_rfl, fun _ => 0, fun _ => i, (Set.iUnion_const _).symm⟩
    simpa using h

/--
Let $\sigma$ be a permutation of $\mathbb{N}$ for which the interval-filtration condition fails.
Is there then a convergent series $\sum a_n$ of reals such that $\sum a_{\sigma(n)}$ also converges,
but to a different value?
-/
@[category research open, question, AMS 40]
theorem interval_condition_sufficient : ∀ σ : Equiv.Perm ℕ, ¬ IntervalCondition σ →
    ∃ (a : ℕ → ℝ) (s t : ℝ), SeriesTendsTo a s ∧ SeriesTendsTo (fun n => a (σ n)) t ∧ s ≠ t := by
  sorry

end Mathoverflow452771
