/-
Copyright 2025 The Formal Conjectures Authors.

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
public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Mathoverflow 514705

Let $0 \le m < n$, let $\mathcal{F}$ be a union-closed family of subsets of
$[n] = \{1, \dots, n\}$, and let $x_1, \dots, x_n$ be nonnegative real numbers. The proposed
strengthening of Frankl's conjecture asserts that some $k \in [n]$ satisfies
$$\sum_{A \in \mathcal{F},\ k \in A} \sum_{B \subseteq A \setminus \{k\},\ |B| = m}
\prod_{i \in B} x_i \ \ge \
\sum_{A \in \mathcal{F},\ k \notin A} \sum_{B \subseteq A,\ |B| = m} \prod_{i \in B} x_i.$$
For $m = 0$ this is Frankl's union-closed sets conjecture. The question asks for a counterexample.
As in Frankl's conjecture, the family is required to contain a nonempty set, which excludes the
degenerate family $\{\emptyset\}$.

*References:*
- [mathoverflow/514705](https://mathoverflow.net/questions/514705), asked by user
  [*Veronica Phan*](https://mathoverflow.net/users/432274/veronica-phan).
-/

@[expose] public section

namespace Mathoverflow514705

/-- The proposed strengthening of Frankl's conjecture using elementary symmetric sums. -/
def StrongConjecture : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    m < n → UnionClosed.IsUnionClosed F → (∃ A ∈ F, A.Nonempty) → (∀ i, 0 ≤ x i) →
      ∃ k : Fin n,
        ∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- Is there a counterexample to the elementary symmetric strengthening of Frankl's
conjecture? -/
@[category research open, question, AMS 5]
theorem mathoverflow_514705 : ¬ StrongConjecture := by
  sorry

end Mathoverflow514705
