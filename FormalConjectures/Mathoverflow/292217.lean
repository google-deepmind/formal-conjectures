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
# Robust partitioning of matroid unions

*Reference:* [mathoverflow/292217](https://mathoverflow.net/questions/292217)
asked by user [*eig*](https://mathoverflow.net/users/7020/eig)

Let $M$ be a matroid and $M \vee M$ its union with itself: a set is independent in $M \vee M$ when
it is a disjoint union $I_1 \cup I_2$ of two independent sets of $M$. A posted answer shows that the
analogous property fails for the union $M \vee N$ of two different matroids.
-/

@[expose] public section

namespace Mathoverflow292217

/-- `I` is independent in the matroid union $M \vee M$. -/
def IsUnionIndep {α : Type} (M : Matroid α) (I : Set α) : Prop :=
  ∃ I₁ I₂ : Set α, M.Indep I₁ ∧ M.Indep I₂ ∧ Disjoint I₁ I₂ ∧ I = I₁ ∪ I₂

@[category test, AMS 5]
theorem isUnionIndep_empty {α : Type} (M : Matroid α) : IsUnionIndep M ∅ :=
  ⟨∅, ∅, M.empty_indep, M.empty_indep, disjoint_bot_left, by simp⟩

/--
Is there a constant $c$ such that for every (finite) matroid $M$ one can choose, for every
independent set $I$ of $M \vee M$, a splitting $P(I) = (I_1, I_2)$ of $I$ into disjoint independent
sets of $M$, such that $|I \triangle I'| \le 2$ implies $|I_1 \triangle I'_1| \le c$ and
$|I_2 \triangle I'_2| \le c$?

The source says "small, say at most $2$" and "at most some constant"; the constant is uniform over
all matroids, since a bound depending on $M$ (such as twice its rank) is trivial.
-/
@[category research open, question, AMS 5]
theorem exists_robust_partition :
    ∃ c : ℕ, ∀ (α : Type) [Finite α] (M : Matroid α),
      ∃ P : Set α → Set α × Set α,
        (∀ I, IsUnionIndep M I →
          M.Indep (P I).1 ∧ M.Indep (P I).2 ∧ Disjoint (P I).1 (P I).2 ∧ (P I).1 ∪ (P I).2 = I) ∧
        ∀ I I', IsUnionIndep M I → IsUnionIndep M I' → (symmDiff I I').ncard ≤ 2 →
          (symmDiff (P I).1 (P I').1).ncard ≤ c ∧ (symmDiff (P I).2 (P I').2).ncard ≤ c := by
  sorry

end Mathoverflow292217
