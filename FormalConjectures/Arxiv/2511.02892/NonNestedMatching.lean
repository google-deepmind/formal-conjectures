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
# Monochromatic non-nested matchings in ordered complete graphs

Order the vertices of the complete graph $K_m$ as $1, 2, \dots, m$. Two independent edges $ij$
and $st$ with $i < j$ and $s < t$ are *nested* if $i < s < t < j$ or $s < i < j < t$. A matching
is *non-nested* if no two of its edges are nested.

We write the edge with endpoints $i < j$ as the pair `(i, j)`.

*References:*
- J. Barát, *Non-nested matching*, Problem 1.1 in A. Onderko (ed.), *Open problems of the 33rd
  Workshop on Cycles and Colourings*, [arXiv:2511.02892](https://arxiv.org/abs/2511.02892) (2025).
- J. Barát, A. Gyárfás and G. Tóth, *Monochromatic spanning trees and matchings in ordered
  complete graphs*, J. Graph Theory 105 (4) (2024), 523–541.
  [arXiv:2210.10135](https://arxiv.org/abs/2210.10135)
- J. Barát, A. Freschi and G. Tóth, *Matchings avoiding ordered patterns*,
  [arXiv:2512.15461](https://arxiv.org/abs/2512.15461) (2025).
-/

@[expose] public section

namespace Arxiv.«2511.02892»

variable {α : Type*} [LinearOrder α]

/-- Two edges `e` and `f`, each written with its smaller endpoint first, are *nested* if one of
them lies strictly inside the other. -/
def Nested (e f : α × α) : Prop :=
  (e.1 < f.1 ∧ f.2 < e.2) ∨ (f.1 < e.1 ∧ e.2 < f.2)

instance (e f : α × α) : Decidable (Nested e f) := by
  unfold Nested; infer_instance

/-- A finite set of pairs is a *matching* if each pair `(i, j)` satisfies `i < j` and distinct
pairs have no common endpoint. -/
def IsMatching (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, e.1 < e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

instance (M : Finset (α × α)) : Decidable (IsMatching M) := by
  unfold IsMatching; infer_instance

/-- A *non-nested matching* is a matching in which no two edges are nested. -/
def IsNonNestedMatching (M : Finset (α × α)) : Prop :=
  IsMatching M ∧ ∀ e ∈ M, ∀ f ∈ M, ¬ Nested e f

instance (M : Finset (α × α)) : Decidable (IsNonNestedMatching M) := by
  unfold IsNonNestedMatching; infer_instance

/-- Every red/blue colouring of the edges of the ordered complete graph on `Fin m` has a
monochromatic non-nested matching with `n` edges. The colour of the edge with endpoints `i < j`
is `c (i, j)`; the values of `c` at other pairs are not used. -/
def HasMonoNonNestedMatching (m n : ℕ) : Prop :=
  ∀ c : Fin m × Fin m → Bool, ∃ M : Finset (Fin m × Fin m),
    M.card = n ∧ IsNonNestedMatching M ∧ ∃ b, ∀ e ∈ M, c e = b

instance (m n : ℕ) : Decidable (HasMonoNonNestedMatching m n) := by
  unfold HasMonoNonNestedMatching; infer_instance

/-- The answer to `ramsey_non_nested`. -/
def ramsey_non_nested.answer (n : ℕ) : ℕ := sorry

/-- Determine the smallest $m$ such that in every $2$-colouring of the edges of the ordered
complete graph $K_m$ there is a monochromatic non-nested matching of size $n$.
([Problem 1.1](https://arxiv.org/pdf/2511.02892#page=2))

The answer lies between $3n - 1$ and $4n - 2$. -/
@[category research open, question value, AMS 5]
theorem ramsey_non_nested (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {m | HasMonoNonNestedMatching m n} (ramsey_non_nested.answer n) := by
  sorry

/-- Every $2$-coloured ordered complete graph on $3n - 1$ vertices contains a monochromatic
non-nested matching of size $n$ ([Conjecture 2.5](https://arxiv.org/pdf/2210.10135#page=5) of
Barát, Gyárfás and Tóth). Since some $2$-colouring of $K_{3n-2}$ has no monochromatic matching of
size $n$, the conjecture says that the answer to
[Problem 1.1](https://arxiv.org/pdf/2511.02892#page=2) is $3n - 1$. -/
@[category research open, AMS 5]
theorem ramsey_non_nested.variants.three_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {m | HasMonoNonNestedMatching m n} (3 * n - 1) := by
  sorry

/-- Two crossing edges form a non-nested matching. -/
@[category test, AMS 5]
theorem isNonNestedMatching_crossing :
    IsNonNestedMatching ({(0, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two separated edges form a non-nested matching. -/
@[category test, AMS 5]
theorem isNonNestedMatching_separated :
    IsNonNestedMatching ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two nested edges do not form a non-nested matching. -/
@[category test, AMS 5]
theorem not_isNonNestedMatching_nested :
    ¬ IsNonNestedMatching ({(0, 3), (1, 2)} : Finset (Fin 4 × Fin 4)) := by
  decide

/-- Two edges with a common endpoint do not form a matching. -/
@[category test, AMS 5]
theorem not_isNonNestedMatching_common_endpoint :
    ¬ IsNonNestedMatching ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  decide

/-- For $n = 1$ the smallest $m$ is $2 = 3 \cdot 1 - 1$. -/
@[category test, AMS 5]
theorem ramsey_non_nested.variants.three_mul_sub_one_one :
    IsLeast {m | HasMonoNonNestedMatching m 1} (3 * 1 - 1) := by
  refine ⟨by decide, fun m hm => ?_⟩
  by_contra h
  interval_cases m
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

end Arxiv.«2511.02892»
