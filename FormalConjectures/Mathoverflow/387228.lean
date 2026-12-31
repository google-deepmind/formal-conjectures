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
# A frequency inequality for union-closed families and filters

*References:*
- [Steve, MathOverflow 387228](https://mathoverflow.net/questions/387228)
-/

@[expose] public section

namespace Mathoverflow387228

/--
Let $\mathcal A$ be a union-closed family of more than one subset of $[n]$ and
$\mathcal U$ an upward-closed family. Suppose a bijection $f:\mathcal A\to\mathcal U$
satisfies $A\subseteq f(A)$ and the Boolean intervals $[A,f(A)]$ are pairwise disjoint.
Writing $\mathcal F_x$ for the members of $\mathcal F$ containing $x$, must
$\sum_x|\mathcal A_x|^2\ge\sum_x|\mathcal U_x|(|\mathcal U|-|\mathcal U_x|)$ hold?
-/
@[category research open, question, AMS 5]
theorem frequency_inequality :
    ∀ (n : ℕ) (A U : Finset (Finset (Fin n)))
    (hcard : 1 < A.card) (hu : ∀ a ∈ A, ∀ b ∈ A, a ∪ b ∈ A)
    (hup : ∀ a ∈ U, ∀ b : Finset (Fin n), a ⊆ b → b ∈ U)
    (f : ↥A ≃ ↥U) (hsub : ∀ a, a.val ⊆ (f a).val)
    (hdis : ∀ a b, a ≠ b →
      Disjoint (Set.Icc a.val (f a).val) (Set.Icc b.val (f b).val)),
    ∑ x : Fin n, (U.filter (x ∈ ·)).card * (U.card - (U.filter (x ∈ ·)).card) ≤
      ∑ x : Fin n, (A.filter (x ∈ ·)).card ^ 2 := by
  sorry

end Mathoverflow387228
