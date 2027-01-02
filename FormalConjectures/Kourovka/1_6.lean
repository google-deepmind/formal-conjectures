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
# Problem 1.6

by L. A. Bokut'

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.6.
-/

@[expose] public section

namespace Kourovka.«1.6»

/-- A group is *right-orderable* if it admits a linear order invariant under right
multiplication. -/
def IsRightOrderable (G : Type*) [Group G] : Prop :=
  ∃ ord : LinearOrder G, letI := ord; MulRightMono G

/--
(A. I. Mal'cev). For every field $K$ and every right-ordered group $G$, is the group algebra
$K[G]$ embeddable into a skew field?

The Notebook leaves the coefficients implicit. Following Bergman's discussion of Mal'cev's
question, the main formulation is over an arbitrary field $K$.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_1_6 :
    ∀ (K : Type) [Field K] (G : Type) [Group G], IsRightOrderable G →
      ∃ (D : Type) (_ : DivisionRing D) (f : MonoidAlgebra K G →+* D),
        Function.Injective f := by
  sorry

/--
The integral formulation of Problem 1.6: is the integral group ring $\mathbb{Z}[G]$ of a
right-ordered group embeddable into a skew field?

This only tests the characteristic-zero case over $\mathbb{Q}$: an embedding of
$\mathbb{Z}[G]$ into a skew field extends to $\mathbb{Q}[G]$ by inverting the nonzero integers,
which are central in the target.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_1_6.variants.integers :
    ∀ (G : Type) [Group G], IsRightOrderable G →
      ∃ (D : Type) (_ : DivisionRing D) (f : MonoidAlgebra ℤ G →+* D),
        Function.Injective f := by
  sorry

/-- The additive group of integers, written multiplicatively, is right-orderable. -/
@[category test, AMS 6 20]
theorem isRightOrderable_int : IsRightOrderable (Multiplicative ℤ) := by
  let ord : LinearOrder (Multiplicative ℤ) :=
    LinearOrder.lift' Multiplicative.toAdd Multiplicative.toAdd.injective
  refine ⟨ord, ?_⟩
  let := ord
  refine ⟨?_⟩
  intro c a b h
  change Multiplicative.toAdd a ≤ Multiplicative.toAdd b at h
  change Multiplicative.toAdd (a * c) ≤ Multiplicative.toAdd (b * c)
  simpa using add_le_add_right h (Multiplicative.toAdd c)

end Kourovka.«1.6»
