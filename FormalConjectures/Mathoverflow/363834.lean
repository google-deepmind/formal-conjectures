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
# Mathoverflow 363834: Circular arrangements with distinct adjacent sums

Zhi-Wei Sun conjectured that every subset with more than two elements of an additive abelian
group of odd order can be arranged in a circle so that the sums of adjacent elements are
pairwise distinct.

*References:*
- [mathoverflow/363834](https://mathoverflow.net/questions/363834).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- Zhi-Wei Sun, *Some new problems in additive combinatorics*,
  [arXiv:1309.1679](https://arxiv.org/abs/1309.1679), Conjecture 3.3 (i).
-/

@[expose] public section

namespace Mathoverflow363834

/-- Let $G$ be an additive abelian group of odd order and $A\subseteq G$ with $|A|=n>2$.
There is an enumeration $a_0,\ldots,a_{n-1}$ of $A$ such that the adjacent sums
$a_i+a_{i+1}$, including the sum of the last and first elements, are pairwise distinct. -/
@[category research open, AMS 5 11 20]
theorem mathoverflow_363834 :
    ∀ (G : Type) [AddCommGroup G] [Finite G], Odd (Nat.card G) →
      ∀ A : Finset G, 2 < A.card →
        ∃ a : Fin A.card → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧
          Function.Injective (fun i => a i + a (finRotate A.card i)) := by
  sorry

end Mathoverflow363834
