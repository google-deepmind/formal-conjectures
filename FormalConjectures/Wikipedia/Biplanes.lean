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
# Biplanes

A **biplane** is a symmetric design with $\lambda = 2$: a collection of $v$ blocks of size $k$
on $v$ points such that every two distinct points lie in exactly two common blocks. Only finitely
many biplanes are known, and it is an open problem whether infinitely many exist.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Block_design#Biplanes)
* [CKL25] Cambie, S., Kim, J. and Lee, H. (2025). "On the order of intersecting hypergraphs."
  [arXiv:2504.05162](https://arxiv.org/abs/2504.05162), Section 6.
* [ADP20] Alavi, S. H., Daneshkhah, A. and Praeger, C. E. (2020). "Symmetries of biplanes."
  [arXiv:2004.04535](https://arxiv.org/abs/2004.04535).
-/

@[expose] public section

namespace Biplanes

/-- A **biplane of positive order** with block size $k$ on $v > 0$ points, given by its blocks:
there are $v$ blocks, each of size $k$, and every two distinct points lie in exactly two
common blocks. -/
def IsBiplane {v : ℕ} (k : ℕ) (D : Finset (Finset (Fin v))) : Prop :=
  0 < v ∧ 2 < k ∧ D.card = v ∧ (∀ B ∈ D, B.card = k) ∧
    ∀ x y : Fin v, x ≠ y → (D.filter fun B => x ∈ B ∧ y ∈ B).card = 2

instance {v : ℕ} (k : ℕ) (D : Finset (Finset (Fin v))) : Decidable (IsBiplane k D) := by
  unfold IsBiplane
  infer_instance

/--
**Infinitely many biplanes.**

Is it true that for every $N$ there is a biplane whose block size is at least $N$?
Equivalently, are there biplanes of arbitrarily large order? Only $18$ biplanes are known,
the largest having block size $13$, and it is unknown whether infinitely many exist [CKL25].
-/
@[category research open, question, AMS 5]
theorem infinitely_many_biplanes :
    ∀ N : ℕ, ∃ v k : ℕ, N ≤ k ∧ ∃ D : Finset (Finset (Fin v)), IsBiplane k D := by
  sorry

/--
**The biplane of order $14$.**

Does there exist a biplane with parameters $(121, 16, 2)$? This is the smallest set of parameters
for which the existence of a biplane is undecided [CKL25].
-/
@[category research open, question, AMS 5 51]
theorem biplane_order_fourteen :
    ∃ D : Finset (Finset (Fin 121)), IsBiplane 16 D := by
  sorry

/-- The complete design of all $3$-subsets of a $4$-set is the biplane of order $1$. -/
@[category test, AMS 5]
theorem biplane_order_one :
    IsBiplane 3 ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  decide

set_option maxRecDepth 10000 in
/-- The complements of the lines of the Fano plane form the biplane of order $2$. -/
@[category test, AMS 5]
theorem biplane_order_two :
    IsBiplane 4 ({{2, 4, 5, 6}, {0, 3, 5, 6}, {0, 1, 4, 6}, {0, 1, 2, 5}, {1, 2, 3, 6},
      {0, 2, 3, 4}, {1, 3, 4, 5}} : Finset (Finset (Fin 7))) := by
  decide

set_option maxRecDepth 10000 in
/-- The Fano plane itself is not a biplane, since two points lie on exactly one line. -/
@[category test, AMS 5]
theorem fano_not_biplane :
    ¬ IsBiplane 3 ({{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1},
      {6, 0, 2}} : Finset (Finset (Fin 7))) := by
  decide

/-- The empty design on no points is not a biplane of positive order. -/
@[category test, AMS 5]
theorem empty_not_biplane (k : ℕ) :
    ¬ IsBiplane (v := 0) k ∅ := by
  intro h
  exact (Nat.lt_irrefl 0) h.1

end Biplanes
