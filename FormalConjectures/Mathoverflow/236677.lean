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
# Mathoverflow 236677: Self-complementary $(2n, 8n-4, 4n-2, n, 2n-2)$ block designs

For which odd integers $n \geq 3$ does there exist a self-complementary
$(2n, 8n-4, 4n-2, n, 2n-2)$ balanced incomplete block design? Here a design is
self-complementary if the complement of each block is again a block. Such designs exist for
$n = 3$ (all $3$-subsets of a $6$-set), and a comment on the thread notes that they exist for
$n = 5, 7, 9$. The question is formalized as the conjecture that such a design exists for every
odd $n \geq 3$.

*References:*
- [mathoverflow/236677](https://mathoverflow.net/questions/236677)
-/

@[expose] public section

namespace Mathoverflow236677

/-- The blocks `B` form a $(v, b, r, k, \lambda)$ balanced incomplete block design on the point
set `V`: there are $v$ points and $b$ blocks, every block has $k$ points, every point lies in
$r$ blocks, and every two distinct points lie together in exactly $\lambda$ blocks. -/
def IsBIBD {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V))
    (v b r k l : ℕ) : Prop :=
  Fintype.card V = v ∧ B.card = b ∧ (∀ x : V, (B.filter fun blk ↦ x ∈ blk).card = r) ∧
    (∀ blk ∈ B, blk.card = k) ∧
    ∀ x y : V, x ≠ y → (B.filter fun blk ↦ x ∈ blk ∧ y ∈ blk).card = l

/-- A design is self-complementary if the complement of each of its blocks is again a block. -/
def IsSelfComplementary {V : Type*} [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    Prop :=
  ∀ blk ∈ B, blkᶜ ∈ B

/-- Does a self-complementary $(2n, 8n-4, 4n-2, n, 2n-2)$ balanced incomplete block design
exist for every odd integer $n \geq 3$? -/
@[category research open, question, AMS 5]
theorem mathoverflow_236677 :
    ∀ n : ℕ, Odd n → 3 ≤ n →
      ∃ B : Finset (Finset (Fin (2 * n))),
        IsBIBD B (2 * n) (8 * n - 4) (4 * n - 2) n (2 * n - 2) ∧ IsSelfComplementary B := by
  sorry

end Mathoverflow236677
