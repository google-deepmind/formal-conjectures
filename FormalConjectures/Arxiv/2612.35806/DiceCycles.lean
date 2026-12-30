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
# Long cycles of non-transitive dice

Vadim Genkin,
*Long non-transitive cycles of dice*.

*References:*
- [arXiv:2612.35806v1, Conjecture 11.2](https://arxiv.org/pdf/2612.35806v1#page=19)
-/

@[expose] public section

namespace Arxiv.«2612.35806»

/-- A die is represented by the multiplicities of its face values in increasing
order. Each ordered pair of faces contributes with its full multiplicity. -/
def wins {n : ℕ} (X Y : Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, if j < i then X i * Y j else 0

@[category test, AMS 5]
theorem three_faces : wins ![0, 2, 1] ![1, 2, 0] = 5 := by decide +kernel

/-- A permutation of the selected dice specifies a collection of disjoint cycles. -/
def Packing {n : ℕ} (S : Finset (Fin n → ℕ)) (σ : Equiv.Perm S) : Prop :=
  (∀ X ∈ S, ∑ i, X i = n) ∧ ∀ X : S, wins X.val (σ X).val = n ^ 2 / 2 + 1

/--
Conjecture 11.2. Every packing can be matched in size by a single cycle,
possibly on different dice. The reverse inequality follows since a single
cycle is itself a packing.
-/
@[category research open, AMS 5]
theorem single_cycle (n : ℕ) (hn : 7 ≤ n) :
    ∀ (S : Finset (Fin n → ℕ)) (σ : Equiv.Perm S), Packing S σ →
      ∃ (T : Finset (Fin n → ℕ)) (τ : Equiv.Perm T), Packing T τ ∧ S.card ≤ T.card ∧
        ∀ X Y : T, ∃ k : ℕ, τ^[k] X = Y := by
  sorry

end Arxiv.«2612.35806»
