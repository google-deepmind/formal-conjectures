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
# Zero-sum free subset sums and Olson constants

A finite subset $A$ of an abelian group is *zero-sum free* if no nonempty subset of $A$ sums to
zero. The Olson constant $\mathrm{Ol}(G)$ of a finite abelian group $G$ is the least $k$ such that
every $k$-element subset of $G$ contains a nonempty zero-sum subset.

Erdős conjectured that every subset of a finite abelian group $G$ with at least $\sqrt{2|G|}$
elements contains a nonempty zero-sum subset. Subocz conjectured in 2000 that cyclic groups
maximize the Olson constant among finite abelian groups of the same order. Han, Liu and Zhong prove
both statements for all sufficiently large orders, and determine $\mathrm{Ol}(C_n)$ exactly for all
sufficiently large $n$. They also show that, for large $n$ in the exceptional set $\mathcal{E}$,
noncyclic groups of order $n$ have strictly smaller Olson constant than the cyclic group. Both
conjectures remain open for general orders.

*Reference:* [arxiv/2612.03591](https://arxiv.org/abs/2612.03591)
**Zero-Sum Free Subset Sums and Olson Constants**
by *Dongchun Han, Chao Liu and Qinghai Zhong*
-/

@[expose] public section

namespace Arxiv.«2612.03591»

/-- A finite subset `A` of an abelian group is zero-sum free if no nonempty subset of `A` has
sum zero. -/
def IsZeroSumFree {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∑ x ∈ S, x ≠ 0

/-- The Olson constant of an abelian group `G`: the least `k` such that every `k`-element subset
of `G` contains a nonempty zero-sum subset. -/
noncomputable def olsonConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A}

/-- The set $\mathcal{E} = \{25 s (s + 1) / 2 : s \ge 1, s \equiv 1, 2 \pmod{4}\}$ of exceptional
orders. -/
def exceptionalOrders : Set ℕ :=
  {m | ∃ s : ℕ, 1 ≤ s ∧ (s % 4 = 1 ∨ s % 4 = 2) ∧ m = 25 * (s * (s + 1) / 2)}

/--
Erdős conjectured that every subset of a finite abelian group $G$ with at least $\sqrt{2|G|}$
elements contains a nonempty zero-sum subset.
-/
@[category research open, AMS 5 11]
theorem erdos_olson_threshold :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A := by
  sorry

/--
Subocz's conjecture: among finite abelian groups of the same order, the cyclic group has the
largest Olson constant.
-/
@[category research open, AMS 5 11 20]
theorem subocz_conjecture :
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  sorry

/-- The threshold $k_0 = \lceil \sqrt{2n}\rceil$. -/
noncomputable def threshold (n : ℕ) : ℕ :=
  ⌈Real.sqrt (2 * n)⌉₊

end Arxiv.«2612.03591»
