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
# Conjecture 15.94

by J. Howie

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.94.
- [How02] J. Howie, *A proof of the Scott–Wiegold conjecture on free products of cyclic groups*,
  J. Pure Appl. Algebra 173, no. 2 (2002), 167–176.
  [doi:10.1016/S0022-4049(02)00042-7](https://doi.org/10.1016/S0022-4049(02)00042-7)
- [How10] J. Howie, *Can Dehn surgery yield three connected summands?*,
  [arXiv:0908.2697](https://arxiv.org/abs/0908.2697), Groups Geom. Dyn. 4 (2010), 785–797.
-/

@[expose] public section

namespace Kourovka.«15.94»

/--
The *weight* of a group $G$ is the minimum number of generators of $G$ as a normal subgroup of
itself. It is `⊤` if no finite set has normal closure $G$.
-/
noncomputable def weight (G : Type*) [Group G] : ℕ∞ :=
  ⨅ (S : Set G) (_ : Subgroup.normalClosure S = ⊤), S.encard

/-- A group has weight $0$ if and only if it is trivial. -/
@[category test, AMS 20]
theorem weight_eq_zero_iff (G : Type*) [Group G] : weight G = 0 ↔ Subsingleton G := by
  simp only [weight, ENat.iInf_eq_zero, Set.encard_eq_zero]
  simp [Subgroup.normalClosure_empty, ← Subgroup.subsingleton_iff, subsingleton_iff_bot_eq_top]

/--
Let $G = G_1 * \cdots * G_n$ be a free product of $n$ nontrivial groups.

a) Is it true that the weight $w$ of $G$ is at least $n/2$?

The Lean statement is $n \le 2w$, which avoids division.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94a :
    ∀ (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Nontrivial (G i)],
      n ≤ 2 * weight (Monoid.CoprodI G) := by
  sorry

/--
Let $G = G_1 * \cdots * G_n$ be a free product of $n$ nontrivial groups.

b) Is it true that the weight of $G$ is at least $n/2$ if the $G_i$ are cyclic?

The case $n = 3$ is known, see `kourovka_15_94b.variants.three`. It implies the case $n = 4$,
because the weight of a group is at least the weight of each of its quotients.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94b :
    ∀ (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Nontrivial (G i)] [∀ i, IsCyclic (G i)],
      n ≤ 2 * weight (Monoid.CoprodI G) := by
  sorry

/--
Let $G = G_1 * G_2 * G_3$ be a free product of three nontrivial groups.

c) Is it true that the weight of $G$ is at least $3/2$ (without assuming the $G_i$ cyclic)?

The weight is an integer or infinite, so this asks whether $G$ is never the normal closure of a
single element. The answer is yes if none of the $G_i$ is perfect [How02, Corollary 5.1]. A positive
answer in general would imply that Dehn surgery on a knot in $S^3$ never gives a connected sum of
three nontrivial manifolds [How10].
-/
@[category research open, question, AMS 20]
theorem kourovka_15_94c :
    ∀ (G : Fin 3 → Type) [∀ i, Group (G i)] [∀ i, Nontrivial (G i)],
      2 ≤ weight (Monoid.CoprodI G) := by
  sorry

/--
A free product of three nontrivial cyclic groups is not the normal closure of a single element.

This is the Scott–Wiegold conjecture, proved by Howie [How02, Corollary 4.2]. Problem 5.53 in the
Archive states the equivalent case of three cyclic groups of distinct prime orders.
-/
@[category research solved, AMS 20]
theorem kourovka_15_94b.variants.three :
    ∀ (G : Fin 3 → Type) [∀ i, Group (G i)] [∀ i, Nontrivial (G i)] [∀ i, IsCyclic (G i)],
      2 ≤ weight (Monoid.CoprodI G) := by
  sorry

end Kourovka.«15.94»
