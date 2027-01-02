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
# Problem 9.39

by P. M. Neumann

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.39.
-/

@[expose] public section

namespace Kourovka.«9.39»

open scoped Pointwise Cardinal

/-- The cardinality of the set of orbits of a permutation group $G$ on the power set of
$\mathbb{N}$. -/
noncomputable def powerSetOrbitCount (G : Subgroup (Equiv.Perm ℕ)) : Cardinal.{0} :=
  Cardinal.mk (MulAction.orbitRel.Quotient G (Set ℕ))

/--
Let $\Omega$ be a countable set and $m$ a cardinal number such that
$\aleph_0 \le m \le 2^{\aleph_0}$. Does there exist, for every such $m$, a permutation group
$G$ on $\Omega$ that has exactly $m$ orbits on the power set $\mathcal{P}(\Omega)$?

We take $\Omega = \mathbb{N}$, since a finite set has only finitely many subsets. The statement
is interpreted in ZFC. The answer is affirmative under Martin's axiom
(S. Shelah, S. Thomas, 1988).
-/
@[category research open, question, AMS 3 20]
theorem kourovka_9_39 :
    ∀ m : Cardinal.{0}, Cardinal.aleph0 ≤ m → m ≤ Cardinal.continuum →
      ∃ G : Subgroup (Equiv.Perm ℕ), powerSetOrbitCount G = m := by
  sorry

/-- The orbit of the empty set consists only of the empty set. -/
@[category test, AMS 20]
theorem smul_empty_eq_empty (G : Subgroup (Equiv.Perm ℕ)) (g : G) :
    g • (∅ : Set ℕ) = ∅ := by
  simp

end Kourovka.«9.39»
