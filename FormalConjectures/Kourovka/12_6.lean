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
# Problem 12.6

by G. Busetto

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.6.
-/

@[expose] public section

namespace Kourovka.«12.6»

open scoped Pointwise

/--
Let $G$ be a finitely generated group and let $H$ be a $p$-subgroup of $G$ that contains no
non-trivial normal subgroup of $G$ and satisfies $HX = XH$ for every subgroup $X$ of $G$.
Is $G / C_G(H^G)$ a $p$-group, where $H^G$ is the normal closure of $H$?

The products $HX$ and $XH$ are products of subsets of $G$.

The answer is negative. Nilradical's pinned declaration
$\texttt{K126.busetto\_negative}$ gives a finitely generated group with a core-free permutable
$7$-subgroup whose normal-closure centralizer quotient is not a $7$-group. [Counterexample and
verification record](https://nilradical.ai/results/kourovka-12-6/). The statement is recorded here
in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_12_6 :
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Group.FG G →
        ∀ H : Subgroup G, IsPGroup p H →
          (∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥) →
          (∀ X : Subgroup G, (H : Set G) * (X : Set G) = (X : Set G) * (H : Set G)) →
          IsPGroup p
            (G ⧸ Subgroup.centralizer (Subgroup.normalClosure (H : Set G) : Set G)) ) := by
  sorry

/-- The trivial subgroup permutes with every subgroup. -/
@[category test, AMS 20]
theorem bot_permutes {G : Type*} [Group G] (X : Subgroup G) :
    ((⊥ : Subgroup G) : Set G) * (X : Set G) = (X : Set G) * ((⊥ : Subgroup G) : Set G) := by
  simp

end Kourovka.«12.6»
