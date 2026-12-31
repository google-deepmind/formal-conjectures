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
# Conjecture 14.75

by L. Pyber

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.75. Problem 6.18 in
  the Archive of solved problems asks the same without finiteness, for any non-cyclic free group.
- [DPSS03] J. D. Dixon, L. Pyber, Á. Seress and A. Shalev, *Residual properties of free groups and
  probabilistic methods*, J. reine angew. Math. 556 (2003), 159–172.
  [doi:10.1515/crll.2003.019](https://doi.org/10.1515/crll.2003.019),
  [preprint](https://people.math.carleton.ca/~jdixon/Residual.pdf)
- [Pri73] S. J. Pride, *Residual properties of free groups. III*, Math. Z. 132 (1973), 245–248.
  [doi:10.1007/BF01213869](https://doi.org/10.1007/BF01213869)
-/

@[expose] public section

namespace Kourovka.«14.75»

/--
Suppose that $\mathfrak{G}=\{G_1,G_2,\dots\}$ is a family of finite 2-generated groups which
generates the variety of all groups. Is it true that a free group of rank 2 is residually in
$\mathfrak{G}$?

The family generates the variety of all groups if and only if no non-trivial word is a law in every
$G_i$. The free group $F_2$ is residually in $\mathfrak{G}$ if every $g \neq 1$ in $F_2$ has a
non-trivial image under a surjective homomorphism from $F_2$ to some $G_i$. The same question is
[DPSS03, Problem 9].
-/
@[category research open, question, AMS 20]
theorem kourovka_14_75 :
    ∀ (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, ∃ a b : G i, Subgroup.closure {a, b} = ⊤) →
      (∀ w : FreeGroup ℕ, (∀ i, Group.IsLaw w (G i)) → w = 1) →
      ∀ g : FreeGroup (Fin 2), g ≠ 1 →
        ∃ i, ∃ f : FreeGroup (Fin 2) →* G i, Function.Surjective f ∧ f g ≠ 1 := by
  sorry

/-- The answer is no if the groups may be infinite. Pride [Pri73] showed that, for $n > 1$, the
group $\langle a, b \mid [a, b]^n \rangle$ generates the variety of all groups, but $[u, v]^n = 1$
for every two elements $u, v$ that generate it. -/
@[category research solved, question, AMS 20]
theorem kourovka_14_75.variants.infinite :
    ¬ ∀ (G : ℕ → Type) [∀ i, Group (G i)],
      (∀ i, ∃ a b : G i, Subgroup.closure {a, b} = ⊤) →
      (∀ w : FreeGroup ℕ, (∀ i, Group.IsLaw w (G i)) → w = 1) →
      ∀ g : FreeGroup (Fin 2), g ≠ 1 →
        ∃ i, ∃ f : FreeGroup (Fin 2) →* G i, Function.Surjective f ∧ f g ≠ 1 := by
  sorry

/-- The answer is yes for every infinite set of pairwise non-isomorphic non-abelian finite simple
groups. Weigel proved this and so answered a question of Magnus; see [DPSS03, Theorem 2].

A family of finite groups contains infinitely many groups up to isomorphism if and only if their
orders are unbounded. The other two hypotheses of `kourovka_14_75` hold automatically: every finite
simple group is 2-generated, and no non-trivial word is a law in all of these groups. -/
@[category research solved, AMS 20]
theorem kourovka_14_75.variants.simple (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, IsSimpleGroup (G i)] (hG : ∀ i, ¬ IsMulCommutative (G i))
    (hcard : ∀ n, ∃ i, n < Nat.card (G i)) (g : FreeGroup (Fin 2)) (hg : g ≠ 1) :
    ∃ i, ∃ f : FreeGroup (Fin 2) →* G i, Function.Surjective f ∧ f g ≠ 1 := by
  sorry

end Kourovka.«14.75»
