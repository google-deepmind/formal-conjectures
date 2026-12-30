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
# Conjecture 11.45

by P. J. Cameron, C. E. Praeger

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.45.
-/

@[expose] public section

namespace Kourovka.«11.45»

/--
A $t$-$(v,k,\lambda)$ design ${\mathscr{D}}=(X,{\mathscr{B}})$ contains a set $X$ of $v$ points and
a set ${\mathscr{B}}$ of $k$-element subsets of $X$ called blocks such that each $t$-element subset
of $X$ is contained in $\lambda$ blocks. Prove that there are no nontrivial block-transitive
$6$-designs. (We have shown that there are no nontrivial block-transitive 8-designs and there are
certainly some block-transitive, even flag-transitive, 5-designs.)

Comment of 2009: In (Finite Geometry and Combinatorics (Deinze 1992), Cambridge Univ. Press, 1993,
103–119) we showed that a block-transitive group $G$ on a nontrivial 6-design is either an affine
group $AGL(d,2)$ or is between $PSL(2,q)$ and $P\Gamma L(2,q)$; in (M. Huber, J. Combin. Theory Ser.
A, 117, no. 2 (2010), 196–203) it is shown that for the case $\lambda=1$ the group $G$ may only be
$P\Gamma L(2,p^{e})$, where $p$ is $2$ or $3$ and $e$ is an odd prime power. Comment of 2013: In the
case $\lambda=1$ there are no block-transitive $7$-designs (M. Huber, Discrete Math. Theor. Comput.
Sci., 12, no. 1 (2010), 123–132). Comment of 2021: There are no nontrivial $6$-designs with
$k\leqslant 10^{4}$ in the case where the automorphism group is almost simple (Q. Tan, W. Liu, J.
Chen, Algebra Colloq., 21, no. 2 (2014), 231–234).

A design is block-transitive if the permutations of $X$ that preserve the set of blocks act
transitively on the blocks. The trivial cases are excluded: there is at least one block, $k\geqslant
6$, and some $k$-element subset of $X$ is not a block. In the statement $X$ is `Fin v`, the set of
blocks is `B`, and $\lambda$ is `l`.
-/
@[category research open, AMS 5 20]
theorem kourovka_11_45 :
    ∀ (v k l : ℕ) (B : Finset (Finset (Fin v))),
      6 ≤ k → B.Nonempty → B ⊂ Finset.powersetCard k Finset.univ →
        (∀ T : Finset (Fin v), T.card = 6 → (B.filter (T ⊆ ·)).card = l) →
          ¬ ∀ b ∈ B, ∀ c ∈ B, ∃ g : Equiv.Perm (Fin v),
            (∀ d ∈ B, d.map g.toEmbedding ∈ B) ∧ b.map g.toEmbedding = c := by
  sorry

end Kourovka.«11.45»
