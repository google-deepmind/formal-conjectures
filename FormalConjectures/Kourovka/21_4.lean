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
# Conjecture 21.4

by M. Anagnostopoulou-Merkouri, T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.4.

- [AB24] M. Anagnostopoulou-Merkouri and T. C. Burness, *On the regularity number of a finite
  group and other base-related invariants*, J. Lond. Math. Soc. (2), 110, no. 6 (2024),
  Paper No. e70035, [arXiv:2405.15300](https://arxiv.org/abs/2405.15300).

See also Problem 17.41(b) of the notebook, which is the case $H_1 = \cdots = H_5$.
-/

@[expose] public section

namespace Kourovka.«21.4»

/--
Let $G$ be a finite group with trivial solvable radical and let $H_{1},\ldots,H_{5}$ be solvable
subgroups of $G$. Then do there always exist elements $x_{i}\in G$ such that
$\bigcap_{i}H_{i}^{x_{i}}=1$? Cf. 17.41(b).

The solvable radical of $G$ is its largest solvable normal subgroup. It is trivial exactly when
$G$ has no nontrivial solvable normal subgroup. The subgroups $H_1, \ldots, H_5$ need not be
distinct. The statement writes the conjugate of $H_i$ by $x_i$ as the image of $H_i$ under the
inner automorphism $h \mapsto x_i h x_i^{-1}$; the other convention gives an equivalent
statement, with $x_i^{-1}$ in place of $x_i$.

This is Conjecture 1(iii) of [AB24].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_4 :
    ∀ (G : Type) (_ : Group G), Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ H : Fin 5 → Subgroup G, (∀ i, Group.IsSolvable (H i)) →
        ∃ x : Fin 5 → G, (⨅ i, (H i).map (MulAut.conj (x i)).toMonoidHom) = ⊥ := by
  sorry

end Kourovka.«21.4»
