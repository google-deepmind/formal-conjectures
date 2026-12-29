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
# Conjecture 12.88

by V. I. Trofimov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.88.
- [Wi17] G. A. Willis, [*The scale function and lattices*](https://arxiv.org/abs/1602.04417),
  Proc. Amer. Math. Soc. 145 (2017), no. 7, 3185–3190.
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«12.88»

/--
An undirected graph is called a locally finite Cayley graph of a group $G$ if its vertex set can be
identified with the set of elements of $G$ in such a way that, for some finite generating set
$X=X^{-1}$ of $G$ not containing $1$, two vertices $g$ and $h$ are adjacent if and only if
$g^{-1}h\in X$. Do there exist two finitely generated groups with the same locally finite Cayley
graph, one of which is periodic and the other is not periodic?

The two groups $G$ and $H$ have the same Cayley graph for the generating sets $X$ and $Y$ if there
is a bijection $e:G\to H$ that preserves adjacency in both directions.

The answer is negative. This follows from Proposition 2.7 of [Wi17], although that paper does not
mention the problem and version 52 of the Notebook still lists it as open. The automorphism group
$A$ of the common Cayley graph, with the topology of pointwise convergence, is a totally
disconnected, locally compact group. Both $G$ and $H$ act on the graph by left multiplication,
simply transitively on the vertices, so both embed in $A$ as cocompact lattices. If $G$ is periodic,
then by the proposition every element of $A$ generates a subgroup with compact closure. For an
element of the discrete subgroup $H$ this subgroup is finite, so $H$ is periodic too.
-/
@[category research solved, question, AMS 20]
theorem kourovka_12_88 :
    ¬ ∃ (G H : Type) (_ : Group G) (_ : Group H) (X : Set G) (Y : Set H) (e : G ≃ H),
      (X.Finite ∧ X⁻¹ = X ∧ 1 ∉ X ∧ Subgroup.closure X = ⊤) ∧
      (Y.Finite ∧ Y⁻¹ = Y ∧ 1 ∉ Y ∧ Subgroup.closure Y = ⊤) ∧
      (∀ g h : G, g⁻¹ * h ∈ X ↔ (e g)⁻¹ * e h ∈ Y) ∧
      (∀ g : G, IsOfFinOrder g) ∧ ¬ ∀ h : H, IsOfFinOrder h := by
  sorry

end Kourovka.«12.88»
