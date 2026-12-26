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
# Problem 19.28

by A. L. Fel'shtyn and E. V. Troitsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.28.
-/

@[expose] public section

namespace Kourovka.«19.28»

/-- Elements $x, y \in G$ are *$\varphi$-conjugate* if $x = z^{-1} y \varphi(z)$ for some
$z \in G$. -/
def IsTwistedConjugate {G : Type} [Group G] (φ : MulAut G) (x y : G) : Prop :=
  ∃ z : G, x = z⁻¹ * y * φ z

/-- The Reidemeister number $R(\varphi)$ is finite if there is a finite set of elements of $G$
meeting every $\varphi$-conjugacy class. -/
def ReidemeisterFinite {G : Type} [Group G] (φ : MulAut G) : Prop :=
  ∃ s : Finset G, ∀ x : G, ∃ y ∈ s, IsTwistedConjugate φ x y

/--
Let $G$ be a group, and $\varphi$ an automorphism of $G$. Elements $x, y \in G$ are said to be
$\varphi$-conjugate if $x = z^{-1} y \varphi(z)$ for some $z \in G$. The $\varphi$-conjugacy is
an equivalence relation; the number of $\varphi$-conjugacy classes is denoted by $R(\varphi)$.

Conjecture: If a finitely generated residually finite group $G$ has an automorphism $\varphi$
such that $R(\varphi)$ is finite, then $G$ has a soluble subgroup of finite index.

The conjecture is proved if $\varphi$ has prime order (E. Jabara, 2008). If $G$ is infinitely
generated, then $G$ does not have to be almost solvable (K. Dekimpe, D. Gonçalves, 2014), but if
it is of finite upper rank, then it has to be almost solvable (E. Troitsky, 2025).
-/
@[category research open, question, AMS 20]
theorem kourovka_19_28 :
    ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
      (∃ φ : MulAut G, ReidemeisterFinite φ) →
      ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H := by
  sorry

end Kourovka.«19.28»
