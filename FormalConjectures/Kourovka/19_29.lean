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
# Problem 19.29

by A. L. Fel'shtyn and E. V. Troitsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.29.
-/

@[expose] public section

namespace Kourovka.«19.29»

/-- An automorphism of $G$ is *inner* if it is conjugation by some element of $G$. -/
def IsInner {G : Type} [Group G] (φ : MulAut G) : Prop :=
  φ ∈ (MulAut.conj : G →* MulAut G).range

/-- An automorphism $\psi$ lies in the outer automorphism class $\Phi$ represented by $\varphi$
if $\varphi^{-1} \psi$ is inner, i.e. $\psi \in \Phi \in \mathrm{Out}\, G$. -/
def InOuterClass {G : Type} [Group G] (φ ψ : MulAut G) : Prop :=
  IsInner (φ⁻¹ * ψ)

/-- Two automorphisms $\varphi, \psi$ are *isogradient* if $\varphi = \hat g^{-1} \psi \hat g$
for some inner automorphism $\hat g$. -/
def IsIsogradient {G : Type} [Group G] (φ ψ : MulAut G) : Prop :=
  ∃ g : G, φ = (MulAut.conj g)⁻¹ * ψ * MulAut.conj g

/-- The number $S(\Phi)$ of isogradiency classes in the outer automorphism class $\Phi$
represented by $\varphi$ is finite if finitely many members of $\Phi$ meet every isogradiency
class in $\Phi$. -/
def IsogradientClassesFinite {G : Type} [Group G] (φ : MulAut G) : Prop :=
  ∃ s : Finset (MulAut G), (∀ ψ ∈ s, InOuterClass φ ψ) ∧
    ∀ ψ : MulAut G, InOuterClass φ ψ → ∃ ρ ∈ s, IsIsogradient ψ ρ

/--
Let $\Phi \in \mathrm{Out}\, G = \mathrm{Aut}\, G / \mathrm{Inn}\, G$. Two automorphisms
$\varphi, \psi \in \Phi$ are said to be isogradient if $\varphi = \hat g^{-1} \psi \hat g$ for
some inner automorphism $\hat g$. The number of isogradiency classes in $\Phi$ is denoted by
$S(\Phi)$.

Conjecture: If a finitely generated residually finite group $G$ has an outer automorphism $\Phi$
such that $S(\Phi)$ is finite, then $G$ has a soluble subgroup of finite index.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_29 :
    ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
      (∃ φ : MulAut G, IsogradientClassesFinite φ) →
      ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H := by
  sorry

end Kourovka.«19.29»
