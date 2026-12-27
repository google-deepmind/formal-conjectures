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
# Kourovka Notebook Problem 21.5(c)

by A. O. Asar

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.5(c).
-/

@[expose] public section

namespace Kourovka.«21.5c»

/-- An automorphism $\varphi$ of a group $G$ is *locally inner* if for every finite subset
$A \subseteq G$ there exists $g \in G$ such that $\varphi(a) = g^{-1} a g$ for all
$a \in A$. -/
def IsLocallyInner {G : Type} [Group G] (φ : G ≃* G) : Prop :=
  ∀ A : Finset G, ∃ g : G, ∀ a ∈ A, φ a = g⁻¹ * a * g

/-- Two subgroups $X, Y$ of a group $G$ are *locally conjugate* in $G$ if there exists a
locally inner automorphism $\varphi$ of $G$ such that $\varphi(X) = Y$. -/
def AreLocallyConjugate {G : Type} [Group G] (X Y : Subgroup G) : Prop :=
  ∃ φ : G ≃* G, IsLocallyInner φ ∧ X.map φ.toMonoidHom = Y

/--
Let $p$ be a prime. Let $G$ be a transitive subgroup of the group of finitary permutations
$\mathrm{FSym}(\Omega)$ of a set $\Omega$. Are any two transitive Sylow $p$-subgroups of $G$
locally conjugate in $G$?

Parts (a) and (b) of Problem 21.5 were answered affirmatively in 2026; part (c) remains open.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_5c :
    ∀ (p : ℕ), p.Prime → ∀ (Ω : Type) (G : Subgroup (finitaryPerm Ω)),
      IsTransitiveOn G →
      ∀ (S₁ S₂ : Sylow p G),
        IsTransitiveOn (S₁.toSubgroup.map G.subtype) →
        IsTransitiveOn (S₂.toSubgroup.map G.subtype) →
        AreLocallyConjugate S₁.toSubgroup S₂.toSubgroup := by
  sorry

end Kourovka.«21.5c»
