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
# Kourovka Notebook Problem 21.6

by A. O. Asar

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.6.
-/

@[expose] public section

namespace Kourovka.«21.6»

/-- The group $\mathrm{FSym}(\Omega)$ of finitary permutations of a set $\Omega$,
consisting of permutations that move only finitely many elements. -/
def finitaryPerm (Ω : Type) : Subgroup (Equiv.Perm Ω) where
  carrier := {σ | {x : Ω | σ x ≠ x}.Finite}
  mul_mem' {σ τ} hσ hτ := (hσ.union hτ).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp [Equiv.Perm.mul_apply, h.2, h.1])
  one_mem' := by simp
  inv_mem' {σ} hσ := hσ.subset fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro h
    exact hx (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)

/-- A subgroup $H$ of $\mathrm{FSym}(\Omega)$ acts transitively on $\Omega$. -/
def IsTransitiveOn {Ω : Type} (H : Subgroup (finitaryPerm Ω)) : Prop :=
  ∀ x y : Ω, ∃ h : H, h.1.1 x = y

/-- A subset $B \subseteq \Omega$ is a *block* (of imprimitivity) for $H \le \mathrm{FSym}(\Omega)$
if for every $h \in H$, either $h(B) = B$ or $h(B) \cap B = \emptyset$. -/
def IsBlock {Ω : Type} (H : Subgroup (finitaryPerm Ω)) (B : Set Ω) : Prop :=
  ∀ h : H, (h.1.1 '' B = B) ∨ Disjoint (h.1.1 '' B) B

/-- A transitive subgroup $H \le \mathrm{FSym}(\Omega)$ is *totally imprimitive* if every
finite subset of $\Omega$ is contained in a finite block for $H$. -/
def IsTotallyImprimitive {Ω : Type} (H : Subgroup (finitaryPerm Ω)) : Prop :=
  IsTransitiveOn H ∧
  ∀ F : Finset Ω, ∃ B : Finset Ω, (F : Set Ω) ⊆ (B : Set Ω) ∧ IsBlock H (B : Set Ω)

/-- A subgroup $H \le \mathrm{FSym}(\Omega)$ has the *cyclic-block property* if $H$ is totally
imprimitive and in the cycle decomposition of every element $h \in H$, the support of every
cycle of $h$ is a block for $H$. -/
def HasCyclicBlockProperty {Ω : Type} (H : Subgroup (finitaryPerm Ω)) : Prop :=
  IsTotallyImprimitive H ∧
  ∀ (h : H) (x : Ω), IsBlock H {y : Ω | ∃ k : ℤ, (h.1.1 ^ k) x = y}

/--
Let $p$ be a prime. A totally imprimitive $p$-group $H$ of finitary permutations is said to
have the cyclic-block property if in the cycle decomposition of every element the support of
every cycle is a block for $H$. Let $G$ be a transitive subgroup of the group of finitary
permutations $\mathrm{FSym}(\Omega)$ of a set $\Omega$. Does every transitive Sylow
$p$-subgroup of $G$ contain a transitive subgroup which has the cyclic-block property?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_6 :
    ∀ (p : ℕ), p.Prime → ∀ (Ω : Type) (G : Subgroup (finitaryPerm Ω)),
      IsTransitiveOn G →
      ∀ (S : Sylow p G),
        IsTransitiveOn (S.toSubgroup.map G.subtype) →
        ∃ H : Subgroup (finitaryPerm Ω),
          H ≤ S.toSubgroup.map G.subtype ∧
          IsTransitiveOn H ∧
          HasCyclicBlockProperty H := by
  sorry

end Kourovka.«21.6»
