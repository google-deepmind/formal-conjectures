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

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section

/-!
# Finitary permutations

The group $\mathrm{FSym}(\Omega)$ of permutations of a set $\Omega$ that move only finitely many
elements, and transitivity of its subgroups.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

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

/-- A subgroup $H$ of $\mathrm{FSym}(\Omega)$ acts transitively on $\Omega$ if for every
$x, y \in \Omega$ there exists $h \in H$ with $h(x) = y$. -/
def IsTransitiveOn {Ω : Type} (H : Subgroup (finitaryPerm Ω)) : Prop :=
  ∀ x y : Ω, ∃ h : H, h.1.1 x = y
