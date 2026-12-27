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
# Conjecture 21.56

by İ. Ş. Güloğlu

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.56.
-/

@[expose] public section

namespace Kourovka.«21.56»

/--
A composition series of a finite group $X$, given as a chain
$\bot = H_0 < H_1 < \cdots < H_n = \top$ in which each $H_i$ is normal in $H_{i+1}$ with simple
quotient. Its length $n$ is the composition length $\ell(X)$.
-/
def IsCompositionSeries {X : Type*} [Group X] {n : ℕ} (H : Fin (n + 1) → Subgroup X) : Prop :=
  H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, H i.castSucc < H i.succ ∧
      ∃ _ : ((H i.castSucc).subgroupOf (H i.succ)).Normal,
          IsSimpleGroup ((H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))

/-- The composition length $\ell(X)$ of a finite group $X$. -/
noncomputable def compositionLength (X : Type*) [Group X] : ℕ :=
  sInf {n : ℕ | ∃ H : Fin (n + 1) → Subgroup X, IsCompositionSeries H}

/-- A subgroup $H$ of $G$ is invariant under the action of $A$ if $a \cdot h \in H$ for all
$a \in A$ and $h \in H$. -/
def IsInvariant {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]
    (H : Subgroup G) : Prop :=
  ∀ a : A, ∀ h ∈ H, a • h ∈ H

/--
$A$ acts trivially on the factor $K / H$ if $a \cdot g \in gH$ for all $a \in A$ and $g \in K$.
-/
def ActsTriviallyOnFactor {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]
    (H K : Subgroup G) : Prop :=
  ∀ a : A, ∀ g ∈ K, (a • g) * g⁻¹ ∈ H

/--
An $A$-composition series of $G$: a chain $\bot = H_0 < H_1 < \cdots < H_n = \top$ of
$A$-invariant subgroups in which each $H_i$ is normal in $H_{i+1}$ and no $A$-invariant subgroup
lies strictly between $H_i$ and $H_{i+1}$.
-/
def IsACompositionSeries {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G] {n : ℕ}
    (H : Fin (n + 1) → Subgroup G) : Prop :=
  H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, IsInvariant (A := A) (H i.castSucc) ∧ IsInvariant (A := A) (H i.succ) ∧
      H i.castSucc < H i.succ ∧
        ((H i.castSucc).subgroupOf (H i.succ)).Normal ∧
          ∀ L : Subgroup G, IsInvariant (A := A) L → H i.castSucc ≤ L → L ≤ H i.succ →
            L = H i.castSucc ∨ L = H i.succ

/--
The fixing size $c(G, A)$: the number of factors of an $A$-composition series of $G$ on which
$A$ acts trivially. By the Jordan–Hölder theorem for groups with operators this number does not
depend on the chosen series.
-/
noncomputable def fixingSize (A G : Type*) [Group A] [Group G] [MulDistribMulAction A G] : ℕ :=
  sInf {c : ℕ | ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
    IsACompositionSeries (A := A) H ∧
    {i : Fin n | ActsTriviallyOnFactor (A := A) (H i.castSucc) (H i.succ)}.ncard = c}

/--
Let $\ell(X)$ denote the composition length of a finite group $X$. Let $A$ be a finite nilpotent
group acting by automorphisms on a finite soluble group $G$. Let $c(G, A)$ be the number of
trivial $A$-modules in a given $A$-composition series of $G$. (Note that
$c(G, A) = \ell(C_G(A))$ if $(|A|, |G|) = 1$.)

Conjecture: there are absolute constants $C_1$ and $C_2$ such that the Fitting height of $G$ is
at most $C_1 \ell(A) + C_2 c(G, A)$.
-/
@[category research open, AMS 20]
theorem kourovka_21_56 :
    ∃ C₁ C₂ : ℕ, ∀ (A G : Type) (_ : Group A) (_ : Group G),
      Finite A → Finite G → Group.IsNilpotent A → Group.IsSolvable G →
        ∀ _ : MulDistribMulAction A G,
          fittingHeight G ≤ C₁ * compositionLength A + C₂ * fixingSize A G := by
  sorry

/-- The Fitting subgroup of a nilpotent group is the whole group. -/
@[category test, AMS 20]
theorem fittingSubgroup_eq_top_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    fittingSubgroup G = ⊤ := by
  apply top_unique
  exact le_sSup ⟨Subgroup.normal_top,
    Group.nilpotent_of_mulEquiv Subgroup.topEquiv.symm⟩

end Kourovka.«21.56»
