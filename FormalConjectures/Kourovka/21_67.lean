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
# Problem 21.67

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.67.
-/

@[expose] public section

namespace Kourovka.«21.67»

/-- The fixed-point subgroup $C_G(\varphi) = \{g \in G \mid \varphi(g) = g\}$ of an automorphism. -/
def fixedSubgroup {G : Type*} [Group G] (φ : MulAut G) : Subgroup G where
  carrier := {g | φ g = g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv, ha]

/--
The Prüfer rank of a finite group $H$: the maximum, over all subgroups $K \leqslant H$, of the
minimal number of generators of $K$.
-/
noncomputable def pruferRank (H : Type*) [Group H] [Finite H] : ℕ :=
  sSup {n : ℕ | ∃ K : Subgroup H, haveI : Finite K := inferInstance; Group.rank K = n}

/--
Suppose that $\varphi$ is an automorphism of a finite soluble group $G$, and let $r$ be the
(Prüfer) rank of the fixed-point subgroup $C_G(\varphi)$. Is the Fitting height of $G$ bounded
in terms of $|\varphi|$ and $r$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_67 :
    ∀ m r : ℕ, ∃ B : ℕ,
      ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
        ∀ φ : MulAut G, orderOf φ = m →
          pruferRank (fixedSubgroup φ) = r →
            fittingHeight G ≤ B := by
  sorry

/-- The identity is fixed by every automorphism. -/
@[category test, AMS 20]
theorem one_mem_fixedSubgroup {G : Type*} [Group G] (φ : MulAut G) :
    (1 : G) ∈ fixedSubgroup φ :=
  (fixedSubgroup φ).one_mem

/-- The Fitting subgroup of a nilpotent group is the whole group. -/
@[category test, AMS 20]
theorem fittingSubgroup_eq_top_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    fittingSubgroup G = ⊤ := by
  apply top_unique
  exact le_sSup ⟨Subgroup.normal_top,
    Group.nilpotent_of_mulEquiv Subgroup.topEquiv.symm⟩

end Kourovka.«21.67»
