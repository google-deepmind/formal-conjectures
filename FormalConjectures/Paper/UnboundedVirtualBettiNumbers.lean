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
# Unbounded virtual first Betti numbers

Kourovka Notebook Problem 19.17 asks two questions about a finitely presented group $G$ whose
first Betti numbers, taken over all finite-index subgroups, are unbounded above. The first
Betti number of a group is the largest $n$ for which the group surjects onto $\mathbb{Z}^n$.
Part (a) asks whether $G$ must have a finite-index subgroup that surjects onto a non-abelian
free group. Part (b) asks whether $G$ can be soluble.

A finitely generated group is large if it has a finite-index subgroup that surjects onto a
non-abelian free group. Every large group has unbounded virtual first Betti number. The
finitely generated metabelian group $\mathbb{Z} \wr \mathbb{Z}$ has unbounded virtual first Betti
number and is not large, but it is not finitely presented. Bridson and Kochloukova proved that
a finitely presented nilpotent-by-abelian-by-finite group has finite virtual first Betti
number, and they conjectured the same for every finitely presented soluble group.

*References:*
- [Kou] E. I. Khukhro and V. D. Mazurov, eds., *The Kourovka Notebook*, 21st ed., 2026.
  arXiv:1401.0300v52. Problem 19.17.
- [But10] J. O. Button, *Largeness of LERF and 1-relator groups*, Groups Geom. Dyn. **4**
  (2010), 709–738.
- [BK15] M. R. Bridson and D. H. Kochloukova, *The virtual first Betti number of soluble
  groups*, Pacific J. Math. **274** (2015), 497–510. arXiv:1409.6029.
-/

@[expose] public section

namespace UnboundedVirtualBettiNumbers

/-- The free abelian group $\mathbb{Z}^n$. -/
abbrev FreeAbelian (n : ℕ) := Fin n → Multiplicative ℤ

/-- $G$ has first Betti number at least $n$ if it surjects onto $\mathbb{Z}^n$. -/
def FirstBettiAtLeast (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ φ : G →* FreeAbelian n, Function.Surjective φ

/--
The first Betti number of $G$, as an extended natural number. It is the supremum of those
$n$ for which $G$ surjects onto $\mathbb{Z}^n$.
-/
noncomputable def firstBettiNumber (G : Type*) [Group G] : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ FirstBettiAtLeast G n}

/-- The first Betti numbers of the finite-index subgroups of $G$ are unbounded above. -/
def HasUnboundedVirtualFirstBetti (G : Type*) [Group G] : Prop :=
  ∀ n : ℕ, ∃ H : Subgroup G, H.FiniteIndex ∧ FirstBettiAtLeast H n

/--
$G$ is virtually large if some finite-index subgroup surjects onto a non-abelian free group.
-/
def IsVirtuallyLarge (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∃ (r : ℕ) (_ : 2 ≤ r) (φ : H →* FreeGroup (Fin r)), Function.Surjective φ

/-- $\mathbb{Z}^n$ has first Betti number at least $n$. -/
@[category test, AMS 20]
theorem firstBettiAtLeast_freeAbelian (n : ℕ) : FirstBettiAtLeast (FreeAbelian n) n :=
  ⟨MonoidHom.id _, Function.surjective_id⟩

/-- The first Betti number of $\mathbb{Z}^n$ is at least $n$. -/
@[category test, AMS 20]
theorem le_firstBettiNumber_freeAbelian (n : ℕ) :
    (n : ℕ∞) ≤ firstBettiNumber (FreeAbelian n) :=
  le_sSup ⟨n, rfl, firstBettiAtLeast_freeAbelian n⟩

/-- A finite group does not surject onto $\mathbb{Z}$. -/
@[category test, AMS 20]
theorem not_firstBettiAtLeast_one_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ FirstBettiAtLeast G 1 := by
  rintro ⟨φ, hφ⟩
  have hinf : Infinite (FreeAbelian 1) :=
    Infinite.of_injective (fun z : Multiplicative ℤ => fun _ => z) fun a b h => congrFun h 0
  have hfin : Finite (FreeAbelian 1) := Finite.of_surjective φ hφ
  exact not_finite_iff_infinite.2 hinf hfin

/-- The free group of rank $2$ is virtually large. -/
@[category test, AMS 20]
theorem isVirtuallyLarge_freeGroup_two : IsVirtuallyLarge (FreeGroup (Fin 2)) :=
  ⟨⊤, inferInstance, 2, le_rfl,
    (Subgroup.topEquiv (G := FreeGroup (Fin 2))).toMonoidHom,
    (Subgroup.topEquiv (G := FreeGroup (Fin 2))).surjective⟩

/-- Every commutative group is soluble. -/
@[category test, AMS 20]
theorem isSolvable_of_commGroup (G : Type*) [CommGroup G] : Group.IsSolvable G :=
  inferInstance

/--
Kourovka Notebook Problem 19.17(a). If $G$ is finitely presented and the first Betti numbers
of its finite-index subgroups are unbounded above, must $G$ have a finite-index subgroup that
surjects onto a non-abelian free group?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_17a :
    ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G →
      HasUnboundedVirtualFirstBetti G → IsVirtuallyLarge G := by
  sorry

/--
Kourovka Notebook Problem 19.17(b). Can a finitely presented soluble group have unbounded
first Betti numbers on its finite-index subgroups?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_17b :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧ HasUnboundedVirtualFirstBetti G := by
  sorry

end UnboundedVirtualBettiNumbers
