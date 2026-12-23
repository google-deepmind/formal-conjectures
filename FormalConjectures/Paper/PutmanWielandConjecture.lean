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
# The Putman–Wieland conjecture

Let $\Sigma_{g,n}$ be a closed orientable surface of genus $g$ with $n$ punctures, and let
$\Sigma' \to \Sigma_{g,n}$ be a finite unramified cover. A finite-index subgroup $\Gamma$ of the
mapping class group lifts to the cover and acts on $H_1(\overline{\Sigma'}; \mathbb{Q})$. The
Putman–Wieland conjecture asserts that no nonzero homology class has a finite orbit under this
action.

Putman and Wieland showed that the conjecture implies Ivanov's vanishing conjecture for the
virtual first Betti number of the mapping class group. Marković disproved the genus-$2$ case.
Landesman and Litt proved the conjecture for covers whose deck group has every irreducible
representation of dimension less than $g$. A November 2026 preprint of Fu claims a counterexample
in genus $3$; that preprint has not been refereed. The original conjecture for every genus at
least $2$ is therefore not known in general, and the range $g \ge 3$ remains the natural open
statement pending verification of the genus-$3$ claim.

*References:*
- [PW13] A. Putman and B. Wieland, *Abelian quotients of subgroups of the mapping class group and
  higher Prym representations*, J. Lond. Math. Soc. (2) **88** (2013), 79–96.
- [Ma22] V. Marković, *Unramified correspondences and virtual properties of mapping class groups*,
  Bull. Lond. Math. Soc. **54** (2022), 2324–2337.
- [LL23] A. Landesman and D. Litt, *An introduction to the algebraic geometry of the
  Putman–Wieland conjecture*, Eur. J. Math. **9** (2023).
- [LL24] A. Landesman and D. Litt, *Canonical representations of surface groups*, Ann. of Math.
  **199** (2024), 823–897.
- [Fu26] Y. Fu, *On the (in)finiteness of fixed characters in genus $3$*, 2026.
  arXiv:2611.06357.
-/

@[expose] public section

namespace PutmanWielandConjecture

/-- A vector has finite orbit when its orbit under the representation is a finite set. -/
def HasFiniteOrbit {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (v : V) : Prop :=
  (Set.range fun γ : Γ => ρ γ v).Finite

/-- No nonzero vector has a finite orbit. -/
def HasNoNonzeroFiniteOrbit {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) : Prop :=
  ∀ v : V, HasFiniteOrbit ρ v → v = 0

/-- The stabilizer of a vector under a rational representation. -/
def orbitStabilizer {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (v : V) : Subgroup Γ where
  carrier := {γ | ρ γ v = v}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ρ (a * b) v = v
    have ha' : ρ a v = v := ha
    have hb' : ρ b v = v := hb
    simp [map_mul, hb', ha']
  inv_mem' {a} ha := by
    change ρ a⁻¹ v = v
    have h := congrArg (ρ a⁻¹) ha
    simpa using h.symm

/-- Higher Prym data attached to a finite unramified cover of a punctured surface. -/
structure HigherPrymData where
  /-- The genus of the base surface. -/
  g : ℕ
  /-- The number of punctures. -/
  n : ℕ
  /-- The degree of the cover. -/
  deckDegree : ℕ
  deckDegree_pos : 0 < deckDegree
  /-- The finite-index lifting subgroup of the mapping class group. -/
  Γ : Type
  [groupΓ : Group Γ]
  /-- Rational first homology of the filled cover. -/
  H1 : Type
  [addH1 : AddCommGroup H1]
  [modH1 : Module ℚ H1]
  [finiteH1 : FiniteDimensional ℚ H1]
  /-- The higher Prym representation. -/
  ρ : Representation ℚ Γ H1

attribute [instance] HigherPrymData.groupΓ HigherPrymData.addH1 HigherPrymData.modH1
  HigherPrymData.finiteH1

/-- The zero vector has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_zero {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) : HasFiniteOrbit ρ 0 := by
  have : (Set.range fun γ : Γ => ρ γ (0 : V)) = {0} := by
    ext v
    constructor
    · rintro ⟨γ, rfl⟩
      simp
    · intro hv
      exact ⟨1, by simpa using hv.symm⟩
  simp [HasFiniteOrbit]

/-- The sum of two finite-orbit vectors has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_add {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) {v w : V}
    (hv : HasFiniteOrbit ρ v) (hw : HasFiniteOrbit ρ w) :
    HasFiniteOrbit ρ (v + w) := by
  refine (hv.add hw).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨ρ γ v, ⟨γ, rfl⟩, ρ γ w, ⟨γ, rfl⟩, by simp⟩

/-- A rational multiple of a finite-orbit vector has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_smul {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (q : ℚ) {v : V} (hv : HasFiniteOrbit ρ v) :
    HasFiniteOrbit ρ (q • v) := by
  refine (hv.image fun x => q • x).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨ρ γ v, ⟨γ, rfl⟩, by simp⟩

/-- A vector has finite orbit if and only if its stabilizer has finite index. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_iff_stabilizer_finiteIndex {Γ V : Type*} [Group Γ]
    [AddCommGroup V] [Module ℚ V] (ρ : Representation ℚ Γ V) (v : V) :
    HasFiniteOrbit ρ v ↔ (orbitStabilizer ρ v).FiniteIndex := by
  constructor
  · intro hfin
    let f : Γ ⧸ orbitStabilizer ρ v → V :=
      Quotient.lift (fun γ => ρ γ v) fun a b hab => by
        have hmem : a⁻¹ * b ∈ orbitStabilizer ρ v := QuotientGroup.leftRel_apply.mp hab
        have hfix : ρ (a⁻¹ * b) v = v := hmem
        have hb : b = a * (a⁻¹ * b) := by group
        calc
          ρ a v = ρ a (ρ (a⁻¹ * b) v) := by rw [hfix]
          _ = ρ (a * (a⁻¹ * b)) v := by simp [map_mul]
          _ = ρ b v := by rw [← hb]
    have hinj : Function.Injective f := by
      intro x y hxy
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          apply Quotient.sound
          change QuotientGroup.leftRel (orbitStabilizer ρ v) a b
          rw [QuotientGroup.leftRel_apply]
          change ρ (a⁻¹ * b) v = v
          have ha : ρ a v = ρ b v := hxy
          have := congrArg (ρ a⁻¹) ha
          simpa [map_mul] using this.symm
    have himage : Set.range f = Set.range fun γ : Γ => ρ γ v := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        induction q using Quotient.inductionOn with
        | h γ => exact ⟨γ, rfl⟩
      · rintro ⟨γ, rfl⟩
        exact ⟨QuotientGroup.mk γ, rfl⟩
    have hrange : (Set.range f).Finite := by
      change (Set.range fun γ : Γ => ρ γ v).Finite at hfin
      simpa [himage] using hfin
    have : Finite (Set.range f) := hrange
    have : Finite (Γ ⧸ orbitStabilizer ρ v) :=
      Finite.of_injective (fun q => (⟨f q, ⟨q, rfl⟩⟩ : Set.range f)) fun _ _ h =>
        hinj (congrArg Subtype.val h)
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro hidx
    have : Finite (Γ ⧸ orbitStabilizer ρ v) := Subgroup.finite_quotient_of_finiteIndex
    let f : Γ ⧸ orbitStabilizer ρ v → V :=
      Quotient.lift (fun γ => ρ γ v) fun a b hab => by
        have hmem : a⁻¹ * b ∈ orbitStabilizer ρ v := QuotientGroup.leftRel_apply.mp hab
        have hfix : ρ (a⁻¹ * b) v = v := hmem
        have hb : b = a * (a⁻¹ * b) := by group
        calc
          ρ a v = ρ a (ρ (a⁻¹ * b) v) := by rw [hfix]
          _ = ρ (a * (a⁻¹ * b)) v := by simp [map_mul]
          _ = ρ b v := by rw [← hb]
    have himage : Set.range f = Set.range fun γ : Γ => ρ γ v := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        induction q using Quotient.inductionOn with
        | h γ => exact ⟨γ, rfl⟩
      · rintro ⟨γ, rfl⟩
        exact ⟨QuotientGroup.mk γ, rfl⟩
    simpa [HasFiniteOrbit, himage] using (Set.finite_range f)

/-- The trivial representation on a nontrivial space has a nonzero finite orbit. -/
@[category test, AMS 14 20 57]
theorem not_hasNoNonzeroFiniteOrbit_trivial {Γ V : Type*} [Group Γ] [AddCommGroup V]
    [Module ℚ V] [Nontrivial V] :
    ¬ HasNoNonzeroFiniteOrbit (Representation.trivial ℚ Γ V) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply h
  have : (Set.range fun _ : Γ => v) = {v} := by
    ext x
    simp [eq_comm]
  simp [HasFiniteOrbit, Representation.trivial_apply, this]

/-- Multiplication by powers of $2$ on $\mathbb{Q}$ has no nonzero finite orbit. -/
noncomputable def scalingRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun k := ((2 : ℚ) ^ Multiplicative.toAdd k) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]

/-- The scaling representation has no nonzero finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasNoNonzeroFiniteOrbit_of_infinite_cyclic_scaling :
    HasNoNonzeroFiniteOrbit scalingRep := by
  intro v hv
  by_contra hne
  have hinj : Function.Injective fun k : ℤ => (2 : ℚ) ^ k * v := by
    intro a b hab
    have : (2 : ℚ) ^ a = (2 : ℚ) ^ b := mul_right_cancel₀ hne hab
    exact zpow_right_injective₀ (by norm_num) (by norm_num) this
  have hinf : (Set.range fun k : ℤ => (2 : ℚ) ^ k * v).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun k : ℤ => (2 : ℚ) ^ k * v) ⊆
      Set.range fun γ : Multiplicative ℤ => scalingRep γ v := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, by simp [scalingRep]⟩
  exact hinf (hv.subset hsub)

/--
The Putman–Wieland conjecture for genus at least $3$. For every finite unramified cover of a
surface of genus $g \ge 3$, no nonzero rational homology class of the filled cover has a finite
orbit under the higher Prym representation.
-/
@[category research open, AMS 14 20 57]
theorem putman_wieland_conjecture (D : HigherPrymData) (_hg : 3 ≤ D.g) :
    HasNoNonzeroFiniteOrbit D.ρ := by
  sorry

end PutmanWielandConjecture
