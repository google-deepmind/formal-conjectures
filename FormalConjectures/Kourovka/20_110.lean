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
# Residually finite hereditarily just infinite groups

Kourovka Notebook Problem 20.110 asks whether there is a residually finite hereditarily just
infinite group that is (a) amenable but not solvable, (b) amenable but not elementary amenable,
(c) of intermediate word growth, or (d) of intermediate subgroup growth.

A group is just infinite if it is infinite and every proper quotient is finite. It is
hereditarily just infinite if every finite-index subgroup is just infinite. A group is amenable
if it satisfies the Følner condition. The elementary amenable groups are the smallest class
that contains the finite groups and the abelian groups and is closed under extensions and
directed unions. A finitely generated group has intermediate word growth if its word growth is
neither polynomial nor exponential. It has intermediate subgroup growth if the number of
subgroups of index at most $n$ is neither polynomial nor of maximal type $n^{cn}$.

The December 2026 Kourovka Notebook lists Problem 20.110 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, December 2026. Problem 20.110.
  [arXiv:1401.0300v52](https://arxiv.org/html/1401.0300v52).
- C. Chou, *Elementary amenable groups*, Illinois J. Math. **24** (1980), 396--407.
- L. Pyber, *Groups of intermediate subgroup growth and a problem of Grothendieck*,
  Duke Math. J. **121** (2004), 169--188.
-/

@[expose] public section

open Filter
open scoped Pointwise symmDiff
open GromovPolynomialGrowth

namespace Kourovka.«20.110»

/-- A group is just infinite if it is infinite and every proper quotient is finite. -/
def IsJustInfinite (G : Type*) [Group G] : Prop :=
  Infinite G ∧ ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → Finite (G ⧸ N)

/-- A group is hereditarily just infinite if every finite-index subgroup is just infinite. -/
def IsHereditarilyJustInfinite (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → IsJustInfinite H

/-- A group is amenable if it satisfies the Følner condition. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∀ F : Set G, F.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ A : Set G, A.Finite ∧ A.Nonempty ∧
      ∀ g ∈ F, (((g • A) ∆ A).ncard : ℝ) ≤ ε * A.ncard

/-- A group is a directed union of groups satisfying `P`. -/
def IsDirectedUnionOf (P : ∀ (H : Type) [Group H], Prop) (G : Type) [Group G] : Prop :=
  ∃ (ι : Type) (_ : Nonempty ι) (H : ι → Subgroup G),
    Directed (· ≤ ·) H ∧ (⨆ i, H i) = ⊤ ∧ ∀ i, P (H i)

/-- The Chou hierarchy of elementary amenable groups. The zeroth class consists of the finite
groups and the abelian groups. A successor class adds extensions and directed unions. A limit
class is the union of the earlier classes. -/
noncomputable def elementaryAmenableClass (o : Ordinal) : ∀ (G : Type) [Group G], Prop :=
  o.limitRecOn
    (fun G _ => Finite G ∨ ∀ a b : G, a * b = b * a)
    (fun _ ih G _ =>
      ih G ∨
        (∃ N : Subgroup G, ∃ _ : N.Normal, ih N ∧ ih (G ⧸ N)) ∨
          IsDirectedUnionOf (fun H _ => ih H) G)
    (fun o _ ih G _ => ∃ β : Set.Iio o, ih β.1 β.2 G)

/-- A group is elementary amenable if it appears in the Chou hierarchy. -/
def IsElementaryAmenable (G : Type) [Group G] : Prop :=
  ∃ o : Ordinal.{0}, elementaryAmenableClass o G

/-- A group has exponential word growth if some finite generating set has growth at least
$c^n$ for a constant $c > 1$. -/
def HasExponentialWordGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ GrowthFunction S n

/-- A finitely generated group has intermediate word growth if its word growth is neither
polynomial nor exponential. -/
def HasIntermediateWordGrowth (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ ¬ HasPolynomialGrowth G ∧ ¬ HasExponentialWordGrowth G

/-- The number of subgroups of index at most $n$. -/
noncomputable def subgroupCount (G : Type*) [Group G] (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup G // H.FiniteIndex ∧ H.index ≤ n}

/-- A group has polynomial subgroup growth if the number of subgroups of index at most $n$ is
bounded by a polynomial in $n$. -/
def HasPolynomialSubgroupGrowth (G : Type*) [Group G] : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → subgroupCount G n ≤ n ^ C

/-- A group has maximal subgroup growth if, for some $c > 0$, the number of subgroups of index
at most $n$ is at least $n^{cn}$ for infinitely many $n$. -/
def HasMaximalSubgroupGrowth (G : Type*) [Group G] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (c * (n : ℝ)) ≤ subgroupCount G n

/-- A finitely generated group has intermediate subgroup growth if its subgroup growth is
neither polynomial nor maximal. -/
def HasIntermediateSubgroupGrowth (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ ¬ HasPolynomialSubgroupGrowth G ∧ ¬ HasMaximalSubgroupGrowth G

/-- A finite group is not just infinite. -/
@[category test, AMS 20]
theorem not_isJustInfinite_of_finite (G : Type*) [Group G] [Finite G] : ¬ IsJustInfinite G := by
  intro h
  have := h.1
  exact not_finite G

/-- Every finite group is amenable. -/
@[category test, AMS 20]
theorem isAmenable_of_finite (G : Type*) [Group G] [Finite G] : IsAmenable G := by
  classical
  intro F _ ε hε
  refine ⟨Set.univ, Set.finite_univ, Set.univ_nonempty, ?_⟩
  intro g _
  have hsmul : g • (Set.univ : Set G) = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨g⁻¹ * x, trivial, by simp⟩
  rw [hsmul, symmDiff_self]
  simp
  exact hε.le

/-- Every finite group is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_finite (G : Type) [Group G] [Finite G] :
    IsElementaryAmenable G := by
  refine ⟨0, ?_⟩
  unfold elementaryAmenableClass
  rw [Ordinal.limitRecOn_zero]
  exact Or.inl inferInstance

/-- Every abelian group is elementary amenable. -/
@[category test, AMS 20]
theorem isElementaryAmenable_of_commGroup (G : Type) [CommGroup G] :
    IsElementaryAmenable G := by
  refine ⟨0, ?_⟩
  unfold elementaryAmenableClass
  rw [Ordinal.limitRecOn_zero]
  exact Or.inr mul_comm

/-- The infinite cyclic group is residually finite. -/
@[category test, AMS 20]
theorem residuallyFinite_int : Group.ResiduallyFinite (Multiplicative ℤ) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  let m : ℤ := Multiplicative.toAdd g
  have hm : m ≠ 0 := by
    intro h
    apply hg
    exact Multiplicative.toAdd.injective h
  let d : ℤ := m.natAbs + 1
  let gen : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hgen : Subgroup.zpowers gen = ⊤ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd x, ?_⟩
      simp [gen, ← Int.ofAdd_mul]
  have hord : orderOf gen = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn hpow
    have : (n : ℤ) = 0 := by
      simpa [gen, ← Int.ofAdd_mul] using congrArg Multiplicative.toAdd hpow
    omega
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (gen ^ d)
  have hindex : H.index = d.natAbs := by
    have := Subgroup.index_zpowers_zpow hgen d
    simpa [H, hord, Int.gcd_zero_right] using this
  have hfi : H.FiniteIndex := ⟨by
    rw [hindex]
    exact Nat.succ_ne_zero _⟩
  refine ⟨H, hfi, ?_⟩
  intro hgH
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgH
  have hmul : d * k = m := by
    have := congrArg Multiplicative.toAdd hk
    simpa [H, gen, m, ← Int.ofAdd_mul, mul_comm] using this
  have hdvd : d ∣ m := ⟨k, hmul.symm⟩
  have hnat : d.natAbs ∣ m.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  have hlt : m.natAbs < d.natAbs := by
    change m.natAbs < ((m.natAbs : ℤ) + 1).natAbs
    omega
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hm) hlt hnat

/--
Are there residually finite hereditarily just infinite groups that are amenable but not
solvable?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_110_a :
    ∃ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G ∧ IsHereditarilyJustInfinite G ∧
        IsAmenable G ∧ ¬ Group.IsSolvable G := by
  sorry

/--
Are there residually finite hereditarily just infinite groups that are amenable but not
elementary amenable?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_110_b :
    ∃ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G ∧ IsHereditarilyJustInfinite G ∧
        IsAmenable G ∧ ¬ IsElementaryAmenable G := by
  sorry

/--
Are there residually finite hereditarily just infinite groups of intermediate word growth?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_110_c :
    ∃ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G ∧ IsHereditarilyJustInfinite G ∧
        HasIntermediateWordGrowth G := by
  sorry

/--
Are there residually finite hereditarily just infinite groups of intermediate subgroup growth?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_110_d :
    ∃ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G ∧ IsHereditarilyJustInfinite G ∧
        HasIntermediateSubgroupGrowth G := by
  sorry

end Kourovka.«20.110»
