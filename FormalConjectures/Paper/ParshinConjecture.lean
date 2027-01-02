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
# Parshin's conjecture

Let $X$ be a smooth projective variety over a finite field $\mathbb{F}_q$. Parshin's conjecture
asserts that the higher algebraic $K$-groups of $X$ are torsion: for every $i \ge 1$,
$$K_i(X) \otimes_{\mathbb{Z}} \mathbb{Q} = 0.$$
The group $K_0(X)$ is excluded because the rank map sends $K_0(X)$ onto $\mathbb{Z}$.

Quillen computed the $K$-groups of finite fields: $K_{2m}(\mathbb{F}_q) = 0$ and
$K_{2m-1}(\mathbb{F}_q) \cong \mathbb{Z}/(q^m-1)\mathbb{Z}$ for $m \ge 1$. Harder proved the
conjecture for smooth projective curves. The conjecture remains open in dimension at least $2$.
It is known for varieties of abelian type of dimension at most $3$, and for several classes of
surfaces. A 2020 claimed proof was withdrawn.

*References:*
- [Qui72] D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite
  field*, Ann. of Math. **96** (1972), 552–586.
- [Har77] G. Harder, *Die Kohomologie $S$-arithmetischer Gruppen über Funktionenkörpern*,
  Invent. Math. **42** (1977), 135–175.
- [Sou84] C. Soulé, *Groupes de Chow et $K$-théorie de variétés sur un corps fini*, Math. Ann.
  **268** (1984), 317–345.
- [Gei05] T. Geisser, *Motivic cohomology, $K$-theory and topological cyclic homology*, Handbook
  of $K$-theory, Springer, 2005, 193–234.
- [Kah03] B. Kahn, *Équivalences rationnelle et numérique sur certaines variétés de type abélien
  sur un corps fini*, Ann. Sci. École Norm. Sup. **36** (2003), 977–1002.
-/

@[expose] public section

open TensorProduct

namespace ParshinConjecture

/-- An additive commutative group is torsion when every element has finite order. -/
def IsTorsionAddGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0

/-- A smooth projective variety over a finite field, together with its algebraic $K$-groups. -/
structure SmoothProjectiveVarietyOverFiniteField where
  /-- The cardinality of the finite base field. -/
  q : ℕ
  isPrimePow : IsPrimePow q
  /-- Quillen's algebraic $K$-groups. -/
  K : ℕ → Type
  [addCommGroup : ∀ i, AddCommGroup (K i)]

attribute [instance] SmoothProjectiveVarietyOverFiniteField.addCommGroup

/-- The trivial group is torsion. -/
@[category test, AMS 14 19]
theorem isTorsionAddGroup_of_subsingleton {A : Type*} [AddCommGroup A] [Subsingleton A] :
    IsTorsionAddGroup A := by
  intro x
  refine ⟨1, by norm_num, ?_⟩
  exact Subsingleton.elim _ _

/-- Every finite additive commutative group is torsion. -/
@[category test, AMS 14 19]
theorem isTorsionAddGroup_of_finite {A : Type*} [AddCommGroup A] [Finite A] :
    IsTorsionAddGroup A := by
  intro x
  have hx : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
  exact ⟨addOrderOf x, hx.addOrderOf_pos, addOrderOf_nsmul_eq_zero x⟩

/-- For $q \ge 2$ and $m \ge 1$, the group $\mathbb{Z}/(q^m-1)\mathbb{Z}$ is torsion. -/
@[category test, AMS 14 19]
theorem isTorsionAddGroup_zmod {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    IsTorsionAddGroup (ZMod (q ^ m - 1)) := by
  have hpow : 2 ≤ q ^ m :=
    le_trans hq (Nat.le_self_pow (by omega) q)
  have hne : q ^ m - 1 ≠ 0 := by omega
  have : NeZero (q ^ m - 1) := ⟨hne⟩
  have : Finite (ZMod (q ^ m - 1)) := Finite.of_fintype _
  exact isTorsionAddGroup_of_finite

/-- A pure tensor with a torsion left factor vanishes after tensoring with $\mathbb{Q}$. -/
@[category API, AMS 14 19]
lemma tmul_eq_zero_of_nsmul {A : Type*} [AddCommGroup A] {x : A} {n : ℕ}
    (hn : 0 < n) (hx : n • x = 0) (r : ℚ) :
    x ⊗ₜ[ℤ] r = 0 := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr : r = (n : ℚ) * ((n : ℚ)⁻¹ * r) := by
    field_simp
  calc
    x ⊗ₜ[ℤ] r = x ⊗ₜ[ℤ] ((n : ℚ) * ((n : ℚ)⁻¹ * r)) := by rw [← hr]
    _ = x ⊗ₜ[ℤ] ((n : ℤ) • ((n : ℚ)⁻¹ * r)) := by
      simp [zsmul_eq_mul]
    _ = ((n : ℤ) • x) ⊗ₜ[ℤ] ((n : ℚ)⁻¹ * r) := by
      rw [← smul_tmul]
    _ = 0 := by
      simp [natCast_zsmul, hx]

/-- An abelian group is torsion if and only if it vanishes after tensoring with $\mathbb{Q}$. -/
@[category test, AMS 14 19]
theorem isTorsionAddGroup_iff_tensor_rat_subsingleton {A : Type*} [AddCommGroup A] :
    IsTorsionAddGroup A ↔ Subsingleton (A ⊗[ℤ] ℚ) := by
  constructor
  · intro ht
    refine ⟨fun z w => ?_⟩
    have hzero : ∀ y : A ⊗[ℤ] ℚ, y = 0 := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul x r =>
        obtain ⟨n, hn, hx⟩ := ht x
        exact tmul_eq_zero_of_nsmul hn hx r
      | add y z hy hz => simp [hy, hz]
    simp [hzero z, hzero w]
  · intro hsub x
    have := hsub
    let f : ℤ →ₗ[ℤ] A :=
      { toFun := fun n => n • x
        map_add' := fun a b => add_zsmul x a b
        map_smul' := fun a b => by simp [mul_zsmul] }
    have hzero : x ⊗ₜ[ℤ] (1 : ℚ) = 0 := Subsingleton.elim _ _
    have hmap : (f.rTensor ℚ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℚ)) = 0 := by
      simpa [LinearMap.rTensor_tmul, f] using hzero
    have hone : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℚ)) ≠ 0 := by
      intro h0
      have := congrArg (TensorProduct.lid ℤ ℚ) h0
      simp [TensorProduct.lid_tmul] at this
    have hnot : ¬ Function.Injective (f.rTensor ℚ) := by
      intro hinjR
      exact hone (hinjR (by simpa using hmap))
    have hnotf : ¬ Function.Injective f := by
      intro hf
      exact hnot (Module.Flat.rTensor_preserves_injective_linearMap (M := ℚ) f hf)
    obtain ⟨a, b, hab, hne⟩ : ∃ a b : ℤ, f a = f b ∧ a ≠ b := by
      simpa [Function.Injective] using hnotf
    have hz : (a - b) • x = 0 := by
      have : f a - f b = 0 := by simp [hab]
      simpa [f, sub_eq_add_neg, add_zsmul, neg_zsmul] using this
    refine ⟨(a - b).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr hne), ?_⟩
    have hz' : ((a - b).natAbs : ℤ) • x = 0 := by
      rcases le_total 0 (a - b) with hle | hle
      · rwa [Int.natAbs_of_nonneg hle]
      · have hneg : ((a - b).natAbs : ℤ) = -(a - b) := by
          rw [← Int.ofNat_natAbs_of_nonpos hle]
        rw [hneg, neg_zsmul, hz, neg_zero]
    simpa [natCast_zsmul] using hz'

/-- The infinite cyclic group is not torsion. -/
@[category test, AMS 14 19]
theorem not_isTorsionAddGroup_int : ¬ IsTorsionAddGroup ℤ := by
  intro h
  obtain ⟨n, hn, h0⟩ := h 1
  have : (n : ℤ) = 0 := by
    simpa using h0
  exact (Nat.cast_ne_zero.mpr hn.ne') this

/--
Parshin's conjecture. For every smooth projective variety $X$ over a finite field and every
$i \ge 1$, the algebraic $K$-group $K_i(X)$ is torsion.
-/
@[category research open, AMS 14 19]
theorem parshin_conjecture (X : SmoothProjectiveVarietyOverFiniteField) (i : ℕ) (hi : 1 ≤ i) :
    IsTorsionAddGroup (X.K i) := by
  sorry

/-- Parshin's conjecture in rational form: $K_i(X) \otimes_{\mathbb{Z}} \mathbb{Q} = 0$ for
$i \ge 1$. -/
@[category research open, AMS 14 19]
theorem parshin_conjecture_rational (X : SmoothProjectiveVarietyOverFiniteField) (i : ℕ)
    (hi : 1 ≤ i) :
    Subsingleton (X.K i ⊗[ℤ] ℚ) := by
  sorry

end ParshinConjecture
