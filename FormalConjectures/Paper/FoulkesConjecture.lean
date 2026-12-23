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
# Foulkes's conjecture

Foulkes's conjecture asserts that for $1 \le a \le b$ the plethystic difference
$h_b[h_a] - h_a[h_b]$ is Schur-positive. Equivalently, there is a
$\mathrm{GL}(V)$-equivariant injection
$\operatorname{Sym}^a(\operatorname{Sym}^b V) \hookrightarrow \operatorname{Sym}^b(\operatorname{Sym}^a V)$.
By Frobenius reciprocity this is the same as an $S_{ab}$-equivariant injection from the
permutation module on partitions of an $ab$-set into $a$ blocks of size $b$ to the
permutation module on partitions into $b$ blocks of size $a$.

The conjecture is known for $a \le 9$, for large $b$ by Brion, and for
$b \ge (a-1)^2$ by Sra. It remains open for general $a \le b$.

*References:*
- [Fou50] H. O. Foulkes, *Concomitants of the quintic and sextic up to degree four in the
  coefficients of the ground form*, J. London Math. Soc. **25** (1950), 205–209.
- [Bri93] M. Brion, *Stable properties of plethysm: on two conjectures of Foulkes*,
  Manuscripta Math. **80** (1993), 347–371.
- [Sra26] S. Sra, *The $q$-Foulkes problem III: On Foulkes' conjecture with a graded inner
  factor*, 2026.

*AMS classification:* 05E05, 20C30.
-/

@[expose] public section

namespace FoulkesConjecture

/-- A partition of `Fin n` into `a` blocks of cardinality `b`. -/
def IsUniformPartition (n a b : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  P.card = a ∧ (∀ B ∈ P, B.card = b) ∧
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

/-- The type of uniform partitions of `Fin n` into `a` blocks of size `b`. -/
abbrev UniformPartition (n a b : ℕ) :=
  {P : Finset (Finset (Fin n)) // IsUniformPartition n a b P}

noncomputable instance (n a b : ℕ) : Fintype (UniformPartition n a b) :=
  letI := Classical.decPred (IsUniformPartition n a b)
  inferInstance

variable {n a b : ℕ}

@[category API, AMS 5 20]
lemma image_block_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective fun B : Finset (Fin n) => B.image σ := by
  intro B C h
  ext x
  constructor
  · intro hx
    have : σ x ∈ C.image σ := by
      rw [← show B.image σ = C.image σ from h]
      exact Finset.mem_image.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
    exact σ.injective hxy ▸ hy
  · intro hx
    have : σ x ∈ B.image σ := by
      rw [show B.image σ = C.image σ from h]
      exact Finset.mem_image.2 ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
    exact σ.injective hxy ▸ hy

/-- The image of a uniform partition under a permutation of the ground set. -/
def mapPartition (σ : Equiv.Perm (Fin n)) (P : UniformPartition n a b) :
    UniformPartition n a b :=
  ⟨P.1.image fun B => B.image σ, by
    rcases P.2 with ⟨hcard, hblocks, hdisj, hcover⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (image_block_injective σ), hcard]
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hB
      rw [Finset.card_image_of_injective _ σ.injective, hblocks C hC]
    · intro B hB C hC hne
      obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.1 hC
      have hne0 : B0 ≠ C0 := fun h => hne (congrArg (fun D => D.image σ) h)
      refine Finset.disjoint_left.2 ?_
      intro x hxB hxC
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.1 hxB
      obtain ⟨z, hzC, hz⟩ := Finset.mem_image.1 hxC
      have : y = z := σ.injective hz.symm
      exact Finset.disjoint_left.1 (hdisj hB0 hC0 hne0) hyB (this ▸ hzC)
    · ext x
      constructor
      · intro _; exact Finset.mem_univ x
      · intro _
        have hx : σ.symm x ∈ P.1.biUnion id := by
          rw [hcover]
          exact Finset.mem_univ _
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
        refine Finset.mem_biUnion.2 ⟨B.image σ, Finset.mem_image.2 ⟨B, hB, rfl⟩, ?_⟩
        exact Finset.mem_image.2 ⟨σ.symm x, hxB, σ.apply_symm_apply x⟩⟩

@[category API, AMS 5 20]
lemma mapPartition_one (P : UniformPartition n a b) :
    mapPartition (1 : Equiv.Perm (Fin n)) P = P := by
  apply Subtype.ext
  change P.1.image (fun B => B.image (1 : Equiv.Perm (Fin n))) = P.1
  simp

@[category API, AMS 5 20]
lemma mapPartition_mul (σ τ : Equiv.Perm (Fin n)) (P : UniformPartition n a b) :
    mapPartition (σ * τ) P = mapPartition σ (mapPartition τ P) := by
  apply Subtype.ext
  change P.1.image (fun B => B.image (σ * τ)) =
    (P.1.image fun B => B.image τ).image fun B => B.image σ
  rw [Finset.image_image]
  congr 1
  ext B
  simp [Finset.image_image]

instance : MulAction (Equiv.Perm (Fin n)) (UniformPartition n a b) where
  smul := mapPartition
  one_smul := mapPartition_one
  mul_smul := mapPartition_mul

/-- The permutation action on functions out of a uniform partition type. -/
instance : MulAction (Equiv.Perm (Fin n)) (UniformPartition n a b → ℂ) where
  smul σ f := fun P => f (σ⁻¹ • P)
  one_smul f := by
    ext P
    change f ((1 : Equiv.Perm (Fin n))⁻¹ • P) = f P
    simp
  mul_smul σ τ f := by
    ext P
    change f ((σ * τ)⁻¹ • P) = f (τ⁻¹ • σ⁻¹ • P)
    rw [mul_inv_rev, mul_smul]

/-- The Foulkes module: complex functions on uniform partitions. -/
abbrev foulkesModule (n a b : ℕ) :=
  UniformPartition n a b → ℂ

/-- The diagonal case of Foulkes's conjecture, given by the identity map. -/
@[category test, AMS 5 20]
theorem foulkes_conjecture_diag (a : ℕ) :
    ∃ φ : foulkesModule (a * a) a a →ₗ[ℂ] foulkesModule (a * a) a a,
      Function.Injective φ ∧
        ∀ (σ : Equiv.Perm (Fin (a * a))) (f : foulkesModule (a * a) a a),
          φ (σ • f) = σ • φ f :=
  ⟨LinearMap.id, Function.injective_id, fun _ _ => rfl⟩

@[category API, AMS 5 20]
lemma exists_block_mem (P : UniformPartition n a b) (x : Fin n) :
    ∃ B ∈ P.1, x ∈ B := by
  have hx : x ∈ P.1.biUnion id := by
    rw [P.2.2.2.2]
    exact Finset.mem_univ x
  exact Finset.mem_biUnion.1 hx

/-- Partitions of `Fin b` into one block of size `b` are unique. -/
@[category API, AMS 5 20]
lemma uniformPartition_one_b_unique (b : ℕ) (P Q : UniformPartition b 1 b) : P = Q := by
  apply Subtype.ext
  have hP : P.1 = {Finset.univ} := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 P.2.1
    have hcard : B.card = b := P.2.2.1 B (by simp [hB])
    have hBun : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard)
    simp [hB, hBun]
  have hQ : Q.1 = {Finset.univ} := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 Q.2.1
    have hcard : B.card = b := Q.2.2.1 B (by simp [hB])
    have hBun : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard)
    simp [hB, hBun]
  rw [hP, hQ]

/-- Partitions of `Fin b` into `b` blocks of size `1` are unique. -/
@[category API, AMS 5 20]
lemma uniformPartition_b_one_unique (b : ℕ) (P Q : UniformPartition b b 1) : P = Q := by
  apply Subtype.ext
  have hblocks : ∀ R : UniformPartition b b 1, R.1 = Finset.univ.image fun x : Fin b => {x} := by
    intro R
    ext B
    constructor
    · intro hB
      have hcard : B.card = 1 := R.2.2.1 B hB
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx.symm⟩
    · intro hB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨C, hC, hxC⟩ := exists_block_mem R x
      have hcard : C.card = 1 := R.2.2.1 C hC
      have : C = {x} := by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcard
        have : x = y := by simpa [hy] using hxC
        simp [hy, this]
      simpa [this] using hC
  rw [hblocks P, hblocks Q]

/-- The unique partition of `Fin b` into one block of size `b`. -/
def oneBlock (b : ℕ) : UniformPartition b 1 b :=
  ⟨{Finset.univ}, by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro B hB
      simp only [Finset.mem_singleton] at hB
      simp [hB]
    · intro B hB C hC hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hB hC
      exact (hne (hB.trans hC.symm)).elim
    · simp⟩

/-- The unique partition of `Fin b` into `b` singleton blocks. -/
def singletonBlocks (b : ℕ) : UniformPartition b b 1 :=
  ⟨Finset.univ.image fun x : Fin b => {x}, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin]
    · intro B hB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hB
      simp
    · intro B hB C hC hne
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hC
      refine Finset.disjoint_left.2 ?_
      intro z hz1 hz2
      have hx : z = x := Finset.mem_singleton.1 hz1
      have hy : z = y := Finset.mem_singleton.1 hz2
      exact hne (congrArg (fun t => ({t} : Finset (Fin b))) (hx.symm.trans hy))
    · ext x
      simp⟩

noncomputable instance (b : ℕ) : Unique (UniformPartition b 1 b) where
  default := oneBlock b
  uniq := fun P => uniformPartition_one_b_unique b P (oneBlock b)

noncomputable instance (b : ℕ) : Unique (UniformPartition b b 1) where
  default := singletonBlocks b
  uniq := fun P => uniformPartition_b_one_unique b P (singletonBlocks b)

@[category API, AMS 5 20]
lemma smul_unique {α : Type*} [Unique α] [MulAction (Equiv.Perm (Fin n)) α]
    (σ : Equiv.Perm (Fin n)) (x : α) : σ • x = x :=
  Subsingleton.elim _ _

/-- The case $a = 1$ of Foulkes's conjecture. -/
@[category test, AMS 5 20]
theorem foulkes_conjecture_one (b : ℕ) :
    ∃ φ : foulkesModule b 1 b →ₗ[ℂ] foulkesModule b b 1,
      Function.Injective φ ∧
        ∀ (σ : Equiv.Perm (Fin b)) (f : foulkesModule b 1 b), φ (σ • f) = σ • φ f := by
  refine ⟨{ toFun := fun f _ => f default
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_, ?_⟩
  · intro f g h
    ext P
    have : P = default := Subsingleton.elim _ _
    simpa [this] using congrFun h default
  · intro σ f
    ext P
    change f (σ⁻¹ • (default : UniformPartition b 1 b)) =
      (fun _ : UniformPartition b b 1 => f default) (σ⁻¹ • P)
    rw [smul_unique (n := b) σ⁻¹ (default : UniformPartition b 1 b)]

/-- There are three partitions of a $4$-set into two blocks of size $2$. -/
@[category test, AMS 5 20]
theorem card_uniformPartition_two_two :
    Fintype.card (UniformPartition 4 2 2) = 3 := by
  classical
  let p01 : Finset (Fin 4) := {0, 1}
  let p02 : Finset (Fin 4) := {0, 2}
  let p03 : Finset (Fin 4) := {0, 3}
  let mk (B : Finset (Fin 4)) : Finset (Finset (Fin 4)) := {B, Finset.univ \ B}
  have hmk : ∀ B : Finset (Fin 4), B.card = 2 → IsUniformPartition 4 2 2 (mk B) := by
    intro B hB
    have hcompl : (Finset.univ \ B).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
    have hne : B ≠ Finset.univ \ B := by
      intro h
      have : B.card = (Finset.univ \ B).card := congrArg Finset.card h
      have hdisj : Disjoint B (Finset.univ \ B) := Finset.disjoint_sdiff
      have hempty : B = ∅ :=
        (Finset.disjoint_self_iff_empty B).1 (by rwa [← h] at hdisj)
      simp [hempty] at hB
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [mk, hne]
    · intro C hC
      simp only [mk, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact hB
      · exact hcompl
    · intro C hC D hD hneCD
      simp only [mk, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hneCD rfl).elim
      · exact Finset.disjoint_sdiff
      · exact Finset.disjoint_sdiff.symm
      · exact (hneCD rfl).elim
    · ext x
      simp [mk]
  let P0 : UniformPartition 4 2 2 := ⟨mk p01, hmk p01 (by simp [p01])⟩
  let P1 : UniformPartition 4 2 2 := ⟨mk p02, hmk p02 (by simp [p02])⟩
  let P2 : UniformPartition 4 2 2 := ⟨mk p03, hmk p03 (by simp [p03])⟩
  have hclass : ∀ P : UniformPartition 4 2 2, P = P0 ∨ P = P1 ∨ P = P2 := by
    intro P
    obtain ⟨B, hB, h0B⟩ := exists_block_mem P 0
    have hcard : B.card = 2 := P.2.2.1 B hB
    obtain ⟨x, y, hxy, hBeq⟩ := Finset.card_eq_two.1 hcard
    have hx0 : x = 0 ∨ y = 0 := by
      simp only [hBeq, Finset.mem_insert, Finset.mem_singleton] at h0B
      exact h0B.imp Eq.symm Eq.symm
    have hpartner : ∃ z : Fin 4, z ≠ 0 ∧ B = {0, z} := by
      rcases hx0 with rfl | rfl
      · exact ⟨y, hxy.symm, hBeq⟩
      · exact ⟨x, hxy, by rw [hBeq, Finset.pair_comm]⟩
    obtain ⟨z, hz, hBz⟩ := hpartner
    have hPmk : P.1 = mk B := by
      have hother : ∀ C ∈ P.1, C ≠ B → C = Finset.univ \ B := by
        intro C hC hne
        ext t
        constructor
        · intro ht
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ t, ?_⟩
          intro htB
          exact Finset.disjoint_left.1 (P.2.2.2.1 hC hB hne) ht htB
        · intro ht
          have htcover : t ∈ P.1.biUnion id := by
            rw [P.2.2.2.2]
            exact Finset.mem_univ t
          obtain ⟨D, hD, htD⟩ := Finset.mem_biUnion.1 htcover
          have hDB : D ≠ B := by
            intro hDB
            exact (Finset.mem_sdiff.1 ht).2 (hDB ▸ htD)
          have hpair : P.1 = {B, C} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro E hE
              simp only [Finset.mem_insert, Finset.mem_singleton] at hE
              rcases hE with rfl | rfl
              · exact hB
              · exact hC
            · simp [P.2.1, hne.symm]
          have hDC : D = C := by
            have : D ∈ ({B, C} : Finset (Finset (Fin 4))) := by
              simpa [hpair] using hD
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left hDB
          simpa [hDC] using htD
      ext C
      constructor
      · intro hC
        by_cases hCB : C = B
        · simp [mk, hCB]
        · simp [mk, hother C hC hCB]
      · intro hC
        simp only [mk, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact hB
        · have hcardP : P.1.card = 2 := P.2.1
          obtain ⟨C0, hC0, hneC0⟩ := Finset.exists_mem_ne (by omega : 1 < P.1.card) B
          have : C0 = Finset.univ \ B := hother C0 hC0 hneC0
          simpa [this] using hC0
    have hzcases : z = 1 ∨ z = 2 ∨ z = 3 := by
      fin_cases z <;> simp_all
    rcases hzcases with rfl | rfl | rfl
    · left
      apply Subtype.ext
      simp [P0, hPmk, hBz, p01]
    · right; left
      apply Subtype.ext
      simp [P1, hPmk, hBz, p02]
    · right; right
      apply Subtype.ext
      simp [P2, hPmk, hBz, p03]
  have hne01 : P0 ≠ P1 := by
    intro h
    have hp : p01 ∈ P0.1 := by simp [P0, mk]
    have : p01 ∈ P1.1 := by simpa [h] using hp
    simp only [P1, mk, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact (by decide : p01 ≠ p02) h1
    · have : (0 : Fin 4) ∈ Finset.univ \ p02 := by
        rw [← h1]
        simp [p01]
      simp [p02] at this
  have hne02 : P0 ≠ P2 := by
    intro h
    have hp : p01 ∈ P0.1 := by simp [P0, mk]
    have : p01 ∈ P2.1 := by simpa [h] using hp
    simp only [P2, mk, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact (by decide : p01 ≠ p03) h1
    · have : (0 : Fin 4) ∈ Finset.univ \ p03 := by
        rw [← h1]
        simp [p01]
      simp [p03] at this
  have hne12 : P1 ≠ P2 := by
    intro h
    have hp : p02 ∈ P1.1 := by simp [P1, mk]
    have : p02 ∈ P2.1 := by simpa [h] using hp
    simp only [P2, mk, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact (by decide : p02 ≠ p03) h1
    · have : (0 : Fin 4) ∈ Finset.univ \ p03 := by
        rw [← h1]
        simp [p02]
      simp [p03] at this
  have huniv : (Finset.univ : Finset (UniformPartition 4 2 2)) = {P0, P1, P2} := by
    ext P
    simp [hclass P]
  rw [← Finset.card_univ, huniv]
  simp [hne01, hne02, hne12]

/-- The diagonal case $a = b = 2$. -/
@[category test, AMS 5 20]
theorem foulkes_conjecture_two_two :
    ∃ φ : foulkesModule 4 2 2 →ₗ[ℂ] foulkesModule 4 2 2,
      Function.Injective φ ∧
        ∀ (σ : Equiv.Perm (Fin 4)) (f : foulkesModule 4 2 2), φ (σ • f) = σ • φ f :=
  foulkes_conjecture_diag 2

/--
Foulkes's conjecture. For $1 \le a \le b$ there is an injective $S_{ab}$-equivariant linear map
from the permutation module on partitions into $a$ blocks of size $b$ to the permutation module
on partitions into $b$ blocks of size $a$.
-/
@[category research open, AMS 5 20]
theorem foulkes_conjecture :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ∃ φ : foulkesModule (a * b) a b →ₗ[ℂ] foulkesModule (a * b) b a,
        Function.Injective φ ∧
          ∀ (σ : Equiv.Perm (Fin (a * b))) (f : foulkesModule (a * b) a b),
            φ (σ • f) = σ • φ f := by
  sorry

end FoulkesConjecture
