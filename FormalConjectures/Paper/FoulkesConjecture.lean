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

The conjecture is known for $a \le 6$, for large $b$ by Brion [Bri93], and for
$b \ge (a-1)^2$ by Sra [Sra26]. The cases $a = 7, 8, 9$ have been claimed in a recent preprint
by Peng [Pen26] (not yet independently verified by a human). The conjecture remains open for
general $a \le b$.

*References:*
- [Fou50] H. O. Foulkes, *Concomitants of the quintic and sextic up to degree four in the
  coefficients of the ground form*, J. London Math. Soc. **25** (1950), 205–209.
- [Bri93] M. Brion, *Stable properties of plethysm: on two conjectures of Foulkes*,
  Manuscripta Math. **80** (1993), 347–371.
- [Sra26] S. Sra, *The $q$-Foulkes problem III: On Foulkes' conjecture with a graded inner
  factor*, [preprint](https://suvrit.github.io/papers/qfoulkes3/), 2026.
- [Pen26] Peng, *Foulkes' conjecture for $a \le 9$*,
  [preprint](https://hexagonmath.org/2612.00293v2), December 2026.

*AMS classification:* 05E05, 20C30.
-/

@[expose] public section

namespace FoulkesConjecture

/-- A partition of `Fin n` into `a` blocks of cardinality `b`, represented via `Finpartition`. -/
def IsUniformPartition (n a b : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  P.parts.card = a ∧ ∀ B ∈ P.parts, B.card = b

/-- The type of uniform partitions of `Fin n` into `a` blocks of size `b`. -/
abbrev UniformPartition (n a b : ℕ) :=
  {P : Finpartition (Finset.univ : Finset (Fin n)) // IsUniformPartition n a b P}

variable {n a b : ℕ}

/-- The order isomorphism on `Finset (Fin n)` induced by a permutation `σ`. -/
def permFinsetOrderIso (σ : Equiv.Perm (Fin n)) : Finset (Fin n) ≃o Finset (Fin n) where
  toEquiv := Equiv.finsetCongr σ
  map_rel_iff' := by
    intro s t
    simp [Equiv.finsetCongr_apply]

@[category API, AMS 5 20, simp]
lemma permFinsetOrderIso_univ (σ : Equiv.Perm (Fin n)) :
    permFinsetOrderIso σ Finset.univ = Finset.univ := by
  ext x
  simp [permFinsetOrderIso]

/-- The image of a uniform partition under a permutation of the ground set, via
`Finpartition.map`. -/
def mapPartition (σ : Equiv.Perm (Fin n)) (P : UniformPartition n a b) :
    UniformPartition n a b :=
  ⟨(P.1.map (permFinsetOrderIso σ)).copy (permFinsetOrderIso_univ σ), by
    refine ⟨?_, ?_⟩
    · dsimp [Finpartition.copy]
      simpa using P.2.1
    · intro B hB
      dsimp [Finpartition.copy] at hB
      simp only [Finset.mem_map] at hB
      obtain ⟨C, hC, rfl⟩ := hB
      simpa [permFinsetOrderIso, Equiv.finsetCongr_apply] using P.2.2 C hC⟩

@[category API, AMS 5 20]
lemma mapPartition_one (P : UniformPartition n a b) :
    mapPartition (1 : Equiv.Perm (Fin n)) P = P := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  dsimp [mapPartition, Finpartition.copy]
  have h1 : permFinsetOrderIso (1 : Equiv.Perm (Fin n)) = OrderIso.refl _ := by
    ext s x
    simp [permFinsetOrderIso, Equiv.finsetCongr_apply]
    rfl
  simp [h1]
  rfl

@[category API, AMS 5 20]
lemma mapPartition_mul (σ τ : Equiv.Perm (Fin n)) (P : UniformPartition n a b) :
    mapPartition (σ * τ) P = mapPartition σ (mapPartition τ P) := by
  apply Subtype.ext
  apply Finpartition.ext
  ext B
  dsimp [mapPartition, Finpartition.copy]
  simp only [Finset.mem_map, permFinsetOrderIso]
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨Equiv.finsetCongr τ C, ⟨C, hC, rfl⟩, ?_⟩
    ext x
    simp [Equiv.finsetCongr_apply]
    rfl
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    refine ⟨C, hC, ?_⟩
    ext x
    simp [Equiv.finsetCongr_apply]
    rfl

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
    change f ((σ * τ)⁻¹ • P) = f (τ⁻¹ • (σ⁻¹ • P))
    rw [mul_inv_rev, mul_smul]

/-- The `ℂ`-vector space of functions on uniform partitions of `Fin n` into `a` blocks of size
`b`, carrying the permutation action of `S_n`. -/
abbrev foulkesModule (n a b : ℕ) := UniformPartition n a b → ℂ

/-- The diagonal case $a = b$ of Foulkes's conjecture holds trivially via the identity map. -/
@[category test, AMS 5 20]
theorem foulkes_conjecture_diag (a : ℕ) :
    ∃ φ : foulkesModule (a * a) a a →ₗ[ℂ] foulkesModule (a * a) a a,
      Function.Injective φ ∧
        ∀ (σ : Equiv.Perm (Fin (a * a))) (f : foulkesModule (a * a) a a),
          φ (σ • f) = σ • φ f :=
  ⟨LinearMap.id, Function.injective_id, fun _ _ => rfl⟩

/-- Partitions of `Fin b` into one block of size `b` are unique. -/
@[category API, AMS 5 20]
lemma uniformPartition_one_b_unique (b : ℕ) (P Q : UniformPartition b 1 b) : P = Q := by
  apply Subtype.ext
  apply Finpartition.ext
  have hparts : ∀ R : UniformPartition b 1 b, R.1.parts = {Finset.univ} := by
    intro R
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 R.2.1
    have hcard : B.card = b := R.2.2 B (by simp [hB])
    have hBun : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard)
    simp [hB, hBun]
  rw [hparts P, hparts Q]

/-- Partitions of `Fin b` into `b` blocks of size `1` are unique. -/
@[category API, AMS 5 20]
lemma uniformPartition_b_one_unique (b : ℕ) (P Q : UniformPartition b b 1) : P = Q := by
  apply Subtype.ext
  apply Finpartition.ext
  have hblocks : ∀ R : UniformPartition b b 1,
      R.1.parts = Finset.univ.image fun x : Fin b => {x} := by
    intro R
    ext B
    constructor
    · intro hB
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (R.2.2 B hB)
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx.symm⟩
    · intro hB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨C, hC, hxC⟩ := R.1.exists_mem (Finset.mem_univ x)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (R.2.2 C hC)
      have hxy : x = y := by simpa [hy] using hxC
      simpa [hy, hxy] using hC
  rw [hblocks P, hblocks Q]

/-- The case $a = 1$ of Foulkes's conjecture (for $b \ge 1$). -/
@[category test, AMS 5 20]
theorem foulkes_conjecture_one {b : ℕ} (hb : 1 ≤ b) :
    ∃ φ : foulkesModule b 1 b →ₗ[ℂ] foulkesModule b b 1,
      Function.Injective φ ∧
        ∀ (σ : Equiv.Perm (Fin b)) (f : foulkesModule b 1 b), φ (σ • f) = σ • φ f := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let P0 : UniformPartition b 1 b :=
    ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty, by simp [IsUniformPartition]⟩
  refine ⟨{ toFun := fun f _ => f P0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }, ?_, ?_⟩
  · intro f g h
    ext P
    have hP : P = P0 := uniformPartition_one_b_unique b P P0
    subst hP
    let Q0 : UniformPartition b b 1 :=
      ⟨⊥, by
        refine ⟨?_, ?_⟩
        · simp [Finpartition.parts_bot]
        · intro B hB
          simp only [Finpartition.parts_bot, Finset.mem_map] at hB
          obtain ⟨x, _, rfl⟩ := hB
          simp⟩
    exact congrFun h Q0
  · intro σ f
    ext Q
    change f (σ⁻¹ • P0) = f P0
    rw [uniformPartition_one_b_unique b (σ⁻¹ • P0) P0]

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
