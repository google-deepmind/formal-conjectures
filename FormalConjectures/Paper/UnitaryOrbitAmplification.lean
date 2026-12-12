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
# Unitary-orbit distance under finite matrix amplification

L. W. Marcoux and Y. Zhang, *On Specht's Theorem in UHF C*-algebras*,
[J. Funct. Anal. 280 (2021), §5](https://doi.org/10.1016/j.jfa.2020.108778),
Question 5.4 and Theorems 5.1 and 5.3.

L. W. Marcoux, P. Sarkowicz and Y. Zhang, *Kaplansky's problem and unitary orbits
in matrix amplifications*, [Corollary 3.5](https://arxiv.org/html/2508.13834v1#S3.SS5).

S. Holden, *Exact orbit distance when one spectrum has two points*,
[Corollary 2](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/ecc57b82bbcb33aa37dd403530669f74bdf2ec30/references/holden-spectral-2026-09-12/SP-09/proof.md#corollary-2).
-/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

@[category API, AMS 15 47]
theorem orbitDist_le (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    orbitDist A B ≤ ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ U

/-- Conjugating both matrices independently gives the same distance between unitary orbits. -/
@[category API, AMS 15 47]
theorem orbitDist_eq_iInf_orbits (A B : Mat ι) :
    orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
      ‖star (P.1 : Mat ι) * A * P.1 - star (P.2 : Mat ι) * B * P.2‖ := by
  let conj := Unitary.conjStarAlgAut ℂ (Mat ι)
  change orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
    ‖(conj P.1).symm A - (conj P.2).symm B‖
  apply le_antisymm
  · refine le_ciInf fun ⟨U, V⟩ ↦ ?_
    calc
      orbitDist A B ≤ ‖A - (conj (V * star U)).symm B‖ := orbitDist_le _ _ _
      _ = ‖conj U ((conj U).symm A - (conj V).symm B)‖ := by
        rw [map_sub, StarAlgEquiv.apply_symm_apply]
        simp only [conj, Unitary.conjStarAlgAut_symm, star_mul, star_star,
          Unitary.conjStarAlgAut_mul_apply]
      _ = _ := StarAlgEquiv.norm_map _ _
  · refine le_ciInf fun V ↦ ?_
    have h := ciInf_le (f := fun P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ ↦
      ‖(conj P.1).symm A - (conj P.2).symm B‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (1, V)
    simpa only [conj, Unitary.conjStarAlgAut_symm_apply, OneMemClass.coe_one,
      star_one, one_mul, mul_one] using h

/-- The distance between two unitary orbits is symmetric. -/
@[category API, AMS 15 47]
theorem orbitDist_comm (A B : Mat ι) : orbitDist A B = orbitDist B A := by
  rw [orbitDist_eq_iInf_orbits, orbitDist_eq_iInf_orbits B A]
  exact (Equiv.prodComm _ _).iInf_congr fun ⟨_, _⟩ ↦ norm_sub_rev _ _

/-- In finite dimensions a unitary actually attains the orbit distance. -/
@[category API, AMS 15 47]
theorem exists_orbitDist_eq [Nonempty ι] (A B : Mat ι) :
    ∃ U : Matrix.unitaryGroup ι ℂ, orbitDist A B = ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ := by
  have hc : IsCompact (unitary (Mat ι) : Set (Mat ι)) := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    apply (Metric.isBounded_closedBall (x := (0 : Mat ι)) (r := (1 : ℝ))).subset
    intro U hU
    simpa only [Metric.mem_closedBall, dist_zero_right] using (CStarRing.norm_of_mem_unitary hU).le
  obtain ⟨U, hU, hmin⟩ := hc.exists_isMinOn ⟨1, (unitary _).one_mem⟩
    (f := fun V : Mat ι ↦ ‖A - star V * B * V‖) (by fun_prop)
  refine ⟨⟨U, hU⟩, le_antisymm (orbitDist_le _ _ ⟨U, hU⟩) ?_⟩
  exact le_ciInf fun V ↦ isMinOn_iff.mp hmin _ V.property

/-- Two finite matrices have orbit distance zero exactly when they are unitarily similar. -/
@[category API, AMS 15 47]
theorem orbitDist_eq_zero_iff [Nonempty ι] (A B : Mat ι) :
    orbitDist A B = 0 ↔ ∃ U : Matrix.unitaryGroup ι ℂ, A = star (U : Mat ι) * B * (U : Mat ι) := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_orbitDist_eq A B
    exact ⟨U, sub_eq_zero.mp (norm_eq_zero.mp (hU.symm.trans h))⟩
  · rintro ⟨U, h⟩
    refine le_antisymm ?_ (le_ciInf fun _ ↦ norm_nonneg _)
    simpa only [← h, sub_self, norm_zero] using orbitDist_le A B U

/-- Repeating a matrix in $k$ diagonal blocks as a unital star-algebra homomorphism. -/
def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z := by
    change Matrix.blockDiagonal (fun _ : Fin k ↦ algebraMap ℂ (Mat ι) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

@[category API, AMS 15]
theorem amplify_injective (k : ℕ) [NeZero k] : Function.Injective (amplify (ι := ι) k) := by
  intro A B h
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) = Matrix.blockDiagonal (fun _ : Fin k ↦ B) at h
  exact congrFun (Matrix.blockDiagonal_injective h) 0

/-- Finite nonempty block repetition preserves the spectral norm. -/
@[category API, AMS 15 47]
theorem norm_amplify (k : ℕ) [NeZero k] (A : Mat ι) : ‖amplify k A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (amplify k) (amplify_injective k) A

/-- Repeating the same conjugating unitary gives an upper bound for the enlarged orbit distance. -/
@[category API, AMS 15 47]
theorem orbitDist_amplify_le (k : ℕ) [NeZero k] (A B : Mat ι) :
    orbitDist (amplify k A) (amplify k B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  let φ := amplify (ι := ι) k
  have hu : φ (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
    ⟨by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.1,
      by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.2⟩
  calc
    _ ≤ ‖φ A - star (φ (U : Mat ι)) * φ B * φ (U : Mat ι)‖ := orbitDist_le _ _ ⟨_, hu⟩
    _ = ‖φ (A - star (U : Mat ι) * B * (U : Mat ι))‖ := by rw [map_sub, map_mul, map_mul, map_star]
    _ = _ := norm_amplify k _

/-- The intertwining residual has the same norm as the difference after unitary conjugation. -/
@[category API, AMS 15 47]
theorem norm_intertwiner (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    ‖B * (U : Mat ι) - U * A‖ = ‖A - star (U : Mat ι) * B * U‖ := by
  calc
    _ = ‖(U : Mat ι) * (star (U : Mat ι) * B * U - A)‖ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, U.property.2, one_mul]
    _ = _ := (CStarRing.norm_coe_unitary_mul _ _).trans (norm_sub_rev _ _)

/-- Amplification preserves the orbit distance exactly when every amplified unitary
admits a unitary on the original space with no larger intertwining residual. -/
@[category API, AMS 15 47]
theorem orbitDist_amplify_eq_iff_intertwiner [Nonempty ι] (k : ℕ) [NeZero k] (A B : Mat ι) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B ↔
      ∀ W : Matrix.unitaryGroup (ι × Fin k) ℂ, ∃ U : Matrix.unitaryGroup ι ℂ,
        ‖B * (U : Mat ι) - U * A‖ ≤ ‖amplify k B * W - W * amplify k A‖ := by
  constructor
  · intro h W
    obtain ⟨U, hU⟩ := exists_orbitDist_eq A B
    refine ⟨U, ?_⟩
    rw [norm_intertwiner, norm_intertwiner, ← hU, ← h]
    exact orbitDist_le _ _ W
  · intro h
    refine le_antisymm (orbitDist_amplify_le ..) (le_ciInf fun W ↦ ?_)
    obtain ⟨U, hU⟩ := h W
    rw [norm_intertwiner, norm_intertwiner] at hU
    exact (orbitDist_le A B U).trans hU

/-- A scalar matrix has a singleton unitary orbit. -/
@[category API, AMS 15]
theorem orbitDist_scalar (A : Mat ι) (z : ℂ) :
    orbitDist A (algebraMap ℂ (Mat ι) z) = ‖A - algebraMap ℂ (Mat ι) z‖ := by
  have h (U : Matrix.unitaryGroup ι ℂ) :
      star (U : Mat ι) * algebraMap ℂ (Mat ι) z * U = algebraMap ℂ (Mat ι) z := by
    rw [← Algebra.commutes z (star (U : Mat ι)), mul_assoc,
      Unitary.star_mul_self_of_mem U.property, mul_one]
  simp [orbitDist, h]

/-- Question 5.4 holds whenever the second matrix is scalar, for every first matrix. -/
@[category API, AMS 15 47]
theorem orbitDist_amplify_scalar (k : ℕ) [NeZero k] (A : Mat ι) (z : ℂ) :
    orbitDist (amplify k A) (amplify k (algebraMap ℂ (Mat ι) z)) =
      orbitDist A (algebraMap ℂ (Mat ι) z) := by
  have hz : amplify k (algebraMap ℂ (Mat ι) z) = algebraMap ℂ (Mat (ι × Fin k)) z :=
    (amplify (ι := ι) k).commutes z
  rw [hz, orbitDist_scalar, orbitDist_scalar, ← hz, ← map_sub, norm_amplify]

/-- Repeating two eigenvalue lists preserves the radii at which they admit a permutation
matching. For real spectra this gives Marcoux, Sarkowicz and Zhang,
[Corollary 3.4](https://arxiv.org/html/2508.13834v1#S3.SS4). -/
@[category API, AMS 15]
theorem exists_perm_match_amplify_iff (k : ℕ) [NeZero k] (a b : ι → ℂ) (r : ℝ) :
    (∃ τ : Equiv.Perm (ι × Fin k), ∀ p, ‖a p.1 - b (τ p).1‖ ≤ r) ↔
      ∃ σ : Equiv.Perm ι, ∀ i, ‖a i - b (σ i)‖ ≤ r := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    let neighbors (i : ι) := Finset.univ.filter fun j ↦ ‖a i - b j‖ ≤ r
    have hall (s : Finset ι) : s.card ≤ (s.biUnion neighbors).card := by
      let copies := (Finset.univ : Finset (Fin k))
      have h : (s ×ˢ copies).map τ.toEmbedding ⊆ s.biUnion neighbors ×ˢ copies := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_biUnion.mpr ⟨q.1, (Finset.mem_product.mp hq).1, ?_⟩
        simpa [neighbors] using hτ q
      apply Nat.le_of_mul_le_mul_right _ (NeZero.pos k)
      simpa [copies] using Finset.card_le_card h
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun i ↦ (Finset.mem_filter.mp (hmem i)).2⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.prodCongr (Equiv.refl _), fun p ↦ hσ p.1⟩

/-- An eigenvalue matching on the repeated lists gives an upper bound for the
one-copy orbit distance between the diagonal matrices. -/
@[category API, AMS 15 47]
theorem orbitDist_diagonal_le_amplified_matching (k : ℕ) [NeZero k] (a b : ι → ℂ)
    (τ : Equiv.Perm (ι × Fin k)) :
    orbitDist (Matrix.diagonal a) (Matrix.diagonal b) ≤
      ‖fun p : ι × Fin k ↦ a p.1 - b (τ p).1‖ := by
  obtain ⟨σ, hσ⟩ := (exists_perm_match_amplify_iff k a b _).mp
    ⟨τ, norm_le_pi_norm (fun p : ι × Fin k ↦ a p.1 - b (τ p).1)⟩
  let P := (σ⁻¹).permMatrix ℂ
  have hP : P ∈ Matrix.unitaryGroup ι ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp [P, Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
  have hdiag : star P * Matrix.diagonal b * P = Matrix.diagonal (b ∘ σ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
  calc
    _ ≤ ‖Matrix.diagonal a - star P * Matrix.diagonal b * P‖ := orbitDist_le _ _ ⟨P, hP⟩
    _ = ‖fun i ↦ a i - b (σ i)‖ := by
      rw [hdiag, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
      rfl
    _ ≤ _ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hσ

/-- In every order at least three, two diagonal matrices with simple, disjoint spectra have
unitary-orbit distance $36$ at every positive copy count. Every permutation of their eigenvalues
has maximum error strictly greater than $36$ in this normalization.
[Construction extending Krause's example](https://github.com/frido22/formal-conjectures/blob/7ea730ba676ad249ce5ccb09a32d2955e988f738/AmplificationProof/KrauseExtension.lean#L111-L169). -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000022&version=1"]
theorem exists_simple_disjoint_spectra_with_matching_gap (n : ℕ) :
    ∃ a b : Fin (3 + n) → ℂ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ k : ℕ, 0 < k →
        orbitDist (amplify k (Matrix.diagonal a)) (amplify k (Matrix.diagonal b)) = 36) ∧
      ∀ σ : Equiv.Perm (Fin (3 + n)), ∃ i, 36 < ‖a i - b (σ i)‖ := by
  sorry

/-- Marcoux and Zhang, Question 5.4. For normal matrices of order $n\ge 3$, does the
operator-norm distance between their unitary orbits stay the same after $k\ge 2$ repetitions? -/
@[category research open, question, AMS 15 47]
theorem unitary_orbit_amplification :
    ∀ n ≥ 3, ∀ k ≥ 2, ∀ A B : Mat (Fin n), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Finite repetition preserves the orbit distance of two normal matrices when each has at most
three distinct eigenvalues, with arbitrary multiplicities.
[Three-eigenvalue statement](https://github.com/frido22/formal-conjectures/blob/4e41c9f7fde66a34126922d1e5828a6c62ccfbd5/AmplificationProof.lean#L31-L36). -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000006&version=1"]
theorem unitary_orbit_amplification.variants.three_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (ha : (spectrum ℂ A).ncard ≤ 3) (hb : (spectrum ℂ B).ncard ≤ 3) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Marcoux and Zhang, Theorem 5.3. Finite repetition preserves the orbit distance of
two normal matrices of order two. -/
@[category research solved, AMS 15 47]
theorem unitary_orbit_amplification.variants.order_two (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 2)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Holden, Corollary 2. Finite repetition preserves the orbit distance of normal matrices
when either matrix has at most two distinct eigenvalues. -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000020&version=1"]
theorem unitary_orbit_amplification.variants.two_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A).ncard ≤ 2 ∨ (spectrum ℂ B).ncard ≤ 2) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Marcoux, Sarkowicz and Zhang, Corollary 3.5. Finite repetition preserves the orbit
distance of self-adjoint matrices of every positive order. -/
@[category research solved, AMS 15 47,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000053"]
theorem unitary_orbit_amplification.variants.selfAdjoint {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Finite repetition preserves the orbit distance when the spectra lie on concentric circles.
This follows from the spectral matching inequality of Bhatia and Holbrook,
[Theorem 3.2](https://doi.org/10.1090/S0002-9939-1985-0787876-5). -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000020&version=1"]
theorem unitary_orbit_amplification.variants.concentric_circles {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c : ℂ) (r s : ℝ) (ha : spectrum ℂ A ⊆ Metric.sphere c r)
    (hb : spectrum ℂ B ⊆ Metric.sphere c s) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Finite repetition preserves the orbit distance when the spectra lie on perpendicular lines.
Translating their intersection to zero and rotating gives the Hermitian and skew-Hermitian
case of Sunder, [Theorem 2](https://doi.org/10.1090/S0002-9939-1982-0643734-5). -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000020&version=1"]
theorem unitary_orbit_amplification.variants.perpendicular_lines {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c u : ℂ) (ha : spectrum ℂ A ⊆ Set.range (fun t : ℝ ↦ c + u * t))
    (hb : spectrum ℂ B ⊆ Set.range (fun t : ℝ ↦ c + u * (Complex.I * t))) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Marcoux and Zhang, Theorem 5.1. Some pairs of complex matrices have strictly closer
unitary orbits after a finite repetition. -/
@[category research solved, AMS 15 47]
theorem unitary_orbit_amplification.variants.strict_decrease :
    ∃ n > 0, ∃ k > 0, ∃ A B : Mat (Fin n),
      orbitDist (amplify k A) (amplify k B) < orbitDist A B := by
  sorry

/-- The orbit distance of two normal matrices of order four is at most $\sqrt{2}$ times their
orbit distance after any positive number of repetitions. -/
@[category research solved, AMS 15 47, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000067"]
theorem unitary_orbit_amplification.variants.order_four_bound (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 4)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ Real.sqrt 2 * orbitDist (amplify k A) (amplify k B) := by
  sorry

end UnitaryOrbitAmplification
