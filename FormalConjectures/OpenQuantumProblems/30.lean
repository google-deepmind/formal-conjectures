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
# Open Quantum Problem 30: Asymptotic Version of Birkhoff's Theorem

By Birkhoff's theorem, every doubly stochastic matrix is a convex combination of permutation
matrices. In quantum information theory, the analogue of a doubly stochastic matrix is a *doubly
stochastic quantum channel* (a unital, completely positive, trace-preserving linear map
$T : M_d(\mathbb{C}) \to M_d(\mathbb{C})$), and the analogues of permutation matrices are the
unitarily implemented channels $\operatorname{Ad}_U(X) = U X U^\dagger$ for unitary
$U \in U(d)$. A convex combination of unitary channels is called a *mixed-unitary* (or
*random-unitary* / *Birkhoff*) channel.

Landau and Streater (1993) showed that every doubly stochastic qubit channel ($d = 2$) is
mixed-unitary (`oqp_30.variants.qubit_exact`), whereas the direct quantum analogue of Birkhoff's
theorem fails already in dimension $d = 3$ (`oqp_30.variants.exact_fails_dim_three`).

**Problem:** For a doubly stochastic channel $T$ on $M_d(\mathbb{C})$, let its *Birkhoff defect*
be the completely bounded norm distance to the convex hull of unitary channels,
$$d_B(T) := \inf \bigl\{\|T - R\|_{\mathrm{cb}} : R \text{ mixed-unitary}\bigr\},$$
where each matrix algebra carries its $C^*$-algebra ($\ell^2$ operator) norm. Does
$d_B(T^{\otimes n}) \to 0$ as $n \to \infty$ for every doubly stochastic quantum channel $T$?

**Answer: no.** Haagerup and Musat (2011, Section 6) disproved the conjecture by introducing
*factorizable* maps as an intermediate class between mixed-unitary and doubly stochastic channels.
They constructed non-factorizable doubly stochastic channels on $M_d(\mathbb{C})$ for every
$d \ge 3$ (`oqp_30.variants.dim_ge_three`) and proved that the cb-norm distance to the factorizable
maps does not decrease under tensor powers, keeping $d_B(T^{\otimes n})$ bounded away from zero.
Haagerup and Musat (2015) further showed that even factorizable doubly stochastic channels, such
as a Schur multiplier on $M_6(\mathbb{C})$, can fail to be asymptotically mixed-unitary.

## References

- [Open Quantum Problem 30](https://oqp.iqoqi.oeaw.ac.at/asymptotic-version-of-birkhoffs-theorem),
  [Solved Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems), and
  [Formal Conjectures issue #3447](https://github.com/google-deepmind/formal-conjectures/issues/3447).
- U. Haagerup and M. Musat, *Factorization and dilation problems for completely positive maps on
  von Neumann algebras*, Commun. Math. Phys. 303, 555–594 (2011),
  [arXiv:1009.0778](https://arxiv.org/abs/1009.0778).
- U. Haagerup and M. Musat, *An asymptotic property of factorizable completely positive maps and
  the Connes embedding problem*, Commun. Math. Phys. 338, 721–752 (2015),
  [arXiv:1408.6476](https://arxiv.org/abs/1408.6476).
- L. J. Landau and R. F. Streater, *On Birkhoff's theorem for doubly stochastic completely
  positive maps of matrix algebras*, Linear Algebra Appl. 193, 107–127 (1993).
- M. Gregoratti and R. F. Werner, *Quantum lost and found*, J. Mod. Opt. 50, 915–933 (2003),
  [arXiv:quant-ph/0209025](https://arxiv.org/abs/quant-ph/0209025).
- J. A. Smolin, F. Verstraete and A. Winter, *Entanglement of assistance and multipartite state
  distillation*, Phys. Rev. A 72, 052317 (2005),
  [arXiv:quant-ph/0505038](https://arxiv.org/abs/quant-ph/0505038).
- A. Winter, *On environment-assisted capacities of quantum channels* (2005),
  [arXiv:quant-ph/0507045](https://arxiv.org/abs/quant-ph/0507045).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace OpenQuantumProblem30

noncomputable section

variable {I : Type*}

/- ### Quantum channels and doubly stochastic maps -/

/-- A linear map on the matrix algebra $M_I(\mathbb{C})$. -/
abbrev Channel (I : Type*) := Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ

/-- The Choi matrix of a linear map $\Phi : M_I(\mathbb{C}) \to M_I(\mathbb{C})$, whose
$(i, j)$-block is $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq I] (Φ : Channel I) : Matrix (I × I) (I × I) ℂ :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- Complete positivity of a linear map on $M_I(\mathbb{C})$, via Choi's criterion that its Choi
matrix is positive semidefinite. -/
def IsCompletelyPositive [DecidableEq I] (Φ : Channel I) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map on $M_I(\mathbb{C})$ is trace-preserving if
$\operatorname{tr}(T(X)) = \operatorname{tr}(X)$ for all $X \in M_I(\mathbb{C})$. -/
def IsTracePreserving [Fintype I] (T : Channel I) : Prop :=
  ∀ X, (T X).trace = X.trace

/-- A linear map on $M_I(\mathbb{C})$ is unital if $T(I) = I$. -/
def IsUnital [DecidableEq I] (T : Channel I) : Prop :=
  T 1 = 1

/-- A doubly stochastic (unital, completely positive, trace-preserving) quantum channel on
$M_I(\mathbb{C})$. -/
def IsDoublyStochastic [Fintype I] [DecidableEq I] (T : Channel I) : Prop :=
  IsCompletelyPositive T ∧ IsTracePreserving T ∧ IsUnital T

/- ### Unitary and mixed-unitary channels -/

/-- The unitary conjugation map $\operatorname{Ad}_U(X) = U X U^\dagger$. -/
def unitaryChannel [Fintype I] (U : Matrix I I ℂ) : Channel I where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- A channel on $M_I(\mathbb{C})$ is mixed-unitary (a Birkhoff channel) if it is a finite convex
combination $\sum_j p_j \operatorname{Ad}_{U_j}$ of unitarily implemented channels. -/
def IsMixedUnitary [Fintype I] [DecidableEq I] (T : Channel I) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix I I ℂ),
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
    (∀ j, U j ∈ Matrix.unitaryGroup I ℂ) ∧
    T = ∑ j, (p j : ℂ) • unitaryChannel (U j)

/- ### Tensor powers and completely bounded norm -/

/-- The $n$-fold Kronecker product $\bigotimes_{k=1}^n X_k$ as a matrix indexed by
$\mathrm{Fin}\,n \to I$. -/
def tensorProd {n : ℕ} (X : Fin n → Matrix I I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun a b ↦ ∏ k : Fin n, X k (a k) (b k)

/-- The $n$-fold tensor power $T^{\otimes n}$ of a linear map $T$ on $M_I(\mathbb{C})$, acting on
$M_{I^n}(\mathbb{C})$ via $T^{\otimes n}\!\left(\bigotimes_{k=1}^n X_k\right) =
\bigotimes_{k=1}^n T(X_k)$. -/
def tensorPower [Fintype I] [DecidableEq I] (T : Channel I) (n : ℕ) :
    Channel (Fin n → I) where
  toFun X a b :=
    ∑ f : Fin n → I, ∑ g : Fin n → I,
      X f g * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k)
  map_add' X Y := by
    ext a b
    change (∑ f : Fin n → I, ∑ g : Fin n → I,
        (X f g + Y f g) * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k)) =
      (∑ f : Fin n → I, ∑ g : Fin n → I,
        X f g * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k)) +
      (∑ f : Fin n → I, ∑ g : Fin n → I,
        Y f g * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k))
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    change (∑ f : Fin n → I, ∑ g : Fin n → I,
        (c * X f g) * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k)) =
      c * (∑ f : Fin n → I, ∑ g : Fin n → I,
        X f g * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k))
    simp [Finset.mul_sum, mul_assoc]

/-- The amplification $\operatorname{id}_{M_k(\mathbb{C})} \otimes \Phi$ acting blockwise on
$M_k(M_I(\mathbb{C})) \cong M_{\mathrm{Fin}\,k \times I}(\mathbb{C})$. -/
def amplify (k : ℕ) (Φ : Channel I) : Channel (Fin k × I) where
  toFun X i j := Φ (fun r s ↦ X (i.1, r) (j.1, s)) i.2 j.2
  map_add' X Y := by
    ext ⟨p, a⟩ ⟨q, b⟩
    exact congrFun (congrFun (map_add Φ _ _) a) b
  map_smul' c X := by
    ext ⟨p, a⟩ ⟨q, b⟩
    exact congrFun (congrFun (map_smul Φ c _) a) b

/-- The completely bounded norm $\|\Phi\|_{\mathrm{cb}} =
\sup_{k \in \mathbb{N}} \|\operatorname{id}_{M_k(\mathbb{C})} \otimes \Phi\|$, where each matrix
algebra carries its $C^*$-algebra ($\ell^2$ operator) norm. -/
def cbNorm [Fintype I] [DecidableEq I] (Φ : Channel I) : ℝ :=
  ⨆ k : ℕ, ‖LinearMap.toContinuousLinearMap (amplify k Φ)‖

/-- The Birkhoff defect $d_B(T) = \inf \{ \|T - R\|_{\mathrm{cb}} : R \text{ mixed-unitary} \}$,
measuring the cb-norm distance from $T$ to the convex hull of unitary channels. -/
def birkhoffDefect [Fintype I] [DecidableEq I] (T : Channel I) : ℝ :=
  sInf { r : ℝ | ∃ R : Channel I, IsMixedUnitary R ∧ r = cbNorm (T - R) }

/-- A channel $T$ on $M_I(\mathbb{C})$ is asymptotically mixed-unitary if its Birkhoff defect
under tensor powers satisfies $d_B(T^{\otimes n}) \to 0$ as $n \to \infty$. -/
def AsymptoticallyMixedUnitary [Fintype I] [DecidableEq I] (T : Channel I) : Prop :=
  Filter.Tendsto (fun n ↦ birkhoffDefect (tensorPower T n)) Filter.atTop (nhds 0)

/- ### Basic API and sanity checks -/

/-- The matrix transpose map on $M_2(\mathbb{C})$ is not completely positive. -/
@[category test, AMS 15 81]
theorem not_isCompletelyPositive_transpose :
    ¬ IsCompletelyPositive
      ({ toFun := Matrix.transpose,
         map_add' := Matrix.transpose_add,
         map_smul' := Matrix.transpose_smul } : Channel (Fin 2)) := by
  intro h
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hv := h.re_dotProduct_nonneg v
  norm_num [choiMatrix, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.single_apply, v] at hv

/-- Conjugation by the identity matrix is the identity channel. -/
@[category test, AMS 15 81]
theorem unitaryChannel_one [Fintype I] [DecidableEq I] :
    unitaryChannel (1 : Matrix I I ℂ) = LinearMap.id := by
  ext X i j
  simp [unitaryChannel]

/-- Every unitarily implemented channel is doubly stochastic. -/
@[category API, AMS 15 46 81]
theorem unitaryChannel_isDoublyStochastic [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    IsDoublyStochastic (unitaryChannel U) := by
  refine ⟨?_, ?_, ?_⟩
  · have hchoi : choiMatrix (unitaryChannel U) =
        vecMulVec (fun p : I × I ↦ U p.2 p.1) (star (fun p : I × I ↦ U p.2 p.1)) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [choiMatrix, unitaryChannel, vecMulVec, Matrix.mul_apply, Matrix.single_apply, ite_and]
    rw [IsCompletelyPositive, hchoi]
    exact posSemidef_vecMulVec_self_star _
  · intro X
    change (U * X * Uᴴ).trace = X.trace
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
  · change U * 1 * Uᴴ = 1
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU]

/-- Every unitarily implemented channel is mixed-unitary. -/
@[category API, AMS 15 46 81]
theorem isMixedUnitary_unitaryChannel [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    IsMixedUnitary (unitaryChannel U) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ U, fun _ ↦ zero_le_one, by simp, fun _ ↦ hU, by simp⟩

/-- The identity channel is mixed-unitary. -/
@[category test, AMS 15 46 81]
theorem isMixedUnitary_id [Fintype I] [DecidableEq I] :
    IsMixedUnitary (LinearMap.id : Channel I) := by
  rw [← unitaryChannel_one]
  exact isMixedUnitary_unitaryChannel (Submonoid.one_mem _)

/-- The identity channel is doubly stochastic. -/
@[category test, AMS 15 46 81]
theorem isDoublyStochastic_id [Fintype I] [DecidableEq I] :
    IsDoublyStochastic (LinearMap.id : Channel I) := by
  rw [← unitaryChannel_one]
  exact unitaryChannel_isDoublyStochastic (Submonoid.one_mem _)

/-- Every mixed-unitary channel is doubly stochastic. -/
@[category API, AMS 15 46 81]
theorem IsMixedUnitary.isDoublyStochastic [Fintype I] [DecidableEq I]
    {T : Channel I} (hT : IsMixedUnitary T) : IsDoublyStochastic T := by
  obtain ⟨m, p, U, hp, hsum, hU, rfl⟩ := hT
  have hsumC : (∑ j, (p j : ℂ)) = 1 := by exact_mod_cast hsum
  refine ⟨?_, ?_, ?_⟩
  · have hchoi : choiMatrix (∑ j, (p j : ℂ) • unitaryChannel (U j)) =
        ∑ j, (p j : ℂ) • choiMatrix (unitaryChannel (U j)) := by
      ext i j
      simp [choiMatrix, LinearMap.sum_apply, Matrix.sum_apply]
    rw [IsCompletelyPositive, hchoi]
    exact posSemidef_sum _ fun j _ ↦
      (unitaryChannel_isDoublyStochastic (hU j)).1.smul (Complex.zero_le_real.mpr (hp j))
  · intro X
    have htr : ∀ j, (unitaryChannel (U j) X).trace = X.trace :=
      fun j ↦ (unitaryChannel_isDoublyStochastic (hU j)).2.1 X
    simp [LinearMap.sum_apply, Matrix.trace_sum, Matrix.trace_smul, htr, ← Finset.sum_mul, hsumC]
  · have hun : ∀ j, unitaryChannel (U j) 1 = 1 :=
      fun j ↦ (unitaryChannel_isDoublyStochastic (hU j)).2.2
    simp [IsUnital, LinearMap.sum_apply, hun, ← Finset.sum_smul, hsum]

/-- Entrywise evaluation of the tensor power $T^{\otimes n}$. -/
@[category API, AMS 15 81]
theorem tensorPower_apply [Fintype I] [DecidableEq I] (T : Channel I) (n : ℕ)
    (X : Matrix (Fin n → I) (Fin n → I) ℂ) (a b : Fin n → I) :
    tensorPower T n X a b =
      ∑ f : Fin n → I, ∑ g : Fin n → I,
        X f g * ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k) :=
  rfl

/-- On an elementary matrix unit $E_{f,g}$, the tensor power acts factorwise. -/
@[category API, AMS 15 81]
theorem tensorPower_single [Fintype I] [DecidableEq I] (T : Channel I) (n : ℕ)
    (f g a b : Fin n → I) :
    tensorPower T n (Matrix.single f g 1) a b =
      ∏ k : Fin n, T (Matrix.single (f k) (g k) 1) (a k) (b k) := by
  rw [tensorPower_apply]
  simp [Matrix.single_apply, ite_and]

/-- The tensor power satisfies $T^{\otimes n}\!\left(\bigotimes_{k=1}^n X_k\right) =
\bigotimes_{k=1}^n T(X_k)$ on all simple tensors. -/
@[category API, AMS 15 81]
theorem tensorPower_tensorProd [Fintype I] [DecidableEq I] (T : Channel I) {n : ℕ}
    (X : Fin n → Matrix I I ℂ) :
    tensorPower T n (tensorProd X) = tensorProd (fun k ↦ T (X k)) := by
  ext a b
  have hX (k : Fin n) : T (X k) (a k) (b k) =
      ∑ i : I, ∑ j : I, X k i j * T (Matrix.single i j 1) (a k) (b k) := by
    have hdecomp : X k = ∑ i : I, ∑ j : I, X k i j • Matrix.single i j (1 : ℂ) := by
      simpa [Matrix.smul_single] using matrix_eq_sum_single (X k)
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [tensorPower_apply]
  simp only [tensorProd, hX]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]

/-- Any tensor power of the identity channel is the identity channel. -/
@[category test, AMS 15 81]
theorem tensorPower_id [Fintype I] [DecidableEq I] (n : ℕ) :
    tensorPower (LinearMap.id : Channel I) n = LinearMap.id := by
  ext X a b
  have hprod (f g : Fin n → I) :
      (∏ k : Fin n, Matrix.single (f k) (g k) (1 : ℂ) (a k) (b k)) =
        if f = a ∧ g = b then 1 else 0 := by
    by_cases h : f = a ∧ g = b
    · rcases h with ⟨rfl, rfl⟩
      simp [Matrix.single]
    · simp only [h, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, ¬ (f k = a k ∧ g k = b k) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.single, hk])
  rw [tensorPower_apply]
  simp [hprod, ite_and]

/-- Amplifying the zero map gives the zero map. -/
@[category API, AMS 15 46 81]
theorem amplify_zero (k : ℕ) : amplify k (0 : Channel I) = 0 := by
  ext X i j
  rfl

/-- Amplifying the identity channel gives the identity channel. -/
@[category test, AMS 15 46 81]
theorem amplify_id (k : ℕ) : amplify k (LinearMap.id : Channel I) = LinearMap.id := by
  ext X i j
  rfl

/-- The amplified operator norms $\lVert \operatorname{id}_{M_k(\mathbb{C})} \otimes \Phi \rVert$
are uniformly bounded in $k$, so the supremum defining `cbNorm` is always attained over a
bounded-above set. -/
@[category API, AMS 15 46 47 81]
theorem cbNorm_bddAbove [Fintype I] [DecidableEq I] (Φ : Channel I) :
    BddAbove (Set.range fun k : ℕ ↦ ‖LinearMap.toContinuousLinearMap (amplify k Φ)‖) := by
  refine ⟨∑ i : I, ∑ j : I, ∑ a : I, ∑ b : I, ‖Φ (Matrix.single i j 1) a b‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  let E (r s : I) : Matrix (Fin k × I) (Fin k × I) ℂ :=
    (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Matrix.single r s (1 : ℂ)
  have hunit (r s : I) : ‖E r s‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hterm (t : I) :
        ‖(Matrix.toEuclideanLin (E r s) x) (p, t)‖ ^ 2 =
          if r = t then ‖x (p, s)‖ ^ 2 else 0 := by
      have hval : (Matrix.toEuclideanLin (E r s) x) (p, t) = if r = t then x (p, s) else 0 := by
        simp [E, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
          Matrix.single_apply, ite_and]
      rw [hval]; split_ifs <;> simp
    have hsum : ∑ t : I, ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (E r s)) x)
        (p, t)‖ ^ 2 = ‖x (p, s)‖ ^ 2 :=
      (Finset.sum_congr rfl fun t _ ↦ hterm t).trans (by simp)
    exact hsum.le.trans (Finset.single_le_sum (f := fun t : I ↦ ‖x (p, t)‖ ^ 2)
      (fun t _ ↦ sq_nonneg _) (Finset.mem_univ s))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  have hdecomp : amplify k Φ X = ∑ i : I, ∑ j : I, ∑ a : I, ∑ b : I,
      Φ (Matrix.single i j 1) a b • (E a i * X * E j b) := by
    ext ⟨p, u⟩ ⟨q, v⟩
    let M : Matrix I I ℂ := fun r s ↦ X (p, r) (q, s)
    have hM : M = ∑ i : I, ∑ j : I, X (p, i) (q, j) • Matrix.single i j (1 : ℂ) := by
      simpa [M, Matrix.smul_single] using matrix_eq_sum_single M
    change Φ M u v = _
    conv_lhs =>
      rw [hM]; simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp [E, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.single_apply, ite_and, mul_comm]
  change ‖amplify k Φ X‖ ≤ _
  rw [hdecomp]
  simp_rw [Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ ↦ ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [norm_smul]
  gcongr
  calc ‖E a i * X * E j b‖
      ≤ ‖E a i‖ * ‖X‖ * ‖E j b‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖X‖ * 1 := by gcongr; exact hunit a i; exact hunit j b
    _ = ‖X‖ := by ring

/-- Every amplification operator norm is bounded above by the completely bounded norm. -/
@[category API, AMS 46 47 81]
theorem le_cbNorm [Fintype I] [DecidableEq I] (Φ : Channel I) (k : ℕ) :
    ‖LinearMap.toContinuousLinearMap (amplify k Φ)‖ ≤ cbNorm Φ :=
  le_ciSup (cbNorm_bddAbove Φ) k

/-- The completely bounded norm is always nonnegative. -/
@[category API, AMS 46 47 81]
theorem cbNorm_nonneg [Fintype I] [DecidableEq I] (Φ : Channel I) : 0 ≤ cbNorm Φ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- The completely bounded norm of the zero map is zero. -/
@[category test, AMS 46 47 81]
theorem cbNorm_zero [Fintype I] [DecidableEq I] : cbNorm (0 : Channel I) = 0 := by
  simp [cbNorm, amplify_zero]

/-- On any nonempty index type, the identity channel has completely bounded norm $1$. -/
@[category test, AMS 46 47 81]
theorem cbNorm_id [Fintype I] [DecidableEq I] [Nonempty I] :
    cbNorm (LinearMap.id : Channel I) = 1 := by
  have hid (k : ℕ) :
      LinearMap.toContinuousLinearMap (amplify k (LinearMap.id : Channel I)) =
        ContinuousLinearMap.id ℂ (Matrix (Fin k × I) (Fin k × I) ℂ) := by
    ext X i j
    rfl
  have hnorm (k : ℕ) :
      ‖LinearMap.toContinuousLinearMap (amplify k (LinearMap.id : Channel I))‖ ≤ 1 := by
    rw [hid]
    exact ContinuousLinearMap.norm_id_le
  refine le_antisymm (ciSup_le hnorm) ?_
  calc (1 : ℝ) = ‖LinearMap.toContinuousLinearMap (amplify 1 (LinearMap.id : Channel I))‖ := by
        rw [hid, ContinuousLinearMap.norm_id]
    _ ≤ cbNorm (LinearMap.id : Channel I) := le_cbNorm _ 1

/-- The Birkhoff defect of any channel is nonnegative. -/
@[category API, AMS 46 47 81]
theorem birkhoffDefect_nonneg [Fintype I] [DecidableEq I] (T : Channel I) :
    0 ≤ birkhoffDefect T :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ cbNorm_nonneg _

/-- Every mixed-unitary channel has Birkhoff defect zero. -/
@[category API, AMS 46 47 81]
theorem IsMixedUnitary.birkhoffDefect_eq_zero [Fintype I] [DecidableEq I]
    {T : Channel I} (hT : IsMixedUnitary T) : birkhoffDefect T = 0 := by
  refine le_antisymm ?_ (birkhoffDefect_nonneg T)
  refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ cbNorm_nonneg _⟩ ?_
  exact ⟨T, hT, by simp [cbNorm_zero]⟩

/-- A channel is asymptotically mixed-unitary if and only if for every $\varepsilon > 0$, all
sufficiently large tensor powers $T^{\otimes n}$ lie within cb-norm distance $\varepsilon$ of a
mixed-unitary channel. -/
@[category API, AMS 46 47 81]
theorem asymptoticallyMixedUnitary_iff [Fintype I] [DecidableEq I] (T : Channel I) :
    AsymptoticallyMixedUnitary T ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ R : Channel (Fin n → I),
        IsMixedUnitary R ∧ cbNorm (tensorPower T n - R) < ε := by
  rw [AsymptoticallyMixedUnitary, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : birkhoffDefect (tensorPower T n) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (birkhoffDefect_nonneg _)] using hN n hn
    have hne : { r : ℝ | ∃ R : Channel (Fin n → I),
        IsMixedUnitary R ∧ r = cbNorm (tensorPower T n - R) }.Nonempty :=
      ⟨_, LinearMap.id, isMixedUnitary_id, rfl⟩
    have hbdd : BddBelow { r : ℝ | ∃ R : Channel (Fin n → I),
        IsMixedUnitary R ∧ r = cbNorm (tensorPower T n - R) } :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ cbNorm_nonneg _⟩
    obtain ⟨r, ⟨R, hR, rfl⟩, hr⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨R, hR, hr⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨R, hR, hlt⟩ := hN n hn
    have hle : birkhoffDefect (tensorPower T n) ≤ cbNorm (tensorPower T n - R) :=
      csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ cbNorm_nonneg _⟩ ⟨R, hR, rfl⟩
    simpa [Real.dist_eq, abs_of_nonneg (birkhoffDefect_nonneg _)] using lt_of_le_of_lt hle hlt

/-- The identity channel is asymptotically mixed-unitary. -/
@[category test, AMS 46 47 81]
theorem asymptoticallyMixedUnitary_id [Fintype I] [DecidableEq I] :
    AsymptoticallyMixedUnitary (LinearMap.id : Channel I) := by
  simp only [AsymptoticallyMixedUnitary, tensorPower_id, isMixedUnitary_id.birkhoffDefect_eq_zero]
  exact tendsto_const_nhds

/- ### The problem and known results -/

/--
**Open Quantum Problem 30 (Asymptotic Version of Birkhoff's Theorem).**
Does every doubly stochastic quantum channel $T$ on $M_d(\mathbb{C})$ satisfy
$d_B(T^{\otimes n}) \to 0$ as $n \to \infty$?

No. Haagerup and Musat (2011) disproved the conjecture by constructing non-factorizable doubly
stochastic channels on $M_d(\mathbb{C})$ for every $d \ge 3$ whose tensor powers stay bounded away
from the convex hull of unitary channels in cb-norm.
-/
@[category research solved, question, AMS 46 47 81]
theorem oqp_30 :
    ¬ ∀ (d : ℕ) [NeZero d] (T : Channel (Fin d)),
      IsDoublyStochastic T → AsymptoticallyMixedUnitary T := by
  sorry

/--
Haagerup and Musat (2011) proved that for every dimension $d \ge 3$, there exists a doubly
stochastic quantum channel on $M_d(\mathbb{C})$ that is not asymptotically mixed-unitary.
-/
@[category research solved, AMS 46 47 81]
theorem oqp_30.variants.dim_ge_three (d : ℕ) (hd : 3 ≤ d) :
    ∃ T : Channel (Fin d), IsDoublyStochastic T ∧ ¬ AsymptoticallyMixedUnitary T := by
  sorry

/--
Landau and Streater (1993) proved that in dimension $d = 2$, every doubly stochastic qubit channel
is already a convex combination of unitary channels.
-/
@[category research solved, AMS 15 46 81]
theorem oqp_30.variants.qubit_exact (T : Channel (Fin 2)) (hT : IsDoublyStochastic T) :
    IsMixedUnitary T := by
  sorry

/--
Landau and Streater (1993) showed that the direct (single-copy) quantum Birkhoff theorem fails in
dimension $d = 3$: there exists a doubly stochastic channel on $M_3(\mathbb{C})$ that is not
mixed-unitary.
-/
@[category research solved, AMS 15 46 81]
theorem oqp_30.variants.exact_fails_dim_three :
    ∃ T : Channel (Fin 3), IsDoublyStochastic T ∧ ¬ IsMixedUnitary T := by
  sorry

end

end OpenQuantumProblem30
