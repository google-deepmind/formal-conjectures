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
# Open Quantum Problem 31: Individual measurement strategies on geometrically uniform states

**Problem:** A finite family of pure quantum states $\{|\psi_0\rangle, \dots, |\psi_{d-1}\rangle\}$
in $\mathbb{C}^n$ is *geometrically uniform* (cyclically symmetric) if there exists a unitary
operator $U$ such that $U|\psi_j\rangle = |\psi_{j+1 \bmod d}\rangle$ for all $j$. Given $N$
identical copies $\{|\psi_0\rangle^{\otimes N}, \dots, |\psi_{d-1}\rangle^{\otimes N}\}$ with
uniform prior $1/d$, an optimal collective measurement across all $N$ copies (which is realized by
the square-root measurement [EF01]) achieves the minimum collective error probability
$p_{\mathrm{coll}}^*(N)$. Without a quantum memory, one must rely on *individual measurement
strategies*, where copies are measured one by one with single-copy POVMs that may adapt based on
previous classical measurement outcomes, yielding optimal error probability $p_{\mathrm{ind}}^*(N)$.

Does every non-orthogonal geometrically uniform pure-state ensemble admit adaptive individual
measurement strategies that asymptotically reach the minimum collective error, in the sense that
$$\lim_{N \to \infty} \frac{p_{\mathrm{ind}}^*(N)}{p_{\mathrm{coll}}^*(N)} = 1?$$

Known results and variants formalized here:
- For $d = 2$ pure states, Acín, Bagan, Baig, Masanes and Muñoz-Tapia [ABBMM05] proved that
  adaptive individual projective measurements (Bayesian updating) achieve the exact collective
  optimum for every number of copies: $p_{\mathrm{ind}}^*(N) = p_{\mathrm{coll}}^*(N)$
  (`individual_measurement_strategies_gu.variants.two_states`). Even fixed (non-adaptive)
  individual measurements achieve the same asymptotic error exponent for $d = 2$
  (`individual_measurement_strategies_gu.variants.fixed_two_states_exponent`).
- Exact finite-$N$ equality fails in general for $d \ge 3$: for the $d = 3$ symmetric qubit
  ("trine") states and $N = 2$ copies, Chitambar and Hsieh [CH13] proved that collective
  measurements strictly outperform all LOCC (and hence all adaptive individual) strategies
  (`individual_measurement_strategies_gu.variants.not_exact_finite`).
- At the coarser level of error exponents, adaptive individual strategies always match the
  multiple quantum Chernoff error exponent [Li16] of collective measurements on pure states:
  $\lim_{N \to \infty} \frac{1}{N} \log (p_{\mathrm{ind}}^*(N) / p_{\mathrm{coll}}^*(N)) = 0$
  (`individual_measurement_strategies_gu.variants.error_exponent`).

*References:*
- Open Quantum Problems, Problem 31:
  <https://oqp.iqoqi.oeaw.ac.at/individual-measurement-strategies-on-geometrically-uniform-states>
- Formal Conjectures issue #3448:
  <https://github.com/google-deepmind/formal-conjectures/issues/3448>
- [EF01] Y. C. Eldar and G. D. Forney Jr., *On quantum detection and the square-root measurement*,
  IEEE Trans. Inform. Theory 47, 858–872 (2001),
  [arXiv:quant-ph/0005132](https://arxiv.org/abs/quant-ph/0005132).
- [ABBMM05] A. Acín, E. Bagan, M. Baig, Ll. Masanes and R. Muñoz-Tapia,
  *Multiple copy 2-state discrimination with individual measurements*,
  Phys. Rev. A 71, 032338 (2005),
  [arXiv:quant-ph/0410097](https://arxiv.org/abs/quant-ph/0410097).
- [HBDBWP09] B. L. Higgins, B. M. Booth, A. C. Doherty, S. D. Bartlett, H. M. Wiseman and
  G. J. Pryde, *Mixed state discrimination using optimal control*,
  Phys. Rev. Lett. 103, 220503 (2009),
  [arXiv:0909.1572](https://arxiv.org/abs/0909.1572).
- [CH13] E. Chitambar and M.-H. Hsieh,
  *Revisiting the optimal detection of quantum information*,
  Phys. Rev. A 88, 020302(R) (2013),
  [arXiv:1304.1555](https://arxiv.org/abs/1304.1555).
- [Li16] K. Li, *Discriminating quantum states: the multiple Chernoff distance*,
  Ann. Statist. 44, 1661–1679 (2016),
  [arXiv:1508.06624](https://arxiv.org/abs/1508.06624).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem31

noncomputable section

/-! ### Pure states, tensor powers, and geometrically uniform ensembles -/

/-- The standard sesquilinear inner product $\langle u | v \rangle = \sum_a \overline{u_a} v_a$ on
$\mathbb{C}^\Omega$. -/
def innerProd {Ω : Type*} [Fintype Ω] (u v : Ω → ℂ) : ℂ :=
  dotProduct (star u) v

/-- A vector in $\mathbb{C}^\Omega$ is a normalized pure state if $\langle v | v \rangle = 1$. -/
def IsUnitVector {Ω : Type*} [Fintype Ω] (v : Ω → ℂ) : Prop :=
  innerProd v v = 1

/-- The rank-one operator $|\psi\rangle\langle\psi|$ associated to a vector $\psi$. -/
def pureDensity {Ω : Type*} (v : Ω → ℂ) : Matrix Ω Ω ℂ :=
  vecMulVec v (star v)

/-- The $N$-fold tensor power $|\psi\rangle^{\otimes N} \in (\mathbb{C}^n)^{\otimes N}$, indexed
by tuples `Fin N → Fin n`. -/
def vecTensorPow {n : ℕ} (v : Fin n → ℂ) (N : ℕ) : (Fin N → Fin n) → ℂ :=
  fun x => ∏ k, v (x k)

/-- The $N$-fold tensor power $A^{\otimes N}$ of a matrix $A \in M_n(\mathbb{C})$, indexed by
tuples `Fin N → Fin n`. -/
def matTensorPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) :
    Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ :=
  fun x y => ∏ k, A (x k) (y k)

/-- Cyclic successor modulo $d$ on `Fin d`. -/
def finSuccMod {d : ℕ} (j : Fin d) : Fin d :=
  ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- A family of pure states $\{|\psi_0\rangle, \dots, |\psi_{d-1}\rangle\}$ in $\mathbb{C}^n$ is
*geometrically uniform* (cyclically symmetric) if each $|\psi_j\rangle$ is a unit vector and there
is a unitary $U \in U(n)$ with $U |\psi_j\rangle = |\psi_{j+1 \bmod d}\rangle$ for all $j$. -/
def IsGeometricallyUniform {n d : ℕ} (ψ : Fin d → Fin n → ℂ) : Prop :=
  (∀ j, IsUnitVector (ψ j)) ∧
  ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ j, U *ᵥ ψ j = ψ (finSuccMod j)

/-- An ensemble is *non-orthogonal* if at least two distinct states have nonzero overlap. This
implies $d \ge 2$ and ensures that the optimal collective error probability is strictly positive
for every $N$. -/
def IsNonOrthogonal {n d : ℕ} (ψ : Fin d → Fin n → ℂ) : Prop :=
  ∃ j k : Fin d, j ≠ k ∧ innerProd (ψ j) (ψ k) ≠ 0

@[category API, AMS 15 81]
theorem trace_pureDensity {Ω : Type*} [Fintype Ω] (v : Ω → ℂ) :
    (pureDensity v).trace = innerProd v v := by
  simp [pureDensity, innerProd, trace, diag, vecMulVec, dotProduct, mul_comm]

@[category API, AMS 15 81]
theorem posSemidef_pureDensity {Ω : Type*} (v : Ω → ℂ) :
    (pureDensity v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

@[category API, AMS 15 81]
theorem pureDensity_vecTensorPow {n : ℕ} (v : Fin n → ℂ) (N : ℕ) :
    pureDensity (vecTensorPow v N) = matTensorPow (pureDensity v) N := by
  ext x y
  simp [pureDensity, vecTensorPow, matTensorPow, vecMulVec_apply, Finset.prod_mul_distrib]

@[category API, AMS 15 81]
theorem innerProd_vecTensorPow {n : ℕ} (u v : Fin n → ℂ) (N : ℕ) :
    innerProd (vecTensorPow u N) (vecTensorPow v N) = (innerProd u v) ^ N := by
  simp only [innerProd, vecTensorPow, dotProduct, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Fin n) => star (u a) * v a)]
  simp

@[category API, AMS 15 81]
theorem isUnitVector_vecTensorPow {n : ℕ} {v : Fin n → ℂ} (hv : IsUnitVector v) (N : ℕ) :
    IsUnitVector (vecTensorPow v N) := by
  rw [IsUnitVector, innerProd_vecTensorPow, hv, one_pow]

@[category API, AMS 15 81]
theorem matTensorPow_mulVec_vecTensorPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (N : ℕ) :
    matTensorPow A N *ᵥ vecTensorPow v N = vecTensorPow (A *ᵥ v) N := by
  ext x
  simp only [mulVec, dotProduct, matTensorPow, vecTensorPow, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin N) (a : Fin n) => A (x k) a * v a)]

@[category API, AMS 15 81]
theorem matTensorPow_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) :
    matTensorPow A N * matTensorPow B N = matTensorPow (A * B) N := by
  ext x y
  simp only [Matrix.mul_apply, matTensorPow, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin N) (a : Fin n) => A (x k) a * B a (y k))]

@[category API, AMS 15 81]
theorem matTensorPow_one {n : ℕ} (N : ℕ) :
    matTensorPow (1 : Matrix (Fin n) (Fin n) ℂ) N = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [matTensorPow]
  · have ⟨k, hk⟩ : ∃ k, x k ≠ y k := Function.ne_iff.mp h
    simp only [matTensorPow, Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

@[category API, AMS 15 81]
theorem matTensorPow_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) :
    star (matTensorPow A N) = matTensorPow (star A) N := by
  ext x y
  simp [matTensorPow, star_prod]

@[category API, AMS 15 81]
theorem matTensorPow_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (N : ℕ) :
    matTensorPow U N ∈ Matrix.unitaryGroup (Fin N → Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [matTensorPow_star, matTensorPow_mul, hU, matTensorPow_one]

/-! ### POVMs and collective minimum-error discrimination -/

/-- A positive operator-valued measure (POVM) on $\mathbb{C}^\Omega$ with finite outcome set `ι`. -/
def IsPOVM {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : ι → Matrix Ω Ω ℂ) : Prop :=
  (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1

@[category API, AMS 15 81]
theorem trace_mul_pureDensity {Ω : Type*} [Fintype Ω] (M : Matrix Ω Ω ℂ) (v : Ω → ℂ) :
    (M * pureDensity v).trace = dotProduct (star v) (M *ᵥ v) := by
  simp only [trace, diag, Matrix.mul_apply, pureDensity, vecMulVec, Matrix.of_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

@[category API, AMS 15 81]
theorem trace_mul_pureDensity_nonneg {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℂ}
    (hM : M.PosSemidef) (v : Ω → ℂ) :
    0 ≤ (M * pureDensity v).trace.re := by
  rw [trace_mul_pureDensity]
  exact hM.re_dotProduct_nonneg v

@[category API, AMS 15 81]
theorem trace_mul_pureDensity_im_zero {Ω : Type*} [Fintype Ω] {M : Matrix Ω Ω ℂ}
    (hM : M.PosSemidef) (v : Ω → ℂ) :
    (M * pureDensity v).trace.im = 0 := by
  rw [trace_mul_pureDensity]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).2.symm

@[category API, AMS 15 81]
theorem isPOVM_sum_trace_mul_pureDensity {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {M : ι → Matrix Ω Ω ℂ} (hM : IsPOVM M) {v : Ω → ℂ} (hv : IsUnitVector v) :
    ∑ x, (M x * pureDensity v).trace.re = 1 := by
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hM.2, one_mul, trace_pureDensity, hv]
  rfl

/-- The success probability of a collective POVM `M` on $N$ copies of the uniform ensemble `ψ`:
$P_{\mathrm{coll}}(N, M) =
\frac{1}{d} \sum_{j=0}^{d-1} \operatorname{Re}\operatorname{Tr}(M_j \rho_j^{(N)})$. -/
def collectiveSuccessProb {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ)
    (M : Fin d → Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ j : Fin d, (M j * pureDensity (vecTensorPow (ψ j) N)).trace.re

/-- The optimal collective success probability $P_{\mathrm{coll}}^*(N)$ over all POVMs on
$(\mathbb{C}^n)^{\otimes N}$. -/
def optCollectiveSuccessProb {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  sSup { p : ℝ | ∃ M : Fin d → Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ,
    IsPOVM M ∧ p = collectiveSuccessProb ψ N M }

/-- The optimal collective minimum-error probability
$p_{\mathrm{coll}}^*(N) = 1 - P_{\mathrm{coll}}^*(N)$. -/
def optCollectiveError {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  1 - optCollectiveSuccessProb ψ N

@[category API, AMS 15 81]
theorem collectiveSuccessProb_le_one {n d : ℕ} (hd : 0 < d) {ψ : Fin d → Fin n → ℂ}
    (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ)
    {M : Fin d → Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ} (hM : IsPOVM M) :
    collectiveSuccessProb ψ N M ≤ 1 := by
  have hterm : ∀ j : Fin d, (M j * pureDensity (vecTensorPow (ψ j) N)).trace.re ≤ 1 := by
    intro j
    have hsum := isPOVM_sum_trace_mul_pureDensity hM (isUnitVector_vecTensorPow (hψ j) N)
    rw [← hsum]
    exact Finset.single_le_sum
      (fun k _ => trace_mul_pureDensity_nonneg (hM.1 k) _) (Finset.mem_univ j)
  have hsum_le : ∑ j : Fin d, (M j * pureDensity (vecTensorPow (ψ j) N)).trace.re ≤ (d : ℝ) := by
    calc ∑ j : Fin d, (M j * pureDensity (vecTensorPow (ψ j) N)).trace.re
        ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℝ) := by simp
  rw [collectiveSuccessProb]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc (d : ℝ)⁻¹ * ∑ j : Fin d, (M j * pureDensity (vecTensorPow (ψ j) N)).trace.re
      ≤ (d : ℝ)⁻¹ * (d : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hd_pos.le)
    _ = 1 := inv_mul_cancel₀ hd_pos.ne'

@[category API, AMS 15 81]
theorem optCollectiveError_nonneg {n d : ℕ} (hd : 0 < d) {ψ : Fin d → Fin n → ℂ}
    (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ) :
    0 ≤ optCollectiveError ψ N := by
  rw [optCollectiveError, sub_nonneg, optCollectiveSuccessProb]
  apply Real.sSup_le
  · rintro p ⟨M, hM, rfl⟩
    exact collectiveSuccessProb_le_one hd hψ N hM
  · exact zero_le_one

/-! ### Adaptive and fixed individual measurement strategies -/

/-- An adaptive individual (sequential) measurement strategy on $N$ copies of a system in
$\mathbb{C}^n$, with $m$ classical outcomes per single-copy measurement and final guess in `Fin d`.

At step $k \in \{0, \dots, N-1\}$, given the outcome history
$h : \operatorname{Fin} k \to \operatorname{Fin} m$ from copies $0, \dots, k-1$, the agent applies
the single-copy POVM `povm k h` to copy $k$. After all $N$ copies are measured, `decide` maps the
full outcome record to a guess in `Fin d`. Any finite-outcome sequential adaptive tree can be
represented in this form by padding smaller outcome alphabets with zero POVM elements. -/
structure AdaptiveStrategy (n d N m : ℕ) where
  povm : (k : Fin N) → (Fin k.1 → Fin m) → Fin m → Matrix (Fin n) (Fin n) ℂ
  isPOVM : ∀ k h, IsPOVM (povm k h)
  decide : (Fin N → Fin m) → Fin d

/-- The prefix of length $k$ of an outcome trajectory `x : Fin N → Fin m`. -/
def histPrefix {N m : ℕ} (x : Fin N → Fin m) (k : Fin N) : Fin k.1 → Fin m :=
  fun i => x ⟨i.1, Nat.lt_trans i.2 k.2⟩

/-- The probability of observing outcome trajectory `x` when applying adaptive strategy `S` to
$N$ copies of pure state `v`, computed directly as the product of sequential single-copy Born
probabilities. -/
def AdaptiveStrategy.trajectoryProb {n d N m : ℕ} (S : AdaptiveStrategy n d N m)
    (v : Fin n → ℂ) (x : Fin N → Fin m) : ℝ :=
  ∏ k : Fin N, (S.povm k (histPrefix x k) (x k) * pureDensity v).trace.re

/-- The success probability of an adaptive individual strategy `S` on the uniform ensemble `ψ`. -/
def AdaptiveStrategy.successProb {n d N m : ℕ} (S : AdaptiveStrategy n d N m)
    (ψ : Fin d → Fin n → ℂ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ j : Fin d, ∑ x ∈ Finset.univ.filter (fun x => S.decide x = j),
    S.trajectoryProb (ψ j) x

/-- An adaptive strategy is *fixed* (non-adaptive) if the same single-copy POVM is performed on
every copy, independently of both the step index and prior outcomes. -/
def AdaptiveStrategy.IsFixed {n d N m : ℕ} (S : AdaptiveStrategy n d N m) : Prop :=
  ∃ M : Fin m → Matrix (Fin n) (Fin n) ℂ, ∀ k h, S.povm k h = M

/-- Optimal adaptive individual success probability $P_{\mathrm{ind}}^*(N)$ over all finite
outcome counts $m$ and all adaptive individual strategies on $N$ copies. -/
def optIndividualSuccessProb {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  sSup { p : ℝ | ∃ (m : ℕ) (S : AdaptiveStrategy n d N m), p = S.successProb ψ }

/-- Optimal adaptive individual minimum-error probability
$p_{\mathrm{ind}}^*(N) = 1 - P_{\mathrm{ind}}^*(N)$. -/
def optIndividualError {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  1 - optIndividualSuccessProb ψ N

/-- Optimal success probability using fixed (non-adaptive) individual measurements. -/
def optFixedSuccessProb {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  sSup { p : ℝ | ∃ (m : ℕ) (S : AdaptiveStrategy n d N m), S.IsFixed ∧ p = S.successProb ψ }

/-- Optimal minimum-error probability using fixed (non-adaptive) individual measurements. -/
def optFixedError {n d : ℕ} (ψ : Fin d → Fin n → ℂ) (N : ℕ) : ℝ :=
  1 - optFixedSuccessProb ψ N

/-- The separable tensor-product POVM effect on $(\mathbb{C}^n)^{\otimes N}$ corresponding to a
full outcome trajectory `x`. -/
def AdaptiveStrategy.trajectoryEffect {n d N m : ℕ} (S : AdaptiveStrategy n d N m)
    (x : Fin N → Fin m) : Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ :=
  fun u v => ∏ k : Fin N, S.povm k (histPrefix x k) (x k) (u k) (v k)

/-- The collective POVM on $(\mathbb{C}^n)^{\otimes N}$ realized by an adaptive individual
strategy `S`. -/
def AdaptiveStrategy.toCollectivePOVM {n d N m : ℕ} (S : AdaptiveStrategy n d N m) :
    Fin d → Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ :=
  fun j => ∑ x ∈ Finset.univ.filter (fun x => S.decide x = j), S.trajectoryEffect x

/-- Tensor product of $N$ positive semidefinite matrices is positive semidefinite. -/
@[category API, AMS 15 81]
theorem posSemidef_piTensor {n : ℕ} :
    ∀ (N : ℕ) (A : Fin N → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, (A k).PosSemidef) →
      (Matrix.of (fun (u v : Fin N → Fin n) => ∏ k, A k (u k) (v k))).PosSemidef
  | 0, _, _ => by
      have h : Matrix.of (fun (u v : Fin 0 → Fin n) => (1 : ℂ)) =
          (1 : Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) ℂ) := by
        ext u v
        have huv : u = v := Subsingleton.elim u v
        simp [huv, Matrix.one_apply]
      simpa using (h ▸ Matrix.PosSemidef.one)
  | N + 1, A, hA => by
      have hhead : (A 0).PosSemidef := hA 0
      have htail :
          (Matrix.of (fun (u v : Fin N → Fin n) => ∏ k, A k.succ (u k) (v k))).PosSemidef :=
        posSemidef_piTensor N (fun k => A k.succ) (fun k => hA k.succ)
      let e : (Fin (N + 1) → Fin n) → Fin n × (Fin N → Fin n) := fun u => (u 0, fun k => u k.succ)
      have heq : Matrix.of (fun (u v : Fin (N + 1) → Fin n) => ∏ k, A k (u k) (v k)) =
          (A 0 ⊗ₖ Matrix.of (fun (u v : Fin N → Fin n) =>
            ∏ k, A k.succ (u k) (v k))).submatrix e e := by
        ext u v
        simp [e, Fin.prod_univ_succ]
      rw [heq]
      exact (hhead.kronecker htail).submatrix e

@[category API, AMS 15 81]
theorem AdaptiveStrategy.posSemidef_trajectoryEffect {n d N m : ℕ} (S : AdaptiveStrategy n d N m)
    (x : Fin N → Fin m) :
    (S.trajectoryEffect x).PosSemidef :=
  posSemidef_piTensor N (fun k => S.povm k (histPrefix x k) (x k))
    (fun k => (S.isPOVM k (histPrefix x k)).1 (x k))

/-- Inductive sum-to-identity law for any adaptive tree of single-copy POVMs. -/
@[category API, AMS 15 81]
theorem sum_adaptive_effects {n m : ℕ} :
    ∀ (N : ℕ) (povm : (k : Fin N) → (Fin k.1 → Fin m) → Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ k h, IsPOVM (povm k h)) →
      ∑ x : Fin N → Fin m,
        Matrix.of (fun (u v : Fin N → Fin n) => ∏ k, povm k (histPrefix x k) (x k) (u k) (v k)) = 1
  | 0, _, _ => by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      simp [huv, Matrix.one_apply]
  | N + 1, povm, hpovm => by
      let e : (Fin N → Fin m) × Fin m ≃ (Fin (N + 1) → Fin m) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun x => (Fin.init x, x (Fin.last N))
          left_inv := fun p => by ext <;> simp
          right_inv := fun x => Fin.snoc_init_self x }
      let povm' : (k : Fin N) → (Fin k.1 → Fin m) → Fin m → Matrix (Fin n) (Fin n) ℂ :=
        fun k h => povm k.castSucc h
      have ih := sum_adaptive_effects N povm' (fun k h => hpovm k.castSucc h)
      ext u v
      rw [Matrix.sum_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (h : Fin N → Fin m) (a : Fin m),
          (∏ k : Fin (N + 1), povm k (histPrefix (e (h, a)) k) (e (h, a) k) (u k) (v k)) =
            (∏ k : Fin N, povm' k (histPrefix h k) (h k) (u k.castSucc) (v k.castSucc)) *
              povm (Fin.last N) h a (u (Fin.last N)) (v (Fin.last N)) := by
        intro h a
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          have hpref : histPrefix (e (h, a)) k.castSucc = histPrefix h k := by
            funext i
            have hi : i.1 < N := Nat.lt_trans i.2 k.2
            have hidx : (⟨i.1, Nat.lt_trans i.2 k.castSucc.2⟩ : Fin (N + 1)) =
                (⟨i.1, hi⟩ : Fin N).castSucc := rfl
            simp only [histPrefix, e, Equiv.coe_fn_mk, hidx, Fin.snoc_castSucc]
          have hval : e (h, a) k.castSucc = h k := by simp [e]
          simp only [povm', hpref, hval]
        · have hpref : histPrefix (e (h, a)) (Fin.last N) = h := by
            funext i
            have hidx : (⟨i.1, Nat.lt_trans i.2 (Fin.last N).2⟩ : Fin (N + 1)) = i.castSucc := rfl
            simp only [histPrefix, e, Equiv.coe_fn_mk, hidx, Fin.snoc_castSucc]
          have hval : e (h, a) (Fin.last N) = a := by simp [e]
          simp only [hpref, hval]
      simp only [Matrix.of_apply, hterm, ← Finset.mul_sum]
      have hlast : ∀ h : Fin N → Fin m,
          ∑ a : Fin m, povm (Fin.last N) h a (u (Fin.last N)) (v (Fin.last N)) =
            (1 : Matrix (Fin n) (Fin n) ℂ) (u (Fin.last N)) (v (Fin.last N)) := by
        intro h
        rw [← Matrix.sum_apply, (hpovm (Fin.last N) h).2]
      simp only [hlast, ← Finset.sum_mul]
      have hinit := congrArg (fun M => M (Fin.init u) (Fin.init v)) ih
      simp only [Matrix.sum_apply, Matrix.of_apply, Fin.init] at hinit
      rw [hinit]
      by_cases huv : u = v
      · subst huv
        simp
      · simp only [Matrix.one_apply, huv, ↓reduceIte]
        by_cases h1 : Fin.init u = Fin.init v
        · have h2 : u (Fin.last N) ≠ v (Fin.last N) := by
            intro heq
            apply huv
            funext k
            exact Fin.lastCases heq (fun i => congrFun h1 i) k
          simp [h2]
        · simp [h1]

@[category API, AMS 15 81]
theorem AdaptiveStrategy.isPOVM_toCollectivePOVM {n d N m : ℕ} (S : AdaptiveStrategy n d N m) :
    IsPOVM S.toCollectivePOVM := by
  constructor
  · intro j
    exact Matrix.posSemidef_sum _ fun x _ => S.posSemidef_trajectoryEffect x
  · simp only [toCollectivePOVM]
    have hfib : ∑ j : Fin d, ∑ x ∈ Finset.univ.filter (fun x => S.decide x = j),
        S.trajectoryEffect x = ∑ x : Fin N → Fin m, S.trajectoryEffect x :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    exact sum_adaptive_effects N S.povm S.isPOVM

@[category API, AMS 15 81]
theorem AdaptiveStrategy.trace_trajectoryEffect_mul_pureDensity {n d N m : ℕ}
    (S : AdaptiveStrategy n d N m) (v : Fin n → ℂ) (x : Fin N → Fin m) :
    (S.trajectoryEffect x * pureDensity (vecTensorPow v N)).trace.re = S.trajectoryProb v x := by
  have htr : (S.trajectoryEffect x * pureDensity (vecTensorPow v N)).trace =
      ∏ k : Fin N, (S.povm k (histPrefix x k) (x k) * pureDensity v).trace := by
    rw [trace_mul_pureDensity]
    simp only [dotProduct, mulVec, trajectoryEffect, vecTensorPow, Pi.star_apply, star_prod,
      Finset.mul_sum]
    have hfactor : ∀ u : Fin N → Fin n,
        ∑ w : Fin N → Fin n,
          (∏ k, star (v (u k))) * ((∏ k, S.povm k (histPrefix x k) (x k) (u k) (w k)) *
            ∏ k, v (w k)) =
          ∏ k : Fin N, star (v (u k)) *
            ∑ b : Fin n, S.povm k (histPrefix x k) (x k) (u k) b * v b := by
      intro u
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum
        (fun k b => star (v (u k)) * (S.povm k (histPrefix x k) (x k) (u k) b * v b))]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum
      (fun k a => star (v a) * ∑ b : Fin n, S.povm k (histPrefix x k) (x k) a b * v b)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [trace_mul_pureDensity]
    rfl
  rw [htr, trajectoryProb]
  have hreal : ∀ k : Fin N,
      (S.povm k (histPrefix x k) (x k) * pureDensity v).trace =
        (((S.povm k (histPrefix x k) (x k) * pureDensity v).trace.re : ℝ) : ℂ) := by
    intro k
    exact Complex.ext rfl (trace_mul_pureDensity_im_zero
      ((S.isPOVM k (histPrefix x k)).1 (x k)) v)
  have hprod : (∏ k : Fin N, (S.povm k (histPrefix x k) (x k) * pureDensity v).trace) =
      ((∏ k : Fin N, (S.povm k (histPrefix x k) (x k) * pureDensity v).trace.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ => hreal k
  rw [hprod, Complex.ofReal_re]

@[category API, AMS 15 81]
theorem AdaptiveStrategy.successProb_eq_collectiveSuccessProb {n d N m : ℕ}
    (S : AdaptiveStrategy n d N m) (ψ : Fin d → Fin n → ℂ) :
    S.successProb ψ = collectiveSuccessProb ψ N S.toCollectivePOVM := by
  simp only [AdaptiveStrategy.successProb, collectiveSuccessProb,
    AdaptiveStrategy.toCollectivePOVM, Finset.sum_mul, trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  exact (S.trace_trajectoryEffect_mul_pureDensity (ψ j) x).symm

/-- A trivial fixed individual strategy that always applies the identity POVM and guesses `0`. -/
def trivialFixedStrategy {n d : ℕ} (hd : 0 < d) (N : ℕ) : AdaptiveStrategy n d N 1 where
  povm := fun _ _ _ => 1
  isPOVM := fun _ _ => ⟨fun _ => Matrix.PosSemidef.one, by simp⟩
  decide := fun _ => ⟨0, hd⟩

@[category API, AMS 15 81]
theorem trivialFixedStrategy_isFixed {n d : ℕ} (hd : 0 < d) (N : ℕ) :
    (trivialFixedStrategy (n := n) hd N).IsFixed :=
  ⟨fun _ => 1, fun _ _ => rfl⟩

@[category API, AMS 15 81]
theorem optIndividualSuccessProb_le_optCollectiveSuccessProb {n d : ℕ} (hd : 0 < d)
    {ψ : Fin d → Fin n → ℂ} (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ) :
    optIndividualSuccessProb ψ N ≤ optCollectiveSuccessProb ψ N := by
  apply csSup_le
  · exact ⟨_, 1, trivialFixedStrategy hd N, rfl⟩
  · rintro p ⟨m, S, rfl⟩
    rw [S.successProb_eq_collectiveSuccessProb]
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro q ⟨M, hM, rfl⟩
      exact collectiveSuccessProb_le_one hd hψ N hM
    · exact ⟨S.toCollectivePOVM, S.isPOVM_toCollectivePOVM, rfl⟩

@[category API, AMS 15 81]
theorem optFixedSuccessProb_le_optIndividualSuccessProb {n d : ℕ} (hd : 0 < d)
    {ψ : Fin d → Fin n → ℂ} (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ) :
    optFixedSuccessProb ψ N ≤ optIndividualSuccessProb ψ N := by
  apply csSup_le
  · exact ⟨_, 1, trivialFixedStrategy hd N, trivialFixedStrategy_isFixed hd N, rfl⟩
  · rintro p ⟨m, S, -, rfl⟩
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro q ⟨m', S', rfl⟩
      rw [S'.successProb_eq_collectiveSuccessProb]
      exact collectiveSuccessProb_le_one hd hψ N S'.isPOVM_toCollectivePOVM
    · exact ⟨m, S, rfl⟩

@[category API, AMS 15 81]
theorem optCollectiveError_le_optIndividualError {n d : ℕ} (hd : 0 < d)
    {ψ : Fin d → Fin n → ℂ} (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ) :
    optCollectiveError ψ N ≤ optIndividualError ψ N :=
  sub_le_sub_left (optIndividualSuccessProb_le_optCollectiveSuccessProb hd hψ N) 1

@[category API, AMS 15 81]
theorem optIndividualError_le_optFixedError {n d : ℕ} (hd : 0 < d)
    {ψ : Fin d → Fin n → ℂ} (hψ : ∀ j, IsUnitVector (ψ j)) (N : ℕ) :
    optIndividualError ψ N ≤ optFixedError ψ N :=
  sub_le_sub_left (optFixedSuccessProb_le_optIndividualSuccessProb hd hψ N) 1

/-! ### Sanity checks and unit tests -/

/-- For a single copy ($N = 1$), adaptive individual measurements and collective measurements
coincide: $p_{\mathrm{ind}}^*(1) = p_{\mathrm{coll}}^*(1)$. -/
@[category test, AMS 15 81]
theorem optIndividualError_one_eq_optCollectiveError_one {n d : ℕ} (hd : 0 < d)
    {ψ : Fin d → Fin n → ℂ} (hψ : ∀ j, IsUnitVector (ψ j)) :
    optIndividualError ψ 1 = optCollectiveError ψ 1 := by
  apply le_antisymm _ (optCollectiveError_le_optIndividualError hd hψ 1)
  apply sub_le_sub_left
  apply csSup_le
  · refine ⟨_, fun j => if j = ⟨0, hd⟩ then 1 else 0, ?_, rfl⟩
    constructor
    · intro j
      by_cases hj : j = ⟨0, hd⟩
      · simp [hj, Matrix.PosSemidef.one]
      · simp [hj, Matrix.PosSemidef.zero]
    · simp
  · rintro p ⟨M, hM, rfl⟩
    let M₁ : Fin d → Matrix (Fin n) (Fin n) ℂ := fun j =>
      (M j).submatrix (fun a _ => a) (fun a _ => a)
    have hM₁ : IsPOVM M₁ := by
      constructor
      · intro j
        exact (hM.1 j).submatrix _
      · ext a b
        have h := congrArg (fun X => X (fun _ => a) (fun _ => b)) hM.2
        have hab : ((fun _ : Fin 1 => a) = (fun _ : Fin 1 => b)) ↔ a = b :=
          ⟨fun hf => congrFun hf 0, fun hf => by subst hf; rfl⟩
        simp only [Matrix.sum_apply, Matrix.one_apply, hab] at h ⊢
        simpa [M₁] using h
    let S : AdaptiveStrategy n d 1 d :=
      { povm := fun _ _ => M₁
        isPOVM := fun _ _ => hM₁
        decide := fun x => x 0 }
    have hS : S.successProb ψ = collectiveSuccessProb ψ 1 M := by
      simp only [AdaptiveStrategy.successProb, collectiveSuccessProb,
        AdaptiveStrategy.trajectoryProb]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : Finset.univ.filter (fun x : Fin 1 → Fin d => x 0 = j) = {fun _ => j} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          funext k
          simpa [Fin.eq_zero k] using hx
        · intro hx
          simp [hx]
      rw [hfilt, Finset.sum_singleton]
      simp only [S, Fin.prod_univ_one, trace_mul_pureDensity]
      congr 1
      simp only [M₁, dotProduct, mulVec, vecTensorPow, Fin.prod_univ_one, submatrix_apply,
        Pi.star_apply]
      let e : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha : e.symm a = fun _ => a := rfl
      have hb : e.symm b = fun _ => b := rfl
      simp [ha, hb]
    rw [← hS]
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro q ⟨m', S', rfl⟩
      rw [S'.successProb_eq_collectiveSuccessProb]
      exact collectiveSuccessProb_le_one hd hψ 1 S'.isPOVM_toCollectivePOVM
    · exact ⟨d, S, rfl⟩

/-- The $d = 3$ symmetric qubit ("trine") ensemble in $\mathbb{C}^2$:
$|\psi_0\rangle = (1, 0)$, $|\psi_1\rangle = (-1/2, \sqrt{3}/2)$,
$|\psi_2\rangle = (-1/2, -\sqrt{3}/2)$. -/
def trineStates : Fin 3 → Fin 2 → ℂ
  | 0 => ![1, 0]
  | 1 => ![-(2 : ℂ)⁻¹, ((Real.sqrt 3 : ℝ) : ℂ) / 2]
  | 2 => ![-(2 : ℂ)⁻¹, -(((Real.sqrt 3 : ℝ) : ℂ) / 2)]

/-- The trine states form a non-orthogonal geometrically uniform ensemble. -/
@[category test, AMS 15 81]
theorem trineStates_geometricallyUniform_and_nonOrthogonal :
    IsGeometricallyUniform trineStates ∧ IsNonOrthogonal trineStates := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · constructor
    · intro j
      fin_cases j <;>
        simp [IsUnitVector, innerProd, dotProduct, trineStates, Fin.sum_univ_two, map_ofNat] <;>
        ring_nf <;> rw [hsq] <;> norm_num
    · let U : Matrix (Fin 2) (Fin 2) ℂ :=
        !![-(2 : ℂ)⁻¹, -(((Real.sqrt 3 : ℝ) : ℂ) / 2);
           ((Real.sqrt 3 : ℝ) : ℂ) / 2, -(2 : ℂ)⁻¹]
      refine ⟨U, ?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
          ring_nf <;> (rw [hsq]; norm_num)
      · intro j
        fin_cases j
        · ext i; fin_cases i <;>
            simp [U, trineStates, finSuccMod, mulVec, dotProduct, Fin.sum_univ_two]
        · ext i; fin_cases i
          · simp [U, trineStates, finSuccMod, mulVec, dotProduct, Fin.sum_univ_two]
            ring_nf; rw [hsq]; norm_num
          · simp [U, trineStates, finSuccMod, mulVec, dotProduct, Fin.sum_univ_two]
            ring
        · ext i; fin_cases i
          · simp [U, trineStates, finSuccMod, mulVec, dotProduct, Fin.sum_univ_two]
            ring_nf; rw [hsq]; norm_num
          · simp [U, trineStates, finSuccMod, mulVec, dotProduct, Fin.sum_univ_two]
            ring
  · refine ⟨0, 1, by decide, ?_⟩
    simp [innerProd, dotProduct, trineStates, Fin.sum_univ_two]

/-! ### Main problem and known variants -/

/--
**Open Quantum Problem 31.** For every non-orthogonal geometrically uniform ensemble of pure
states $\{|\psi_0\rangle, \dots, |\psi_{d-1}\rangle\}$ in $\mathbb{C}^n$, does the optimal
adaptive individual measurement strategy asymptotically reach the minimum error of the optimal
collective measurement, i.e.,
$$\lim_{N \to \infty} \frac{p_{\mathrm{ind}}^*(N)}{p_{\mathrm{coll}}^*(N)} = 1?$$

Non-orthogonality excludes pairwise orthogonal ensembles (for which
$p_{\mathrm{coll}}^*(N) = p_{\mathrm{ind}}^*(N) = 0$ for all $N \ge 1$) and ensures
$p_{\mathrm{coll}}^*(N) > 0$ for every $N$.
-/
@[category research open, question, AMS 15 47 81 94]
theorem individual_measurement_strategies_gu :
    ∀ (n d : ℕ) (ψ : Fin d → Fin n → ℂ),
      IsGeometricallyUniform ψ → IsNonOrthogonal ψ →
      Filter.Tendsto
        (fun N => optIndividualError ψ N / optCollectiveError ψ N)
        Filter.atTop (nhds 1) := by
  sorry

/--
Acín, Bagan, Baig, Masanes and Muñoz-Tapia [ABBMM05]: for $d = 2$ geometrically uniform pure
states, adaptive individual projective measurements (Bayesian updating) match the optimal
collective minimum-error probability exactly for every number of copies $N$.
-/
@[category research solved, AMS 15 47 81 94]
theorem individual_measurement_strategies_gu.variants.two_states :
    ∀ (n : ℕ) (ψ : Fin 2 → Fin n → ℂ),
      IsGeometricallyUniform ψ → ∀ N : ℕ,
        optIndividualError ψ N = optCollectiveError ψ N := by
  sorry

/--
Unlike the $d = 2$ case, exact finite-$N$ equality fails in general: for the $d = 3$ trine states
and $N = 2$ copies, collective measurements strictly outperform all LOCC (and hence all adaptive
individual) strategies [CH13].
-/
@[category research solved, AMS 15 47 81 94]
theorem individual_measurement_strategies_gu.variants.not_exact_finite :
    ¬ ∀ (n d : ℕ) (ψ : Fin d → Fin n → ℂ),
      IsGeometricallyUniform ψ → ∀ N : ℕ,
        optIndividualError ψ N = optCollectiveError ψ N := by
  sorry

/--
At the level of asymptotic error exponents, adaptive individual measurements always match the
optimal collective error exponent (the multiple quantum Chernoff distance [Li16]) on
non-orthogonal geometrically uniform pure states:
$$\lim_{N \to \infty} \frac{1}{N} \log \frac{p_{\mathrm{ind}}^*(N)}{p_{\mathrm{coll}}^*(N)} = 0.$$
-/
@[category research solved, AMS 15 47 81 94]
theorem individual_measurement_strategies_gu.variants.error_exponent :
    ∀ (n d : ℕ) (ψ : Fin d → Fin n → ℂ),
      IsGeometricallyUniform ψ → IsNonOrthogonal ψ →
      Filter.Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (optIndividualError ψ N / optCollectiveError ψ N))
        Filter.atTop (nhds 0) := by
  sorry

/--
For $d = 2$ non-orthogonal geometrically uniform pure states, even fixed (non-adaptive) individual
measurements achieve the same asymptotic error exponent as collective measurements [ABBMM05].
-/
@[category research solved, AMS 15 47 81 94]
theorem individual_measurement_strategies_gu.variants.fixed_two_states_exponent :
    ∀ (n : ℕ) (ψ : Fin 2 → Fin n → ℂ),
      IsGeometricallyUniform ψ → IsNonOrthogonal ψ →
      Filter.Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (optFixedError ψ N / optCollectiveError ψ N))
        Filter.atTop (nhds 0) := by
  sorry

end

end OpenQuantumProblem31
