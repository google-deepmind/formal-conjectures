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
# Open Quantum Problem 19: Stronger Bell inequalities for Werner states?

**Problem:** Find Bell inequalities which are stronger than the CHSH inequality in the sense that
they are violated by a wider range of Werner states.

In dimension $d \ge 2$, the bipartite Werner states are
$\rho_W(d, p) = p \frac{2}{d(d - 1)} P_{\mathrm{asym}} + (1 - p) \frac{I}{d^2}$, where
$P_{\mathrm{asym}}$ is the projector onto the antisymmetric subspace of
$\mathbb{C}^d \otimes \mathbb{C}^d$. In the two-qubit case ($d = 2$), this reduces to
$$\rho_W(p) = p\, |\psi^-\rangle\langle\psi^-| + \frac{1 - p}{4} I_4,$$
where $|\psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle)$ is the singlet state.

For the Clauser–Horne–Shimony–Holt (CHSH) inequality, $\rho_W(p)$ ($0 \le p \le 1$) violates CHSH
if and only if $p > 1 / \sqrt{2} \approx 0.7071$. Acín, Gisin and Toner [AGT06] showed that for
bipartite correlation Bell inequalities with dichotomic projective measurements, $\rho_W(p)$
violates some correlation Bell inequality if and only if $p > 1 / K_G(3)$, where $K_G(3)$ is
Grothendieck's constant of order $3$ [Kr79].

**Answer: yes.** Vértesi [Ve08] constructed an explicit symmetric family of bipartite correlation
Bell inequalities $I_{n,n}$ with $n + \binom{n}{2} = \frac{n(n+1)}{2}$ dichotomic settings per
party and local bound $n^2$. For $n = 30$ ($465$ settings per party), he gave an explicit
configuration of unit vectors in $\mathbb{R}^3$ achieving a ratio exceeding $1.415199 > \sqrt{2}$,
and for $n = 100$ obtained $K_G(3) \ge 1.4172$, proving that $\rho_W(p)$ is nonlocal for a strictly
wider visibility range than CHSH. Later works by Hua et al. [Hua15] and Brierley, Navascués and
Vértesi [BNV16] further improved the lower bound on $K_G(3)$.

*References:*
- Open Quantum Problems, Problem 19:
  <https://oqp.iqoqi.oeaw.ac.at/stronger-bell-inequalities-for-werner-states>
- Solved Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3434:
  <https://github.com/google-deepmind/formal-conjectures/issues/3434>
- O. Krüger and R. F. Werner,
  *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [Kr79] J. L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*, Adv. Math. 31, 16–30 (1979).
- [CG04] D. Collins and N. Gisin,
  *A relevant two qubit Bell inequality inequivalent to the CHSH inequality*,
  J. Phys. A 37, 1775–1787 (2004),
  [arXiv:quant-ph/0306129](https://arxiv.org/abs/quant-ph/0306129).
- [AGT06] A. Acín, N. Gisin and B. Toner,
  *Grothendieck's constant and local models for noisy entangled quantum states*,
  Phys. Rev. A 73, 062105 (2006),
  [arXiv:quant-ph/0606138](https://arxiv.org/abs/quant-ph/0606138).
- [Ve08] T. Vértesi, *More efficient Bell inequalities for Werner states*,
  Phys. Rev. A 78, 032112 (2008),
  [arXiv:0806.0096](https://arxiv.org/abs/0806.0096).
- [Hua15] B. Hua, M. Li, T. Zhang, C. Zhou, X. Li-Jost and S.-M. Fei,
  *Towards Grothendieck constants and LHV models in quantum mechanics*,
  J. Phys. A 48, 065302 (2015),
  [arXiv:1501.05507](https://arxiv.org/abs/1501.05507).
- [BNV16] S. Brierley, M. Navascués and T. Vértesi,
  *Convex separation from convex optimization for large-scale problems*,
  [arXiv:1609.05011](https://arxiv.org/abs/1609.05011) (2016).
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker ComplexOrder RealInnerProductSpace

namespace OpenQuantumProblem19

open Matrix (IsDensityMatrix)

/- ### Two-qubit singlet and Werner states -/

/-- The two-qubit singlet state vector
$|\psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle) \in \mathbb{C}^2 \otimes
\mathbb{C}^2$. -/
noncomputable def singletVec : Fin 2 × Fin 2 → ℂ
  | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
  | (1, 0) => -((Real.sqrt 2)⁻¹ : ℝ)
  | _ => 0

/-- The rank-1 projector $|\psi^-\rangle\langle\psi^-|$ onto the two-qubit singlet state. -/
noncomputable def singletProjector : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec singletVec (star singletVec)

/-- The two-qubit Werner state
$\rho_W(p) = p\,|\psi^-\rangle\langle\psi^-| + \frac{1 - p}{4} I_4$
with visibility parameter $p \in \mathbb{R}$. -/
noncomputable def wernerState (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  p • singletProjector + ((1 - p) / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- The singlet projector $|\psi^-\rangle\langle\psi^-|$ is a density matrix. -/
@[category API, AMS 15 81]
theorem singletProjector_isDensityMatrix : IsDensityMatrix singletProjector := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star singletVec, ?_⟩
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [singletProjector, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, singletVec, Pi.star_apply, Complex.star_def]
  norm_num [Complex.conj_ofReal]
  norm_cast
  linarith

/-- For every visibility $0 \le p \le 1$, the two-qubit Werner state $\rho_W(p)$ is a density
matrix. -/
@[category API, AMS 15 81]
theorem wernerState_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (wernerState p) := by
  refine ⟨?_, ?_⟩
  · exact (singletProjector_isDensityMatrix.posSemidef.smul hp0).add
      (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ (1 - p) / 4))
  · simp only [wernerState, Matrix.trace_add, Matrix.trace_smul,
      singletProjector_isDensityMatrix.trace_eq_one, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, Complex.real_smul, mul_one]
    push_cast
    ring

/-- At visibility $p = 0$, the Werner state is the maximally mixed state $\frac{1}{4} I_4$. -/
@[category test, AMS 15 81]
theorem wernerState_zero :
    wernerState 0 = (1 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  simp [wernerState]

/-- At visibility $p = 1$, the Werner state is the singlet projector. -/
@[category test, AMS 15 81]
theorem wernerState_one : wernerState 1 = singletProjector := by
  simp [wernerState]

/- ### Dichotomic observables and bipartite correlation Bell inequalities -/

/-- A dichotomic ($\pm 1$-valued) projective observable on $\mathbb{C}^d$ is a Hermitian
involution $A = A^\dagger$, $A^2 = I$. -/
def IsDichotomicObservable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- Map a Boolean outcome to $\pm 1 \in \mathbb{R}$. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The deterministic local hidden-variable value $\sum_{x,y} M_{xy} a_x b_y$ of a bipartite
correlation Bell functional $M$ for assignments $a_x, b_y \in \{-1, +1\}$. -/
def correlationLocalValue {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (M : Matrix ιA ιB ℝ) (a : ιA → Bool) (b : ιB → Bool) : ℝ :=
  ∑ x, ∑ y, M x y * signVal (a x) * signVal (b y)

/-- The classical (local hidden-variable) bound of a bipartite correlation Bell functional $M$,
defined as the maximum of $\sum_{x,y} M_{xy} a_x b_y$ over all deterministic assignments
$a_x, b_y \in \{-1, +1\}$. By convexity of the local polytope, this equals the supremum over all
local hidden-variable correlation models. -/
def correlationLocalBound {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ab : (ιA → Bool) × (ιB → Bool) =>
    correlationLocalValue M ab.1 ab.2

/-- Every deterministic local strategy achieves at most `correlationLocalBound M`. -/
@[category API, AMS 52 81]
theorem correlationLocalValue_le_bound {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) (a : ιA → Bool) (b : ιB → Bool) :
    correlationLocalValue M a b ≤ correlationLocalBound M :=
  Finset.le_sup' (f := fun ab : (ιA → Bool) × (ιB → Bool) => correlationLocalValue M ab.1 ab.2)
    (Finset.mem_univ (a, b))

/-- `correlationLocalBound M ≤ B` if and only if every deterministic assignment achieves at most
$B$. -/
@[category API, AMS 52 81]
theorem correlationLocalBound_le_iff {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) (B : ℝ) :
    correlationLocalBound M ≤ B ↔ ∀ a b, correlationLocalValue M a b ≤ B := by
  simp [correlationLocalBound, Finset.sup'_le_iff]

/-- The local bound of any correlation Bell functional is nonnegative, since flipping Alice's
outputs negates `correlationLocalValue`. -/
@[category API, AMS 52 81]
theorem correlationLocalBound_nonneg {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) : 0 ≤ correlationLocalBound M := by
  have h1 := correlationLocalValue_le_bound M (fun _ => true) (fun _ => true)
  have h2 := correlationLocalValue_le_bound M (fun _ => false) (fun _ => true)
  have hneg : correlationLocalValue M (fun _ => false) (fun _ => true) =
      -correlationLocalValue M (fun _ => true) (fun _ => true) := by
    simp [correlationLocalValue, signVal, Finset.sum_neg_distrib]
  linarith

/-- Product distribution weights on `ι → Bool` with prescribed marginal expectations `s i ∈ [-1, 1]`
have mean `s x` at coordinate `x`. -/
@[category API, AMS 52 60]
theorem sum_prod_sign_weight_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι) :
    ∑ a : ι → Bool, (∏ i, (1 + signVal (a i) * s i) / 2) * signVal (a x) = s x := by
  have hfactor : ∀ a : ι → Bool,
      (∏ i, (1 + signVal (a i) * s i) / 2) * signVal (a x) =
        ∏ i, if i = x then (1 + signVal (a i) * s i) / 2 * signVal (a i)
          else (1 + signVal (a i) * s i) / 2 := fun a => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [↓reduceIte, mul_right_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    if i = x then (1 + signVal b * s i) / 2 * signVal b else (1 + signVal b * s i) / 2)]
  rw [Finset.prod_eq_single x]
  · simp [signVal]; ring
  · intro i _ hix; simp [hix, signVal]; ring
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Any bilinear evaluation with bounded real coordinates $s_x, t_y \in [-1, 1]$ is bounded by
`correlationLocalBound M`. -/
@[category API, AMS 52 81]
theorem sum_mul_le_correlationLocalBound {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ) (s : ιA → ℝ) (t : ιB → ℝ)
    (hs : ∀ x, |s x| ≤ 1) (ht : ∀ y, |t y| ≤ 1) :
    ∑ x, ∑ y, M x y * s x * t y ≤ correlationLocalBound M := by
  let wA (a : ιA → Bool) : ℝ := ∏ x, (1 + signVal (a x) * s x) / 2
  let wB (b : ιB → Bool) : ℝ := ∏ y, (1 + signVal (b y) * t y) / 2
  have hwA_nn : ∀ a, 0 ≤ wA a := fun a => Finset.prod_nonneg fun x _ => by
    have hx := abs_le.mp (hs x); cases a x <;> simp [signVal] <;> linarith
  have hwB_nn : ∀ b, 0 ≤ wB b := fun b => Finset.prod_nonneg fun y _ => by
    have hy := abs_le.mp (ht y); cases b y <;> simp [signVal] <;> linarith
  have hwA_sum : ∑ a : ιA → Bool, wA a = 1 := by
    rw [show (∑ a : ιA → Bool, wA a) = ∏ x, ∑ b : Bool, (1 + signVal b * s x) / 2 from
      (Fintype.prod_sum (fun x (b : Bool) => (1 + signVal b * s x) / 2)).symm]
    exact Finset.prod_eq_one fun x _ => by simp [signVal]; ring
  have hwB_sum : ∑ b : ιB → Bool, wB b = 1 := by
    rw [show (∑ b : ιB → Bool, wB b) = ∏ y, ∑ b : Bool, (1 + signVal b * t y) / 2 from
      (Fintype.prod_sum (fun y (b : Bool) => (1 + signVal b * t y) / 2)).symm]
    exact Finset.prod_eq_one fun y _ => by simp [signVal]; ring
  have hconv : ∑ x, ∑ y, M x y * s x * t y =
      ∑ a, ∑ b, (wA a * wB b) * correlationLocalValue M a b := by
    calc ∑ x, ∑ y, M x y * s x * t y
        = ∑ x, ∑ y, ∑ a, ∑ b, M x y * (wA a * signVal (a x)) * (wB b * signVal (b y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← sum_prod_sign_weight_mul s x, ← sum_prod_sign_weight_mul t y]
          change M x y * (∑ a, wA a * signVal (a x)) * (∑ b, wB b * signVal (b y)) = _
          rw [Finset.mul_sum]; conv_lhs => arg 2; ext b; rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, (wA a * wB b) * correlationLocalValue M a b := by
          simp only [correlationLocalValue, Finset.mul_sum]
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hconv]
  calc ∑ a, ∑ b, (wA a * wB b) * correlationLocalValue M a b
      ≤ ∑ a, ∑ b, (wA a * wB b) * correlationLocalBound M :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (correlationLocalValue_le_bound M a b)
            (mul_nonneg (hwA_nn a) (hwB_nn b))
    _ = (∑ a, wA a) * (∑ b, wB b) * correlationLocalBound M := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.sum_mul]
    _ = correlationLocalBound M := by rw [hwA_sum, hwB_sum, one_mul, one_mul]

/-- The quantum expectation value
$\sum_{x,y} M_{xy} \operatorname{tr}(\rho (A_x \otimes B_y))$ of a bipartite correlation Bell
functional $M$ on a two-qubit state $\rho$ with Alice's observables $A$ and Bob's observables
$B$. -/
def correlationQuantumValue {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (M : Matrix ιA ιB ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A : ιA → Matrix (Fin 2) (Fin 2) ℂ) (B : ιB → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ x, ∑ y, M x y * (ρ * (A x ⊗ₖ B y)).trace.re

/-- A two-qubit state $\rho$ violates the bipartite correlation Bell inequality defined by $M$ if
there exist dichotomic projective observables $A_x, B_y$ on $\mathbb{C}^2$ whose quantum
expectation strictly exceeds the local bound of $M$. -/
def ViolatesCorrelationBell {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (M : Matrix ιA ιB ℝ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ (A : ιA → Matrix (Fin 2) (Fin 2) ℂ) (B : ιB → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ x, IsDichotomicObservable (A x)) ∧ (∀ y, IsDichotomicObservable (B y)) ∧
    correlationLocalBound M < correlationQuantumValue M ρ A B

/- ### The CHSH inequality baseline -/

/-- The $2 \times 2$ correlation matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ of the
CHSH Bell inequality. -/
def chshMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, -1]

/-- The classical local bound of the CHSH inequality is $2$. -/
@[category test, AMS 52 81]
theorem correlationLocalBound_chsh : correlationLocalBound chshMatrix = 2 := by
  apply le_antisymm
  · rw [correlationLocalBound_le_iff]
    intro a b
    simp only [correlationLocalValue, Fin.sum_univ_two, chshMatrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> norm_num [signVal]
  · calc (2 : ℝ) = correlationLocalValue chshMatrix (fun _ => true) (fun _ => true) := by
          simp [correlationLocalValue, Fin.sum_univ_two, chshMatrix, signVal]; norm_num
      _ ≤ correlationLocalBound chshMatrix := correlationLocalValue_le_bound _ _ _

/-- Any two-qubit Werner state with visibility $p > 1 / \sqrt{2}$ violates the CHSH inequality. -/
@[category test, AMS 15 81]
theorem chsh_werner_violation_of_gt {p : ℝ} (hp : (Real.sqrt 2)⁻¹ < p) :
    ViolatesCorrelationBell chshMatrix (wernerState p) := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hsqR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsqR]; norm_num
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![1, 0; 0, -1], !![0, 1; 1, 0]]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![-s, -s; -s, s], !![-s, s; s, s]]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · intro y
    fin_cases y <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, s, hcsq] <;> norm_num
  · rw [correlationLocalBound_chsh]
    have hval : correlationQuantumValue chshMatrix (wernerState p) A B = 2 * Real.sqrt 2 * p := by
      simp [correlationQuantumValue, Fin.sum_univ_two, chshMatrix, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, wernerState, singletProjector,
        Matrix.vecMulVec_apply, singletVec, A, B, s, Complex.real_smul]
      have hhalf : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [hhalf]
      ring
    rw [hval]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt := mul_lt_mul_of_pos_left hp (show (0 : ℝ) < 2 * Real.sqrt 2 by positivity)
    rwa [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at hlt

/- ### Vértesi's 2008 family of correlation Bell inequalities $I_{n,n}$ -/

/-- The $n + \binom{n}{2} = \frac{n(n+1)}{2}$ measurement settings per party in Vértesi's
correlation Bell inequality $I_{n,n}$ [Ve08]: $n$ primary settings indexed by `Fin n`, plus
$\binom{n}{2}$ auxiliary settings indexed by ordered pairs `i < j` in `Fin n`. -/
abbrev VertesiSetting (n : ℕ) : Type :=
  Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}

/-- The correlation matrix of Vértesi's Bell inequality [Ve08, Eq. (8)] for $n_A = n_B = n$:
$$I_{n,n} = \sum_{i=1}^n \sum_{j=1}^n a_i b_j + \sum_{1 \le i < j \le n} a_{ij}(b_i - b_j) +
\sum_{1 \le i < j \le n} b_{ij}(a_i - a_j).$$ -/
def vertesiMatrix (n : ℕ) : Matrix (VertesiSetting n) (VertesiSetting n) ℝ
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inr ⟨(i, j), _⟩, Sum.inl k => if k = i then 1 else if k = j then -1 else 0
  | Sum.inl k, Sum.inr ⟨(i, j), _⟩ => if k = i then 1 else if k = j then -1 else 0
  | Sum.inr _, Sum.inr _ => 0

/-- The number of settings per party in $I_{n,n}$ is $n + \binom{n}{2}$. -/
@[category API, AMS 5 81]
theorem card_vertesiSetting (n : ℕ) :
    Fintype.card (VertesiSetting n) = n + n.choose 2 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      have hij : i < j := (Finset.mem_filter.mp hp).2
      simp [Finset.mem_powersetCard, Finset.card_pair hij.ne]
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      have h1 : i₁ < j₁ := (Finset.mem_filter.mp h₁).2
      have h2 : i₂ < j₂ := (Finset.mem_filter.mp h₂).2
      have hmem1 : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
      have hmem2 : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;>
        first | rfl | exact absurd h1 (lt_irrefl _) | exact absurd h1 (lt_asymm h2)
    · intro s hs
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨(i, j), by simp [h], rfl⟩
      · exact ⟨(j, i), by simp [h], Finset.pair_comm j i⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For $n = 30$, Vértesi's inequality $I_{30,30}$ has $465$ settings per party. -/
@[category test, AMS 5 81]
theorem card_vertesiSetting_30 : Fintype.card (VertesiSetting 30) = 465 := by
  rw [card_vertesiSetting]
  decide

/-- Pairwise absolute-difference identity for $\pm 1$-valued assignments:
$\sum_{i < j} |a_i - a_j| = \frac{1}{2}(n^2 - (\sum_i a_i)^2)$. -/
@[category API, AMS 5 52]
theorem sum_abs_sub_signVal (n : ℕ) (f : Fin n → Bool) :
    ∑ p : {p : Fin n × Fin n // p.1 < p.2}, |signVal (f p.1.1) - signVal (f p.1.2)| =
      ((n : ℝ) ^ 2 - (∑ i : Fin n, signVal (f i)) ^ 2) / 2 := by
  have hsq : ∀ x y : Bool, |signVal x - signVal y| = 1 - signVal x * signVal y := fun x y => by
    cases x <;> cases y <;> norm_num [signVal]
  simp_rw [hsq]
  have hsum :
      2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (1 - signVal (f p.1.1) * signVal (f p.1.2)) =
        ∑ i : Fin n, ∑ j : Fin n, (1 - signVal (f i) * signVal (f j)) := by
    rw [← Fintype.sum_prod_type']
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    rw [hsplit, Finset.sum_union, Finset.sum_union]
    · have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
          (1 - signVal (f p.1) * signVal (f p.2)) = 0 :=
        Finset.sum_eq_zero fun ⟨i, j⟩ hp => by
          have hij : i = j := (Finset.mem_filter.mp hp).2
          subst hij; cases f i <;> norm_num [signVal]
      have hsym : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
          (1 - signVal (f p.1) * signVal (f p.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (1 - signVal (f p.1) * signVal (f p.2)) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun _ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
          (fun p hp => ⟨(p.2, p.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun _ _ => by ring)
      have hsub : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
            (1 - signVal (f p.1.1) * signVal (f p.1.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            (1 - signVal (f p.1) * signVal (f p.2)) :=
        (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
          (fun _ => by simp) (fun p => 1 - signVal (f p.1) * signVal (f p.2))).symm
      rw [hdiag, add_zero, hsym, ← two_mul, hsub]
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact lt_asymm h1 h2
    · rw [Finset.disjoint_left]; intro _ h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h <;> exact (ne_of_lt h) (by first | exact h2 | exact h2.symm)
  have htot : ∑ i : Fin n, ∑ j : Fin n, (1 - signVal (f i) * signVal (f j)) =
      (n : ℝ) ^ 2 - (∑ i : Fin n, signVal (f i)) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [sq (∑ i : Fin n, signVal (f i)), Finset.sum_mul]; simp_rw [Finset.mul_sum]; ring
  linarith

/-- Expansion of `correlationLocalValue (vertesiMatrix n)` into Vértesi's form [Ve08, Eq. (8)]. -/
@[category API, AMS 52 81]
theorem correlationLocalValue_vertesi (n : ℕ) (a b : VertesiSetting n → Bool) :
    correlationLocalValue (vertesiMatrix n) a b =
      (∑ i : Fin n, signVal (a (.inl i))) * (∑ j : Fin n, signVal (b (.inl j))) +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        signVal (a (.inr p)) * (signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2))) +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        signVal (b (.inr p)) * (signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2))) := by
  have hpair_eval : ∀ (g : Fin n → ℝ) (p : {p : Fin n × Fin n // p.1 < p.2}),
      ∑ k : Fin n, (if k = p.1.1 then (1 : ℝ) else if k = p.1.2 then -1 else 0) * g k =
        g p.1.1 - g p.1.2 := fun g ⟨⟨i, j⟩, hij⟩ => by
    rw [Finset.sum_eq_add i j hij.ne (fun k _ ⟨hki, hkj⟩ => by simp [hki, hkj])
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h)]
    simp [hij.ne.symm]; ring
  simp only [correlationLocalValue, Fintype.sum_sum_type, vertesiMatrix, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_add_distrib]
  have h1 : ∀ p, ∑ k : Fin n, (if k = p.1.1 then (1 : ℝ) else if k = p.1.2 then -1 else 0) *
        signVal (a (.inr p)) * signVal (b (.inl k)) =
      signVal (a (.inr p)) * (signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2))) := fun p => by
    rw [← hpair_eval (fun k => signVal (b (.inl k))) p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ k : Fin n, ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      (if k = p.1.1 then (1 : ℝ) else if k = p.1.2 then -1 else 0) *
        signVal (a (.inl k)) * signVal (b (.inr p)) =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        signVal (b (.inr p)) * (signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hpair_eval (fun k => signVal (a (.inl k))) p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2]; simp_rw [h1]
  have hprod : ∑ i : Fin n, ∑ j : Fin n, signVal (a (.inl i)) * signVal (b (.inl j)) =
      (∑ i : Fin n, signVal (a (.inl i))) * (∑ j : Fin n, signVal (b (.inl j))) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hprod]; ring

/-- The classical local bound of Vértesi's Bell inequality $I_{n,n}$ is $n^2$ [Ve08]. -/
@[category API, AMS 52 81]
theorem correlationLocalBound_vertesi (n : ℕ) :
    correlationLocalBound (vertesiMatrix n) = (n : ℝ) ^ 2 := by
  apply le_antisymm
  · rw [correlationLocalBound_le_iff]
    intro a b
    rw [correlationLocalValue_vertesi]
    have hle1 : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        signVal (a (.inr p)) * (signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2))) ≤
        ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          |signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2))| :=
      Finset.sum_le_sum fun p _ => by
        cases a (.inr p)
        · simpa [signVal] using neg_le_abs (signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2)))
        · simpa [signVal] using le_abs_self (signVal (b (.inl p.1.1)) - signVal (b (.inl p.1.2)))
    have hle2 : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        signVal (b (.inr p)) * (signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2))) ≤
        ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          |signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2))| :=
      Finset.sum_le_sum fun p _ => by
        cases b (.inr p)
        · simpa [signVal] using neg_le_abs (signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2)))
        · simpa [signVal] using le_abs_self (signVal (a (.inl p.1.1)) - signVal (a (.inl p.1.2)))
    have hpA := sum_abs_sub_signVal n (fun i => a (.inl i))
    have hpB := sum_abs_sub_signVal n (fun j => b (.inl j))
    set SA := ∑ i : Fin n, signVal (a (.inl i))
    set SB := ∑ j : Fin n, signVal (b (.inl j))
    nlinarith [sq_nonneg (SA - SB)]
  · calc (n : ℝ) ^ 2
        = correlationLocalValue (vertesiMatrix n) (fun _ => true) (fun _ => true) := by
          rw [correlationLocalValue_vertesi]; simp [signVal, sq]
      _ ≤ correlationLocalBound (vertesiMatrix n) := correlationLocalValue_le_bound _ _ _

/- ### Grothendieck's constant of order $d$ -/

/-- Grothendieck's constant $K_G(d)$ of order $d$: the smallest constant $K \in \mathbb{R}$ such
that for every finite real matrix $M \in \mathbb{R}^{m_A \times m_B}$ and unit vectors
$u_x, v_y \in \mathbb{R}^d$,
$$\sum_{x,y} M_{xy} \langle u_x, v_y \rangle \le
K \cdot \max_{a_x, b_y \in \{-1, 1\}} \sum_{x,y} M_{xy} a_x b_y.$$ -/
noncomputable def grothendieckConstant (d : ℕ) : ℝ :=
  sInf {K : ℝ | ∀ (mA mB : ℕ) (M : Matrix (Fin mA) (Fin mB) ℝ)
    (u : Fin mA → EuclideanSpace ℝ (Fin d)) (v : Fin mB → EuclideanSpace ℝ (Fin d)),
    (∀ x, ‖u x‖ = 1) → (∀ y, ‖v y‖ = 1) →
    ∑ x, ∑ y, M x y * ⟪u x, v y⟫ ≤ K * correlationLocalBound M}

/-- The defining set of `grothendieckConstant d` always contains `d`. -/
@[category API, AMS 46 52]
theorem dim_mem_grothendieckSet (d : ℕ) :
    (d : ℝ) ∈ {K : ℝ | ∀ (mA mB : ℕ) (M : Matrix (Fin mA) (Fin mB) ℝ)
      (u : Fin mA → EuclideanSpace ℝ (Fin d)) (v : Fin mB → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ = 1) → (∀ y, ‖v y‖ = 1) →
      ∑ x, ∑ y, M x y * ⟪u x, v y⟫ ≤ K * correlationLocalBound M} := by
  intro mA mB M u v hu hv
  have hinner : ∀ x y, M x y * ⟪u x, v y⟫ = ∑ k : Fin d, M x y * u x k * v y k := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc, mul_comm]
  simp_rw [hinner]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  calc ∑ k : Fin d, ∑ x, ∑ y, M x y * u x k * v y k
      ≤ ∑ _k : Fin d, correlationLocalBound M := by
        refine Finset.sum_le_sum fun k _ => sum_mul_le_correlationLocalBound M
          (fun x => u x k) (fun y => v y k) ?_ ?_
        · intro x; calc |u x k| = ‖u x k‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖u x‖ := PiLp.norm_apply_le (u x) k
            _ = 1 := hu x
        · intro y; calc |v y k| = ‖v y k‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖v y‖ := PiLp.norm_apply_le (v y) k
            _ = 1 := hv y
    _ = (d : ℝ) * correlationLocalBound M := by simp

/-- For $d \ge 1$, every valid Grothendieck constant for $\mathbb{R}^d$ is at least $1$. -/
@[category API, AMS 46 52]
theorem one_le_of_mem_grothendieckSet {d : ℕ} (hd : 1 ≤ d) {K : ℝ}
    (hK : K ∈ {K : ℝ | ∀ (mA mB : ℕ) (M : Matrix (Fin mA) (Fin mB) ℝ)
      (u : Fin mA → EuclideanSpace ℝ (Fin d)) (v : Fin mB → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ = 1) → (∀ y, ‖v y‖ = 1) →
      ∑ x, ∑ y, M x y * ⟪u x, v y⟫ ≤ K * correlationLocalBound M}) : 1 ≤ K := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have h := hK 1 1 !![1] (fun _ => e) (fun _ => e) (fun _ => he) (fun _ => he)
  have hlb : correlationLocalBound (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    apply le_antisymm
    · rw [correlationLocalBound_le_iff]; intro a b
      simp only [correlationLocalValue, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_fin_one]
      cases a 0 <;> cases b 0 <;> norm_num [signVal]
    · calc (1 : ℝ) = correlationLocalValue !![1] (fun _ => true) (fun _ => true) := by
            simp [correlationLocalValue, signVal]
        _ ≤ _ := correlationLocalValue_le_bound _ _ _
  simpa [hlb, real_inner_self_eq_norm_sq, he] using h

/-- For every $d \ge 1$, $1 \le K_G(d)$. -/
@[category API, AMS 46 52]
theorem one_le_grothendieckConstant {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ grothendieckConstant d :=
  le_csInf ⟨(d : ℝ), dim_mem_grothendieckSet d⟩ fun _ hK => one_le_of_mem_grothendieckSet hd hK

/-- For every $d \ge 1$, Grothendieck's constant satisfies $K_G(d) \le d$. -/
@[category API, AMS 46 52]
theorem grothendieckConstant_le_dim {d : ℕ} (hd : 1 ≤ d) :
    grothendieckConstant d ≤ d :=
  csInf_le ⟨1, fun _ hK => one_le_of_mem_grothendieckSet hd hK⟩ (dim_mem_grothendieckSet d)

/-- The CHSH configuration of unit vectors in $\mathbb{R}^3$ gives the baseline lower bound
$\sqrt{2} \le K_G(3)$. -/
@[category test, AMS 46 52 81]
theorem sqrt_two_le_grothendieckConstant_three : Real.sqrt 2 ≤ grothendieckConstant 3 := by
  apply le_csInf ⟨(3 : ℝ), dim_mem_grothendieckSet 3⟩
  intro K hK
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![s, s, 0], WithLp.toLp 2 ![s, -s, 0]]
  have hu : ∀ x, ‖u x‖ = 1 := fun x => by
    fin_cases x <;> simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hv : ∀ y, ‖v y‖ = 1 := fun y => by
    fin_cases y <;> simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_three, hs2] <;> norm_num
  have h := hK 2 2 chshMatrix u v hu hv
  rw [correlationLocalBound_chsh] at h
  have hlhs : ∑ x, ∑ y, chshMatrix x y * ⟪u x, v y⟫ = 2 * Real.sqrt 2 := by
    simp only [Fin.sum_univ_two, chshMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, u, v, WithLp.ofLp_toLp, star_trivial]
    have hsqrt : 4 * s = 2 * Real.sqrt 2 := by
      dsimp only [s]
      have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  linarith

/- ### Main problem and solved variants -/

/--
**Open Quantum Problem 19: Stronger Bell inequalities for Werner states?**

Does there exist a bipartite correlation Bell inequality that is strictly stronger than the CHSH
inequality for two-qubit Werner states, i.e., violated by $\rho_W(p)$ on a strictly wider
visibility range $(p_c, 1]$ with $p_c < 1 / \sqrt{2}$?

**Answer: yes.** Proved by Vértesi [Ve08], who constructed an explicit family $I_{n,n}$ with
$n = 30$ ($465$ settings per party) already beating the CHSH threshold $1 / \sqrt{2}$.
-/
@[category research solved, question, AMS 46 52 81]
theorem stronger_bell_inequality_werner :
    ∃ (mA mB : ℕ) (M : Matrix (Fin mA) (Fin mB) ℝ) (p_c : ℝ),
      0 ≤ p_c ∧ p_c < (Real.sqrt 2)⁻¹ ∧
      ∀ p ∈ Set.Ioc p_c 1, ViolatesCorrelationBell M (wernerState p) := by
  sorry

/--
Vértesi [Ve08]: the explicit $465$-setting correlation Bell inequality $I_{30,30}$ is strictly
stronger than CHSH for two-qubit Werner states, violating local realism on $(p_c, 1]$ for some
$p_c < 1 / \sqrt{2}$ (specifically $p_c < 1 / 1.415199$).
-/
@[category research solved, AMS 46 52 81]
theorem stronger_bell_inequality_werner.variants.vertesi_30 :
    ∃ p_c : ℝ, 0 ≤ p_c ∧ p_c < (Real.sqrt 2)⁻¹ ∧
      ∀ p ∈ Set.Ioc p_c 1, ViolatesCorrelationBell (vertesiMatrix 30) (wernerState p) := by
  sorry

/--
Vértesi [Ve08]: Grothendieck's constant of order $3$ strictly exceeds $\sqrt{2}$.
By the Acín–Gisin–Toner theorem [AGT06], this is equivalent to the existence of bipartite
correlation Bell inequalities stronger than CHSH for two-qubit Werner states.
-/
@[category research solved, AMS 46 52 81]
theorem stronger_bell_inequality_werner.variants.grothendieck_three_gt_sqrt_two :
    Real.sqrt 2 < grothendieckConstant 3 := by
  sorry

/--
Vértesi [Ve08]: quantitative lower bound $K_G(3) \ge 1.4172$ (obtained via $I_{100,100}$), which
implies that two-qubit Werner states are nonlocal for $p > 1 / 1.4172 \approx 0.70562$.
-/
@[category research solved, AMS 46 52 81]
theorem stronger_bell_inequality_werner.variants.vertesi_bound :
    (14172 : ℝ) / 10000 ≤ grothendieckConstant 3 := by
  sorry

/--
Acín, Gisin and Toner [AGT06]: for physical visibilities $0 \le p \le 1$, the two-qubit Werner
state $\rho_W(p)$ violates some bipartite correlation Bell inequality with dichotomic projective
measurements if and only if $p > 1 / K_G(3)$.
-/
@[category research solved, AMS 46 52 81]
theorem stronger_bell_inequality_werner.variants.acin_gisin_toner (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ (mA mB : ℕ) (M : Matrix (Fin mA) (Fin mB) ℝ),
      ViolatesCorrelationBell M (wernerState p)) ↔ (grothendieckConstant 3)⁻¹ < p := by
  sorry

/--
Baseline CHSH visibility threshold for two-qubit Werner states: for $0 \le p \le 1$, $\rho_W(p)$
violates the CHSH inequality if and only if $p > 1 / \sqrt{2}$.
-/
@[category textbook, AMS 15 81]
theorem stronger_bell_inequality_werner.variants.chsh_threshold (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ViolatesCorrelationBell chshMatrix (wernerState p) ↔ (Real.sqrt 2)⁻¹ < p := by
  sorry

end OpenQuantumProblem19
