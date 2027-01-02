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
# Open Quantum Problem 16: Complexity of product preparations

**Problem:** Let $|\psi\rangle$ be a pure state of $m$ qubits. What can be said about the
algorithmic complexity of preparing the $n$-copy product state $|\psi\rangle^{\otimes n}$ from
$|0^{nm}\rangle$, asymptotically as a function of $n$ and the algorithmic complexity of preparing a
single copy of $|\psi\rangle$?

Following Knill, Ortiz, and Somma in the Open Quantum Problems collection [KW05, Problem 16], we
adopt the continuous Pauli-rotation gate model: the allowed gates on $k$ qubits are the unitaries
$e^{i \phi \sigma_u} = \cos(\phi) I + i \sin(\phi) \sigma_u$, where $\sigma_u$ is a tensor product
of single-qubit Pauli matrices ($I, X, Y, Z$) and the gate cost is $|\phi|$. The exact preparation
complexity $C(|\psi\rangle)$ is the infimum of $\sum_j |\phi_j|$ over all circuits mapping
$|0^m\rangle$ to $|\psi\rangle$ up to global phase, and the $\varepsilon$-approximate preparation
complexity $C_\varepsilon(|\psi\rangle)$ relaxes exact preparation to pure-state trace distance
$\sqrt{1 - |\langle \phi | \psi \rangle|^2} \le \varepsilon$.

Repeating a single-copy preparation circuit independently across $n$ registers yields the baseline
subadditivity bound $C(|\psi\rangle^{\otimes n}) \le n\, C(|\psi\rangle)$ (proved below as
`exactPrepComplexity_tensorPower_le`). Because $|\psi\rangle$ is known, state-dependent cloning
might asymptotically outperform preparing $n$ copies independently.

We formalize the main asymptotic question via the worst-case extremal function
$$F(n, m, k) = \sup \{ C(|\psi\rangle^{\otimes n}) : |\psi\rangle \in (\mathbb{C}^2)^{\otimes m},
\; C(|\psi\rangle) \le k \}$$
(`complexity_of_product_preparations`), its $\varepsilon$-approximate counterpart
(`complexity_of_product_preparations.variants.approximate`), and the yes/no questions of whether
strictly sublinear worst-case scaling or strictly smaller amortized per-copy cost can be achieved
(`complexity_of_product_preparations.variants.sublinear`,
`complexity_of_product_preparations.variants.amortized_speedup`).

*References:*
- Open Quantum Problems, Problem 16:
  <https://oqp.iqoqi.oeaw.ac.at/complexity-of-product-preparations>
- Open Quantum Problems master list:
  <https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems>
- Formal Conjectures issue #3430:
  <https://github.com/google-deepmind/formal-conjectures/issues/3430>
- [KW05] O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  Problem 16 (E. Knill, G. Ortiz, and R. Somma, 2003),
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [Kn95] E. Knill, *Approximation by quantum circuits*,
  [arXiv:quant-ph/9508006](https://arxiv.org/abs/quant-ph/9508006).
- [MB05] C. E. Mora and H. J. Briegel, *Algorithmic complexity and entanglement of quantum states*,
  Phys. Rev. Lett. 95, 200503 (2005),
  [arXiv:quant-ph/0505200](https://arxiv.org/abs/quant-ph/0505200).
- [SIGA05] V. Scarani, S. Iblisdir, N. Gisin, and A. Acín, *Quantum cloning*,
  Rev. Mod. Phys. 77, 1225–1256 (2005),
  [arXiv:quant-ph/0511088](https://arxiv.org/abs/quant-ph/0511088).
- [PB11] M. Plesch and Č. Brukner, *Quantum-state preparation with universal gate decompositions*,
  Phys. Rev. A 83, 032302 (2011),
  [arXiv:1003.5760](https://arxiv.org/abs/1003.5760).
- [ICKHC16] R. Iten, R. Colbeck, I. Kukuljan, J. Home, and M. Christandl,
  *Quantum circuits for isometries*, Phys. Rev. A 93, 032318 (2016),
  [arXiv:1501.06911](https://arxiv.org/abs/1501.06911).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem16

noncomputable section

/-- The computational basis of $m$ qubits, indexed by bitstrings `Fin m → Fin 2`. -/
abbrev QubitBasis (m : ℕ) : Type := Fin m → Fin 2

/-- A complex state vector on $m$ qubits, i.e., an element of $(\mathbb{C}^2)^{\otimes m}$. -/
abbrev StateVec (m : ℕ) : Type := QubitBasis m → ℂ

/-- The Hermitian inner product $\langle \psi | \phi \rangle = \sum_x \overline{\psi(x)} \phi(x)$
on $m$-qubit state vectors. -/
def innerProd {m : ℕ} (ψ φ : StateVec m) : ℂ :=
  ∑ x : QubitBasis m, star (ψ x) * φ x

/-- The squared Euclidean norm $\|\psi\|_2^2 = \sum_x |\psi(x)|^2$ of an $m$-qubit state vector. -/
def normSq {m : ℕ} (ψ : StateVec m) : ℝ :=
  ∑ x : QubitBasis m, ‖ψ x‖ ^ 2

/-- A state vector $|\psi\rangle \in (\mathbb{C}^2)^{\otimes m}$ represents a pure quantum state
when it has unit Euclidean norm. -/
def IsPureState {m : ℕ} (ψ : StateVec m) : Prop :=
  normSq ψ = 1

/-- The all-zero computational basis state $|0^m\rangle$ on $m$ qubits. -/
def zeroState (m : ℕ) : StateVec m :=
  fun x => if x = 0 then 1 else 0

/-- The $n$-fold tensor power $|\psi\rangle^{\otimes n}$ of an $m$-qubit state vector
$|\psi\rangle$, viewed on $n m$ qubits via
`finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)`. -/
def tensorPower (n : ℕ) {m : ℕ} (ψ : StateVec m) : StateVec (n * m) :=
  fun x => ∏ r : Fin n, ψ (fun j => x (finProdFinEquiv (r, j)))

/-- The pure-state fidelity $F(|\psi\rangle, |\phi\rangle) = |\langle \psi | \phi \rangle|^2$. -/
def pureStateFidelity {m : ℕ} (ψ φ : StateVec m) : ℝ :=
  ‖innerProd ψ φ‖ ^ 2

/-- The pure-state trace distance
$D(|\psi\rangle, |\phi\rangle) =
\frac{1}{2} \||\psi\rangle\langle\psi| - |\phi\rangle\langle\phi|\|_1
= \sqrt{1 - |\langle \psi | \phi \rangle|^2}$. -/
def pureStateTraceDist {m : ℕ} (ψ φ : StateVec m) : ℝ :=
  Real.sqrt (1 - pureStateFidelity ψ φ)

/-- The four single-qubit Pauli operators $I, X, Y, Z$. -/
inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- The $2 \times 2$ complex matrix representation of a single-qubit Pauli operator. -/
def pauliMatrix : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- An $m$-qubit Pauli string, specifying a single-qubit Pauli operator on each qubit. -/
abbrev PauliString (m : ℕ) : Type := Fin m → Pauli

/-- The $2^m \times 2^m$ Pauli-string operator $\sigma_u = \bigotimes_{j=1}^m \sigma_{u_j}$
acting on $m$ qubits. -/
def pauliStringMatrix {m : ℕ} (u : PauliString m) : Matrix (QubitBasis m) (QubitBasis m) ℂ :=
  fun x y => ∏ j : Fin m, pauliMatrix (u j) (x j) (y j)

/-- The Pauli-rotation gate $e^{i \phi \sigma_u} = \cos(\phi) I + i \sin(\phi) \sigma_u$
(using $\sigma_u^2 = I$). -/
def pauliRotation {m : ℕ} (u : PauliString m) (φ : ℝ) : Matrix (QubitBasis m) (QubitBasis m) ℂ :=
  (Complex.cos φ) • (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) +
    (Complex.I * Complex.sin φ) • pauliStringMatrix u

/-- A quantum circuit in the Pauli-rotation gate model on $m$ qubits, represented as a finite list
of Pauli-rotation gates $(u_j, \phi_j)$ applied from right to left in matrix multiplication. -/
abbrev PauliCircuit (m : ℕ) : Type := List (PauliString m × ℝ)

/-- The total algorithmic cost $\sum_j |\phi_j|$ of a Pauli-rotation circuit. -/
def circuitCost {m : ℕ} (c : PauliCircuit m) : ℝ :=
  (c.map fun g => |g.2|).sum

/-- The unitary operator implemented by a Pauli-rotation circuit. -/
def circuitUnitary {m : ℕ} (c : PauliCircuit m) : Matrix (QubitBasis m) (QubitBasis m) ℂ :=
  (c.map fun g => pauliRotation g.1 g.2).prod

/-- The $m$-qubit output state $U_c |0^m\rangle$ prepared by a Pauli-rotation circuit $c$. -/
def circuitOutput {m : ℕ} (c : PauliCircuit m) : StateVec m :=
  circuitUnitary c *ᵥ zeroState m

/-- A Pauli-rotation circuit $c$ exactly prepares $|\psi\rangle$ if it maps $|0^m\rangle$ to
$|\psi\rangle$ up to a global phase $e^{i \theta}$. -/
def Prepares {m : ℕ} (c : PauliCircuit m) (ψ : StateVec m) : Prop :=
  ∃ θ : ℝ, circuitOutput c = Complex.exp (Complex.I * θ) • ψ

/-- A state vector $|\psi\rangle$ is exactly preparable by a finite Pauli-rotation circuit. -/
def IsPreparable {m : ℕ} (ψ : StateVec m) : Prop :=
  ∃ c : PauliCircuit m, Prepares c ψ

/-- A Pauli-rotation circuit $c$ prepares $|\psi\rangle$ within trace distance $\varepsilon$. -/
def ApproxPrepares {m : ℕ} (ε : ℝ) (c : PauliCircuit m) (ψ : StateVec m) : Prop :=
  pureStateTraceDist (circuitOutput c) ψ ≤ ε

/-- A state vector $|\psi\rangle$ is $\varepsilon$-approximately preparable by a finite
Pauli-rotation circuit. -/
def IsApproxPreparable {m : ℕ} (ε : ℝ) (ψ : StateVec m) : Prop :=
  ∃ c : PauliCircuit m, ApproxPrepares ε c ψ

/-- The exact preparation complexity $C(|\psi\rangle)$ in the Pauli-rotation gate model: the
infimum of total gate costs $\sum_j |\phi_j|$ over circuits preparing $|\psi\rangle$ from
$|0^m\rangle$ up to global phase. -/
def exactPrepComplexity {m : ℕ} (ψ : StateVec m) : ℝ :=
  sInf { r : ℝ | ∃ c : PauliCircuit m, Prepares c ψ ∧ circuitCost c = r }

/-- The $\varepsilon$-approximate preparation complexity $C_\varepsilon(|\psi\rangle)$ in the
Pauli-rotation gate model. -/
def approxPrepComplexity {m : ℕ} (ε : ℝ) (ψ : StateVec m) : ℝ :=
  sInf { r : ℝ | ∃ c : PauliCircuit m, ApproxPrepares ε c ψ ∧ circuitCost c = r }

/-- The worst-case exact $n$-copy preparation complexity
$F(n, m, k) = \sup \{ C(|\psi\rangle^{\otimes n}) : |\psi\rangle \in (\mathbb{C}^2)^{\otimes m},
\; C(|\psi\rangle) \le k \}$. Every pure state on $m$ qubits is preparable by a finite product
of Pauli rotations (since Pauli strings span all Hermitian $2^m \times 2^m$ matrices); the
`IsPreparable` conjunct avoids the `sInf ∅ = 0` convention in Lean. -/
def extremalProductComplexity (n m : ℕ) (k : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ψ : StateVec m, IsPureState ψ ∧ IsPreparable ψ ∧
    exactPrepComplexity ψ ≤ k ∧ exactPrepComplexity (tensorPower n ψ) = r }

/-- The worst-case $\varepsilon$-approximate $n$-copy preparation complexity
$F_\varepsilon(n, m, k) = \sup \{ C_\varepsilon(|\psi\rangle^{\otimes n}) :
|\psi\rangle \in (\mathbb{C}^2)^{\otimes m}, \; C_\varepsilon(|\psi\rangle) \le k \}$. -/
def extremalApproxProductComplexity (ε : ℝ) (n m : ℕ) (k : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ψ : StateVec m, IsPureState ψ ∧ IsApproxPreparable ε ψ ∧
    approxPrepComplexity ε ψ ≤ k ∧ approxPrepComplexity ε (tensorPower n ψ) = r }

/-- Lift an $m$-qubit Pauli string $u$ to act on the $r$-th register of $n$ copies of $m$ qubits,
acting as the identity $I$ on all other registers. -/
def liftPauliString {n m : ℕ} (r : Fin n) (u : PauliString m) : PauliString (n * m) :=
  fun q =>
    let p := finProdFinEquiv.symm q
    if p.1 = r then u p.2 else Pauli.I

/-- Lift a Pauli-rotation circuit on $m$ qubits to act on the $r$-th register of $n m$ qubits. -/
def liftCircuit {n m : ℕ} (r : Fin n) (c : PauliCircuit m) : PauliCircuit (n * m) :=
  c.map fun g => (liftPauliString r g.1, g.2)

/-- Repeat an $m$-qubit Pauli-rotation circuit independently across all $n$ registers of $n m$
qubits. -/
def repeatCircuit (n : ℕ) {m : ℕ} (c : PauliCircuit m) : PauliCircuit (n * m) :=
  (List.finRange n).flatMap fun r => liftCircuit r c

/-! ### Basic API and unit tests -/

/-- Each single-qubit Pauli matrix is Hermitian. -/
@[category API, AMS 15 81]
theorem pauliMatrix_isHermitian (p : Pauli) : (pauliMatrix p).IsHermitian := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-- Each single-qubit Pauli matrix is involutory: $\sigma_p^2 = I$. -/
@[category API, AMS 15 81]
theorem pauliMatrix_mul_self (p : Pauli) : pauliMatrix p * pauliMatrix p = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every $m$-qubit Pauli-string operator $\sigma_u$ is Hermitian. -/
@[category API, AMS 15 81]
theorem pauliStringMatrix_isHermitian {m : ℕ} (u : PauliString m) :
    (pauliStringMatrix u).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (pauliMatrix_isHermitian (u j)) (x j)) (y j)

/-- Every $m$-qubit Pauli-string operator is involutory: $\sigma_u^2 = I$. -/
@[category API, AMS 15 81]
theorem pauliStringMatrix_mul_self {m : ℕ} (u : PauliString m) :
    pauliStringMatrix u * pauliStringMatrix u = 1 := by
  ext x y
  simp only [Matrix.mul_apply, pauliStringMatrix]
  have hprod :
      (∑ z : QubitBasis m, (∏ j : Fin m, pauliMatrix (u j) (x j) (z j)) *
        (∏ j : Fin m, pauliMatrix (u j) (z j) (y j))) =
      ∏ j : Fin m, ∑ b : Fin 2, pauliMatrix (u j) (x j) b * pauliMatrix (u j) b (y j) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j b => pauliMatrix (u j) (x j) b * pauliMatrix (u j) b (y j)).symm
  rw [hprod]
  have hfactor : ∀ j : Fin m,
      (∑ b : Fin 2, pauliMatrix (u j) (x j) b * pauliMatrix (u j) b (y j)) =
      if x j = y j then 1 else 0 := by
    intro j
    have h := congrFun (congrFun (pauliMatrix_mul_self (u j)) (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hfactor]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [Matrix.one_apply_ne hxy]
    have hex : ∃ j : Fin m, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Every Pauli-string operator is unitary. -/
@[category API, AMS 15 81]
theorem pauliStringMatrix_mem_unitaryGroup {m : ℕ} (u : PauliString m) :
    pauliStringMatrix u ∈ Matrix.unitaryGroup (QubitBasis m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (pauliStringMatrix u)ᴴ * pauliStringMatrix u = 1
  rw [pauliStringMatrix_isHermitian u, pauliStringMatrix_mul_self u]

/-- The all-identity Pauli string represents the identity matrix. -/
@[category test, AMS 15 81]
theorem pauliStringMatrix_allI (m : ℕ) :
    pauliStringMatrix (fun _ : Fin m => Pauli.I) = 1 := by
  ext x y
  simp only [pauliStringMatrix]
  have hI : ∀ j : Fin m, pauliMatrix Pauli.I (x j) (y j) = if x j = y j then 1 else 0 := by
    intro j
    generalize x j = a
    generalize y j = b
    fin_cases a <;> fin_cases b <;> simp [pauliMatrix]
  simp_rw [hI]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [Matrix.one_apply_ne hxy]
    have hex : ∃ j : Fin m, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- A zero-angle Pauli rotation is the identity matrix. -/
@[category test, AMS 15 81]
theorem pauliRotation_zero {m : ℕ} (u : PauliString m) :
    pauliRotation u 0 = 1 := by
  simp [pauliRotation]

/-- Pauli rotations around the same Pauli string form a one-parameter group:
$e^{i \phi \sigma_u} e^{i \psi \sigma_u} = e^{i (\phi + \psi) \sigma_u}$. -/
@[category API, AMS 15 81]
theorem pauliRotation_add {m : ℕ} (u : PauliString m) (φ ψ : ℝ) :
    pauliRotation u φ * pauliRotation u ψ = pauliRotation u (φ + ψ) := by
  simp only [pauliRotation, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, pauliStringMatrix_mul_self, smul_add, smul_smul]
  have h1 : (Complex.cos ψ * Complex.cos φ) • (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) +
      (Complex.I * Complex.sin ψ * (Complex.I * Complex.sin φ)) • 1 =
      (Complex.cos ↑(φ + ψ)) • 1 := by
    rw [← add_smul]
    congr 1
    push_cast
    rw [Complex.cos_add]
    ring_nf
    simp [Complex.I_sq]
    ring
  have h2 : (Complex.cos ψ * (Complex.I * Complex.sin φ)) • pauliStringMatrix u +
      (Complex.I * Complex.sin ψ * Complex.cos φ) • pauliStringMatrix u =
      (Complex.I * Complex.sin ↑(φ + ψ)) • pauliStringMatrix u := by
    rw [← add_smul]
    congr 1
    push_cast
    rw [Complex.sin_add]
    ring
  calc
    (Complex.cos ψ * Complex.cos φ) • (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) +
      (Complex.cos ψ * (Complex.I * Complex.sin φ)) • pauliStringMatrix u +
      ((Complex.I * Complex.sin ψ * Complex.cos φ) • pauliStringMatrix u +
        (Complex.I * Complex.sin ψ * (Complex.I * Complex.sin φ)) • 1)
      = ((Complex.cos ψ * Complex.cos φ) • 1 +
          (Complex.I * Complex.sin ψ * (Complex.I * Complex.sin φ)) • 1) +
        ((Complex.cos ψ * (Complex.I * Complex.sin φ)) • pauliStringMatrix u +
          (Complex.I * Complex.sin ψ * Complex.cos φ) • pauliStringMatrix u) := by abel
    _ = (Complex.cos ↑(φ + ψ)) • 1 + (Complex.I * Complex.sin ↑(φ + ψ)) • pauliStringMatrix u := by
      rw [h1, h2]

/-- The conjugate transpose of $e^{i \phi \sigma_u}$ is $e^{-i \phi \sigma_u}$. -/
@[category API, AMS 15 81]
theorem pauliRotation_conjTranspose {m : ℕ} (u : PauliString m) (φ : ℝ) :
    (pauliRotation u φ)ᴴ = pauliRotation u (-φ) := by
  simp only [pauliRotation, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  have hc : star (Complex.cos (φ : ℂ)) = Complex.cos ((-φ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_cos]
    simp
  have hs : star (Complex.I * Complex.sin (φ : ℂ)) = Complex.I * Complex.sin ((-φ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_sin]
    push_cast
    rw [Complex.sin_neg]
    ring
  rw [hc, hs, pauliStringMatrix_isHermitian u]

/-- Every Pauli-rotation gate $e^{i \phi \sigma_u}$ is unitary. -/
@[category API, AMS 15 81]
theorem pauliRotation_mem_unitaryGroup {m : ℕ} (u : PauliString m) (φ : ℝ) :
    pauliRotation u φ ∈ Matrix.unitaryGroup (QubitBasis m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (pauliRotation u φ)ᴴ * pauliRotation u φ = 1
  rw [pauliRotation_conjTranspose, pauliRotation_add, neg_add_cancel, pauliRotation_zero]

/-- The operator implemented by any Pauli-rotation circuit is unitary. -/
@[category API, AMS 15 81]
theorem circuitUnitary_mem_unitaryGroup {m : ℕ} (c : PauliCircuit m) :
    circuitUnitary c ∈ Matrix.unitaryGroup (QubitBasis m) ℂ := by
  induction c with
  | nil => simp [circuitUnitary, one_mem]
  | cons g gs ih =>
    simp only [circuitUnitary, List.map_cons, List.prod_cons]
    exact mul_mem (pauliRotation_mem_unitaryGroup g.1 g.2) ih

/-- The cost of every Pauli-rotation circuit is nonnegative. -/
@[category API, AMS 68 81]
theorem circuitCost_nonneg {m : ℕ} (c : PauliCircuit m) : 0 ≤ circuitCost c := by
  induction c with
  | nil => simp [circuitCost]
  | cons g gs ih =>
    simp only [circuitCost, List.map_cons, List.sum_cons]
    exact add_nonneg (abs_nonneg g.2) ih

/-- The empty circuit has zero cost. -/
@[category test, AMS 68 81]
theorem circuitCost_nil (m : ℕ) : circuitCost ([] : PauliCircuit m) = 0 := by
  simp [circuitCost]

/-- Circuit cost is additive under concatenation. -/
@[category API, AMS 68 81]
theorem circuitCost_append {m : ℕ} (c₁ c₂ : PauliCircuit m) :
    circuitCost (c₁ ++ c₂) = circuitCost c₁ + circuitCost c₂ := by
  simp [circuitCost]

/-- Circuit unitaries compose multiplicatively under concatenation. -/
@[category API, AMS 15 81]
theorem circuitUnitary_append {m : ℕ} (c₁ c₂ : PauliCircuit m) :
    circuitUnitary (c₁ ++ c₂) = circuitUnitary c₁ * circuitUnitary c₂ := by
  simp [circuitUnitary]

/-- The all-zero computational basis state $|0^m\rangle$ is a pure state. -/
@[category test, AMS 15 81]
theorem isPureState_zeroState (m : ℕ) : IsPureState (zeroState m) := by
  simp [IsPureState, normSq, zeroState, apply_ite]

/-- The inner product $\langle \psi | \psi \rangle$ equals the squared Euclidean norm. -/
@[category API, AMS 15 81]
theorem innerProd_self {m : ℕ} (ψ : StateVec m) :
    innerProd ψ ψ = (normSq ψ : ℂ) := by
  simp only [innerProd, normSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Unitary operators preserve the inner product on $m$-qubit state vectors. -/
@[category API, AMS 15 81]
theorem innerProd_unitary_mulVec {m : ℕ} {U : Matrix (QubitBasis m) (QubitBasis m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitBasis m) ℂ) (ψ φ : StateVec m) :
    innerProd (U *ᵥ ψ) (U *ᵥ φ) = innerProd ψ φ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    innerProd (U *ᵥ ψ) (U *ᵥ φ)
      = dotProduct (star (U *ᵥ ψ)) (U *ᵥ φ) := rfl
    _ = dotProduct (star ψ ᵥ* Uᴴ) (U *ᵥ φ) := by rw [Matrix.star_mulVec]
    _ = dotProduct (star ψ) ((Uᴴ * U) *ᵥ φ) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = innerProd ψ φ := by rw [hU', Matrix.one_mulVec]; rfl

/-- Unitary operators preserve pure states. -/
@[category API, AMS 15 81]
theorem isPureState_unitary_mulVec {m : ℕ} {U : Matrix (QubitBasis m) (QubitBasis m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitBasis m) ℂ) {ψ : StateVec m} (hψ : IsPureState ψ) :
    IsPureState (U *ᵥ ψ) := by
  have h : (normSq (U *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [← innerProd_self, ← innerProd_self, innerProd_unitary_mulVec hU]
  exact_mod_cast h.trans (congrArg Complex.ofReal hψ)

/-- The output of every Pauli-rotation circuit is a pure state. -/
@[category API, AMS 15 81]
theorem isPureState_circuitOutput {m : ℕ} (c : PauliCircuit m) :
    IsPureState (circuitOutput c) :=
  isPureState_unitary_mulVec (circuitUnitary_mem_unitaryGroup c) (isPureState_zeroState m)

/-- The inner product of $n$-fold tensor powers is the $n$-th power of the single-copy inner
product: $\langle \psi^{\otimes n} | \phi^{\otimes n} \rangle = \langle \psi | \phi \rangle^n$. -/
@[category API, AMS 15 81]
theorem innerProd_tensorPower (n : ℕ) {m : ℕ} (ψ φ : StateVec m) :
    innerProd (tensorPower n ψ) (tensorPower n φ) = (innerProd ψ φ) ^ n := by
  let e : QubitBasis (n * m) ≃ (Fin n → QubitBasis m) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans (Equiv.curry _ _ _)
  have he : ∀ (x : QubitBasis (n * m)) (r : Fin n) (j : Fin m),
      e x r j = x (finProdFinEquiv (r, j)) := by
    intro x r j
    simp [e]
  calc
    innerProd (tensorPower n ψ) (tensorPower n φ)
      = ∑ x : QubitBasis (n * m), ∏ r : Fin n, star (ψ (e x r)) * φ (e x r) := by
        simp only [innerProd, tensorPower, star_prod, ← Finset.prod_mul_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun r _ => ?_
        have hfun : (fun j => x (finProdFinEquiv (r, j))) = e x r := funext fun j => (he x r j).symm
        rw [hfun]
    _ = ∑ y : Fin n → QubitBasis m, ∏ r : Fin n, star (ψ (y r)) * φ (y r) :=
        Equiv.sum_comp e (fun y => ∏ r : Fin n, star (ψ (y r)) * φ (y r))
    _ = ∏ _r : Fin n, ∑ z : QubitBasis m, star (ψ z) * φ z :=
        (Fintype.prod_sum fun (_r : Fin n) (z : QubitBasis m) => star (ψ z) * φ z).symm
    _ = (innerProd ψ φ) ^ n := by simp [innerProd]

/-- Tensor powers of pure states are pure states. -/
@[category API, AMS 15 81]
theorem isPureState_tensorPower (n : ℕ) {m : ℕ} {ψ : StateVec m} (hψ : IsPureState ψ) :
    IsPureState (tensorPower n ψ) := by
  have h : (normSq (tensorPower n ψ) : ℂ) = 1 := by
    rw [← innerProd_self, innerProd_tensorPower, innerProd_self, hψ]
    simp
  exact_mod_cast h

/-- The $n$-fold tensor power of $|0^m\rangle$ is $|0^{nm}\rangle$. -/
@[category test, AMS 15 81]
theorem tensorPower_zeroState (n m : ℕ) :
    tensorPower n (zeroState m) = zeroState (n * m) := by
  ext x
  simp only [tensorPower, zeroState]
  by_cases hx : x = 0
  · subst hx
    have h0 : (fun _ : Fin m => (0 : Fin 2)) = (0 : QubitBasis m) := rfl
    simp [h0]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ q : Fin (n * m), x q ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨q, hq⟩ := hex
    let p := finProdFinEquiv.symm q
    refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
    have hne : (fun j : Fin m => x (finProdFinEquiv (p.1, j))) ≠ 0 := by
      intro hzero
      have hval := congrFun hzero p.2
      have hp : finProdFinEquiv (p.1, p.2) = q := finProdFinEquiv.apply_symm_apply q
      rw [hp] at hval
      exact hq hval
    simp [hne]

/-- Pure-state trace distance is nonnegative. -/
@[category API, AMS 15 81]
theorem pureStateTraceDist_nonneg {m : ℕ} (ψ φ : StateVec m) :
    0 ≤ pureStateTraceDist ψ φ :=
  Real.sqrt_nonneg _

/-- The trace distance from a pure state to itself is zero. -/
@[category test, AMS 15 81]
theorem pureStateTraceDist_self {m : ℕ} {ψ : StateVec m} (hψ : IsPureState ψ) :
    pureStateTraceDist ψ ψ = 0 := by
  rw [pureStateTraceDist, pureStateFidelity, innerProd_self, hψ]
  simp

/-- Global phase changes do not affect pure-state trace distance. -/
@[category API, AMS 15 81]
theorem pureStateTraceDist_phase_left {m : ℕ} (θ : ℝ) (ψ φ : StateVec m) :
    pureStateTraceDist (Complex.exp (Complex.I * θ) • ψ) φ = pureStateTraceDist ψ φ := by
  have hinner : innerProd (Complex.exp (Complex.I * θ) • ψ) φ =
      star (Complex.exp (Complex.I * θ)) * innerProd ψ φ := by
    simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hnorm : ‖star (Complex.exp (Complex.I * θ))‖ = 1 := by
    rw [norm_star, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [pureStateTraceDist, pureStateFidelity, hinner, norm_mul, hnorm, one_mul]
  rfl

/-- Exact preparation implies $\varepsilon$-approximate preparation for every
$\varepsilon \ge 0$. -/
@[category API, AMS 68 81]
theorem Prepares.approxPrepares {m : ℕ} {c : PauliCircuit m} {ψ : StateVec m}
    (hψ : IsPureState ψ) (hc : Prepares c ψ) {ε : ℝ} (hε : 0 ≤ ε) :
    ApproxPrepares ε c ψ := by
  obtain ⟨θ, hθ⟩ := hc
  rw [ApproxPrepares, hθ, pureStateTraceDist_phase_left, pureStateTraceDist_self hψ]
  exact hε

/-- The empty circuit prepares $|0^m\rangle$. -/
@[category test, AMS 68 81]
theorem prepares_nil_zeroState (m : ℕ) : Prepares ([] : PauliCircuit m) (zeroState m) :=
  ⟨0, by simp [circuitOutput, circuitUnitary]⟩

/-- Exact preparation complexity is always nonnegative. -/
@[category API, AMS 68 81]
theorem exactPrepComplexity_nonneg {m : ℕ} (ψ : StateVec m) : 0 ≤ exactPrepComplexity ψ := by
  apply Real.sInf_nonneg
  rintro r ⟨c, -, rfl⟩
  exact circuitCost_nonneg c

/-- The exact preparation complexity of $|0^m\rangle$ is zero. -/
@[category test, AMS 68 81]
theorem exactPrepComplexity_zeroState (m : ℕ) : exactPrepComplexity (zeroState m) = 0 := by
  apply le_antisymm _ (exactPrepComplexity_nonneg _)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨c, -, rfl⟩
    exact circuitCost_nonneg c
  · exact ⟨[], prepares_nil_zeroState m, circuitCost_nil m⟩

/-- Approximate preparation complexity is always nonnegative. -/
@[category API, AMS 68 81]
theorem approxPrepComplexity_nonneg {m : ℕ} (ε : ℝ) (ψ : StateVec m) :
    0 ≤ approxPrepComplexity ε ψ := by
  apply Real.sInf_nonneg
  rintro r ⟨c, -, rfl⟩
  exact circuitCost_nonneg c

/-- The $\varepsilon$-approximate preparation complexity of $|0^m\rangle$ is zero for
$\varepsilon \ge 0$. -/
@[category test, AMS 68 81]
theorem approxPrepComplexity_zeroState (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    approxPrepComplexity ε (zeroState m) = 0 := by
  apply le_antisymm _ (approxPrepComplexity_nonneg _ _)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨c, -, rfl⟩
    exact circuitCost_nonneg c
  · exact ⟨[], (prepares_nil_zeroState m).approxPrepares (isPureState_zeroState m) hε,
      circuitCost_nil m⟩

/-- Approximate preparation complexity is antitone in the error tolerance $\varepsilon$. -/
@[category API, AMS 68 81]
theorem approxPrepComplexity_antitone {m : ℕ} {ψ : StateVec m} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (hprep : IsApproxPreparable ε₁ ψ) :
    approxPrepComplexity ε₂ ψ ≤ approxPrepComplexity ε₁ ψ := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro r ⟨c, -, rfl⟩
    exact circuitCost_nonneg c
  · obtain ⟨c, hc⟩ := hprep
    exact ⟨circuitCost c, c, hc, rfl⟩
  · rintro r ⟨c, hc, rfl⟩
    exact ⟨c, le_trans hc hε, rfl⟩

/-- For $\varepsilon \ge 0$, approximate preparation complexity does not exceed exact preparation
complexity. -/
@[category API, AMS 68 81]
theorem approxPrepComplexity_le_exactPrepComplexity {m : ℕ} {ψ : StateVec m} (hψ : IsPureState ψ)
    (hprep : IsPreparable ψ) {ε : ℝ} (hε : 0 ≤ ε) :
    approxPrepComplexity ε ψ ≤ exactPrepComplexity ψ := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro r ⟨c, -, rfl⟩
    exact circuitCost_nonneg c
  · obtain ⟨c, hc⟩ := hprep
    exact ⟨circuitCost c, c, hc, rfl⟩
  · rintro r ⟨c, hc, rfl⟩
    exact ⟨c, hc.approxPrepares hψ hε, rfl⟩

/-- A lifted Pauli string acts as $\sigma_u$ on register $r$ and as the identity on all other
registers. -/
@[category API, AMS 15 81]
theorem pauliStringMatrix_liftPauliString_mulVec {n m : ℕ} (r : Fin n) (u : PauliString m)
    (f : Fin n → StateVec m) :
    pauliStringMatrix (liftPauliString r u) *ᵥ
      (fun x : QubitBasis (n * m) => ∏ s : Fin n, f s (fun j => x (finProdFinEquiv (s, j)))) =
      fun x : QubitBasis (n * m) =>
        ∏ s : Fin n, (if s = r then pauliStringMatrix u *ᵥ f s else f s)
          (fun j => x (finProdFinEquiv (s, j))) := by
  ext x
  let e : QubitBasis (n * m) ≃ (Fin n → QubitBasis m) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans (Equiv.curry _ _ _)
  have he : ∀ (z : QubitBasis (n * m)) (s : Fin n) (j : Fin m),
      e z s j = z (finProdFinEquiv (s, j)) := fun z s j => by simp [e]
  have hmatrix : ∀ y : QubitBasis (n * m),
      pauliStringMatrix (liftPauliString r u) x y =
      ∏ s : Fin n,
        (if s = r then pauliStringMatrix u (e x s) (e y s)
         else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) (e y s)) := by
    intro y
    rw [pauliStringMatrix, ← Equiv.prod_comp finProdFinEquiv]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = r
    · subst hs
      simp only [↓reduceIte, pauliStringMatrix]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [liftPauliString, he]
    · simp only [hs, ↓reduceIte]
      have hId : (∏ j : Fin m, pauliMatrix (liftPauliString r u (finProdFinEquiv (s, j)))
          (x (finProdFinEquiv (s, j))) (y (finProdFinEquiv (s, j)))) =
          pauliStringMatrix (fun _ : Fin m => Pauli.I) (e x s) (e y s) := by
        simp only [pauliStringMatrix]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [liftPauliString, hs, he]
      rw [hId, pauliStringMatrix_allI]
  simp only [Matrix.mulVec, dotProduct]
  calc
    (∑ y : QubitBasis (n * m), pauliStringMatrix (liftPauliString r u) x y *
        ∏ s : Fin n, f s (fun j => y (finProdFinEquiv (s, j))))
      = ∑ y : QubitBasis (n * m), ∏ s : Fin n,
          (if s = r then pauliStringMatrix u (e x s) (e y s)
           else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) (e y s)) *
            f s (e y s) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hmatrix y, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hfun : (fun j => y (finProdFinEquiv (s, j))) = e y s := funext fun j => (he y s j).symm
        rw [hfun]
    _ = ∑ z : Fin n → QubitBasis m, ∏ s : Fin n,
          (if s = r then pauliStringMatrix u (e x s) (z s)
           else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) (z s)) *
            f s (z s) :=
        Equiv.sum_comp e fun z => ∏ s : Fin n,
          (if s = r then pauliStringMatrix u (e x s) (z s)
           else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) (z s)) *
            f s (z s)
    _ = ∏ s : Fin n, ∑ b : QubitBasis m,
          (if s = r then pauliStringMatrix u (e x s) b
           else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) b) * f s b :=
        (Fintype.prod_sum fun s b =>
          (if s = r then pauliStringMatrix u (e x s) b
           else (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) (e x s) b) * f s b).symm
    _ = ∏ s : Fin n, (if s = r then pauliStringMatrix u *ᵥ f s else f s)
          (fun j => x (finProdFinEquiv (s, j))) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        have hfun : (fun j => x (finProdFinEquiv (s, j))) = e x s := funext fun j => (he x s j).symm
        rw [hfun]
        by_cases hs : s = r
        · simp [hs, Matrix.mulVec, dotProduct]
        · simp [hs, Matrix.one_apply]

/-- A lifted Pauli rotation acts as `pauliRotation u φ` on register $r$ and as the identity on all
other registers. -/
@[category API, AMS 15 81]
theorem pauliRotation_liftPauliString_mulVec {n m : ℕ} (r : Fin n) (u : PauliString m) (φ : ℝ)
    (f : Fin n → StateVec m) :
    pauliRotation (liftPauliString r u) φ *ᵥ
      (fun x : QubitBasis (n * m) => ∏ s : Fin n, f s (fun j => x (finProdFinEquiv (s, j)))) =
      fun x : QubitBasis (n * m) =>
        ∏ s : Fin n, (if s = r then pauliRotation u φ *ᵥ f s else f s)
          (fun j => x (finProdFinEquiv (s, j))) := by
  ext x
  simp only [pauliRotation, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, pauliStringMatrix_liftPauliString_mulVec]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have herase₁ :
      (∏ s ∈ Finset.univ.erase r,
        (if s = r then pauliStringMatrix u *ᵥ f s else f s)
          (fun j => x (finProdFinEquiv (s, j)))) =
      ∏ s ∈ Finset.univ.erase r, f s (fun j => x (finProdFinEquiv (s, j))) :=
    Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
  have herase₂ :
      (∏ s ∈ Finset.univ.erase r,
        (if s = r then
          (Complex.cos φ • f s + (Complex.I * Complex.sin φ) • (pauliStringMatrix u *ᵥ f s))
         else f s) (fun j => x (finProdFinEquiv (s, j)))) =
      ∏ s ∈ Finset.univ.erase r, f s (fun j => x (finProdFinEquiv (s, j))) :=
    Finset.prod_congr rfl fun s hs => by simp [(Finset.mem_erase.mp hs).1]
  rw [herase₁, herase₂]
  simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A lifted circuit acts on register $r$ by `circuitUnitary c` and leaves all other registers
unchanged. -/
@[category API, AMS 15 81]
theorem circuitUnitary_liftCircuit_mulVec {n m : ℕ} (r : Fin n) (c : PauliCircuit m)
    (f : Fin n → StateVec m) :
    circuitUnitary (liftCircuit r c) *ᵥ
      (fun x : QubitBasis (n * m) => ∏ s : Fin n, f s (fun j => x (finProdFinEquiv (s, j)))) =
      fun x : QubitBasis (n * m) =>
        ∏ s : Fin n, (if s = r then circuitUnitary c *ᵥ f s else f s)
          (fun j => x (finProdFinEquiv (s, j))) := by
  induction c with
  | nil =>
    ext x
    simp [liftCircuit, circuitUnitary]
  | cons g gs ih =>
    simp only [liftCircuit, List.map_cons, circuitUnitary, List.prod_cons, ← Matrix.mulVec_mulVec]
    change pauliRotation (liftPauliString r g.1) g.2 *ᵥ
      (circuitUnitary (liftCircuit r gs) *ᵥ _) = _
    rw [ih, pauliRotation_liftPauliString_mulVec]
    ext x
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = r
    · subst hs
      simp [Matrix.mulVec_mulVec, circuitUnitary]
    · simp [hs]

/-- The cost of lifting a circuit to register $r$ equals the cost of the original circuit. -/
@[category API, AMS 68 81]
theorem circuitCost_liftCircuit {n m : ℕ} (r : Fin n) (c : PauliCircuit m) :
    circuitCost (liftCircuit r c) = circuitCost c := by
  simp [circuitCost, liftCircuit, Function.comp_def]

/-- The cost of repeating a circuit across $n$ registers is $n$ times the single-copy cost. -/
@[category API, AMS 68 81]
theorem circuitCost_repeatCircuit (n : ℕ) {m : ℕ} (c : PauliCircuit m) :
    circuitCost (repeatCircuit n c) = (n : ℝ) * circuitCost c := by
  have h : ∀ l : List (Fin n),
      circuitCost (l.flatMap fun r => liftCircuit r c) = (l.length : ℝ) * circuitCost c := by
    intro l
    induction l with
    | nil => simp [circuitCost]
    | cons r rs ih =>
      simp only [List.flatMap_cons, circuitCost_append, circuitCost_liftCircuit, ih,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  simpa [repeatCircuit] using h (List.finRange n)

/-- Repeating a circuit preparing $|\psi\rangle$ across $n$ registers prepares
$|\psi\rangle^{\otimes n}$. -/
@[category API, AMS 68 81]
theorem prepares_repeatCircuit (n : ℕ) {m : ℕ} {c : PauliCircuit m} {ψ : StateVec m}
    (hc : Prepares c ψ) : Prepares (repeatCircuit n c) (tensorPower n ψ) := by
  obtain ⟨θ, hθ⟩ := hc
  have hlist : ∀ (l : List (Fin n)), l.Nodup →
      circuitUnitary (l.flatMap fun r => liftCircuit r c) *ᵥ
        (fun x : QubitBasis (n * m) =>
          ∏ s : Fin n, zeroState m (fun j => x (finProdFinEquiv (s, j)))) =
        fun x : QubitBasis (n * m) =>
          ∏ s : Fin n, (if s ∈ l then circuitOutput c else zeroState m)
            (fun j => x (finProdFinEquiv (s, j))) := by
    intro l hl
    induction l with
    | nil =>
      ext x
      simp [circuitUnitary]
    | cons r rs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, circuitUnitary_append, ← Matrix.mulVec_mulVec]
      rw [ih hl.2, circuitUnitary_liftCircuit_mulVec]
      ext x
      refine Finset.prod_congr rfl fun s _ => ?_
      by_cases hs : s = r
      · subst hs
        simp [hl.1, circuitOutput]
      · simp [hs]
  refine ⟨(n : ℝ) * θ, ?_⟩
  have hout : circuitOutput (repeatCircuit n c) = tensorPower n (circuitOutput c) := by
    have h0 : zeroState (n * m) =
        fun x => ∏ s : Fin n, zeroState m (fun j => x (finProdFinEquiv (s, j))) :=
      (tensorPower_zeroState n m).symm
    rw [circuitOutput, h0, repeatCircuit]
    rw [hlist (List.finRange n) (List.nodup_finRange n)]
    ext x
    simp [tensorPower]
  rw [hout, hθ]
  ext x
  simp only [tensorPower, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **Baseline subadditivity bound**: preparing $n$ copies of $|\psi\rangle$ costs at most $n$ times
the single-copy preparation complexity, $C(|\psi\rangle^{\otimes n}) \le n\, C(|\psi\rangle)$. -/
@[category API, AMS 68 81 94]
theorem exactPrepComplexity_tensorPower_le (n : ℕ) {m : ℕ} {ψ : StateVec m}
    (hprep : IsPreparable ψ) :
    exactPrepComplexity (tensorPower n ψ) ≤ (n : ℝ) * exactPrepComplexity ψ := by
  by_cases hn : n = 0
  · subst hn
    have h0 : tensorPower 0 ψ = zeroState (0 * m) := by
      ext x
      have hx : x = 0 := funext fun i => (Nat.not_lt_zero i.1 (by simpa using i.2)).elim
      simp [tensorPower, zeroState, hx]
    rw [h0, exactPrepComplexity_zeroState]
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← div_le_iff₀' hn_pos]
    apply le_csInf
    · obtain ⟨c, hc⟩ := hprep
      exact ⟨circuitCost c, c, hc, rfl⟩
    · rintro r ⟨c, hc, rfl⟩
      rw [div_le_iff₀' hn_pos]
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro s ⟨c', -, rfl⟩
        exact circuitCost_nonneg c'
      · exact ⟨repeatCircuit n c, prepares_repeatCircuit n hc, circuitCost_repeatCircuit n c⟩

/-- The worst-case $n$-copy complexity is bounded above by $n k$. -/
@[category API, AMS 68 81 94]
theorem extremalProductComplexity_le (n m : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    extremalProductComplexity n m k ≤ (n : ℝ) * k := by
  apply csSup_le
  · refine ⟨0, zeroState m, isPureState_zeroState m, ⟨[], prepares_nil_zeroState m⟩, ?_, ?_⟩
    · simpa [exactPrepComplexity_zeroState] using hk
    · rw [tensorPower_zeroState, exactPrepComplexity_zeroState]
  · rintro r ⟨ψ, -, hprep, hle, rfl⟩
    exact (exactPrepComplexity_tensorPower_le n hprep).trans
      (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))

/-- Concrete single-qubit test: the rotation $e^{-i (\pi/2) Y}$ prepares $|1\rangle$ from
$|0\rangle$ with cost $\pi/2$, so $C(|1\rangle) \le \pi/2$. -/
@[category test, AMS 15 68 81]
theorem exactPrepComplexity_oneState_le :
    exactPrepComplexity (fun x : QubitBasis 1 => if x 0 = 1 then (1 : ℂ) else 0) ≤ Real.pi / 2 := by
  let oneVec : StateVec 1 := fun x => if x 0 = 1 then 1 else 0
  let c : PauliCircuit 1 := [(fun _ => Pauli.Y, -(Real.pi / 2))]
  have hprep : Prepares c oneVec := by
    refine ⟨0, ?_⟩
    ext x
    simp only [circuitOutput, circuitUnitary, c, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pauliRotation, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroState, oneVec]
    have hcos : Complex.cos ((-(Real.pi / 2) : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin : Complex.sin ((-(Real.pi / 2) : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg,
        Complex.ofReal_one]
    rw [hcos, hsin]
    simp only [zero_mul, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Matrix.mulVec, dotProduct, pauliStringMatrix, Fin.prod_univ_one, zeroState]
    have hsum : (∑ y : QubitBasis 1,
        pauliMatrix Pauli.Y (x 0) (y 0) * (if y = 0 then (1 : ℂ) else 0)) =
        pauliMatrix Pauli.Y (x 0) 0 := by
      rw [Finset.sum_eq_single (0 : QubitBasis 1)]
      · simp
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    rw [hsum]
    generalize x 0 = a
    fin_cases a <;> simp [pauliMatrix]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨c', -, rfl⟩
    exact circuitCost_nonneg c'
  · refine ⟨c, hprep, ?_⟩
    simp [c, circuitCost, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]

/-! ### Open Quantum Problem 16 statements -/

/-- The unknown asymptotic growth function for the worst-case exact $n$-copy preparation complexity
$F(n, m, k)$ as a function of $n$, $m$, and $k$. -/
def complexity_of_product_preparations.answer : ℕ → ℕ → ℝ → ℝ := sorry

/--
**Open Quantum Problem 16 (Complexity of product preparations).**
What is the asymptotic growth, as $n \to \infty$, of the worst-case algorithmic complexity
$F(n, m, k) = \sup \{ C(|\psi\rangle^{\otimes n}) : |\psi\rangle \in (\mathbb{C}^2)^{\otimes m},
\; C(|\psi\rangle) \le k \}$ of preparing $n$ copies of an $m$-qubit pure state $|\psi\rangle$ in
the Pauli-rotation gate model, as a function of $n$, $m$, and $k$?

See [KW05, Problem 16] and <https://oqp.iqoqi.oeaw.ac.at/complexity-of-product-preparations>.
-/
@[category research open, question value, AMS 68 81 94]
theorem complexity_of_product_preparations (m : ℕ) (k : ℝ) (hm : 0 < m) (hk : 0 < k) :
    (fun n : ℕ => extremalProductComplexity n m k) =Θ[Filter.atTop]
      (fun n : ℕ => complexity_of_product_preparations.answer n m k) := by
  sorry

/-- The unknown asymptotic growth function for the worst-case $\varepsilon$-approximate $n$-copy
preparation complexity $F_\varepsilon(n, m, k)$ as a function of $\varepsilon$, $n$, $m$, $k$. -/
def complexity_of_product_preparations.variants.approximate.answer : ℝ → ℕ → ℕ → ℝ → ℝ := sorry

/--
**Open Quantum Problem 16 (approximate version).**
What is the asymptotic growth, as $n \to \infty$, of the worst-case $\varepsilon$-approximate
preparation complexity $F_\varepsilon(n, m, k)$ of $|\psi\rangle^{\otimes n}$ in the
Pauli-rotation gate model?
-/
@[category research open, question value, AMS 68 81 94]
theorem complexity_of_product_preparations.variants.approximate
    (ε : ℝ) (m : ℕ) (k : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m) (hk : 0 < k) :
    (fun n : ℕ => extremalApproxProductComplexity ε n m k) =Θ[Filter.atTop]
      (fun n : ℕ => complexity_of_product_preparations.variants.approximate.answer ε n m k) := by
  sorry

/--
**Open Quantum Problem 16 (state-dependent cloning / amortized speedup).**
Does there exist an $m$-qubit pure state $|\psi\rangle$ whose asymptotic amortized per-copy
preparation complexity is strictly smaller than its single-copy preparation complexity
$C(|\psi\rangle)$?

This formalizes the guiding remark in [KW05, Problem 16]: because $|\psi\rangle$ is known, it may
be possible to clone $|\psi\rangle$ more efficiently than to prepare each copy from scratch.
-/
@[category research open, question, AMS 68 81 94]
theorem complexity_of_product_preparations.variants.amortized_speedup :
    ∃ (m : ℕ) (ψ : StateVec m), 0 < m ∧ IsPureState ψ ∧ IsPreparable ψ ∧
      ∃ c : ℝ, c < exactPrepComplexity ψ ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ exactPrepComplexity (tensorPower n ψ) ≤ c * n := by
  sorry

/--
**Open Quantum Problem 16 (sublinear worst-case growth).**
Is the worst-case $n$-copy preparation complexity $F(n, m, k)$ asymptotically sublinear in $n$,
i.e., $F(n, m, k) = o(n)$ as $n \to \infty$, for every $m \ge 1$ and $k > 0$?
-/
@[category research open, question, AMS 68 81 94]
theorem complexity_of_product_preparations.variants.sublinear :
    ∀ (m : ℕ) (k : ℝ), 0 < m → 0 < k →
      (fun n : ℕ => extremalProductComplexity n m k) =o[Filter.atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry

end

end OpenQuantumProblem16
