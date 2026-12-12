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
# Low-Noise Additivity and Hashing-Bound Tightness for the Qubit Depolarizing Channel

The single-qubit depolarizing channel with noise parameter $p \in (0, 1)$ is the completely
positive trace-preserving map
$$\mathcal{D}_p(\rho) = (1 - p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z),$$
where $X, Y, Z$ are the Pauli matrices. By the Lloyd–Shor–Devetak coding theorem, its quantum
capacity equals the regularized coherent information
$$Q(\mathcal{D}_p) = \lim_{n \to \infty} \frac{1}{n} Q^{(1)}(\mathcal{D}_p^{\otimes n})
  = \sup_{n \ge 1} \frac{1}{n} Q^{(1)}(\mathcal{D}_p^{\otimes n}),$$
where $Q^{(1)}(\mathcal{N}) = \sup_{\rho} I_c(\rho, \mathcal{N})$ is the single-shot coherent
information maximized over density matrices $\rho$, and
$I_c(\rho, \mathcal{N}) = S(\mathcal{N}(\rho)) - S(\mathcal{N}^c(\rho))$ is the difference of
von Neumann entropies (in bits) of the channel output and a complementary channel output.

Evaluating $I_c(\pi_1, \mathcal{D}_p)$ at the maximally mixed qubit state
$\pi_1 = \frac{1}{2} I_2$ yields the single-letter hashing rate
$$Q^{(1)}_{\mathrm{hash}}(p) = 1 - H_2(p) - p \log_2 3,$$
where $H_2(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$ is the binary entropy in bits.

In the high-noise regime, DiVincenzo, Shor, and Smolin showed that coherent information of
$\mathcal{D}_p$ is strictly superadditive ($Q(\mathcal{D}_p) > Q^{(1)}(\mathcal{D}_p)$ near
$p \approx 0.19$), and Smith and Smolin constructed degenerate codes pushing superadditivity
further. In the low-noise regime ($p \to 0^+$), approximate degradability (Sutter, Scholz,
Winter, and Renner) and low-noise perturbation bounds (Leditzky, Leung, and Smith) establish
upper bounds on $Q(\mathcal{D}_p)$ approaching $Q^{(1)}_{\mathrm{hash}}(p)$ as $p \to 0^+$,
leaving open whether exact additivity $Q(\mathcal{D}_p) = Q^{(1)}(\mathcal{D}_p)$ and exact
hashing-bound tightness $Q(\mathcal{D}_p) = 1 - H_2(p) - p \log_2 3$ hold on a non-degenerate
low-noise interval $p \in (0, p_0]$.

*References:*
- [DSS98] D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, *Quantum-channel capacity of very noisy
  channels*, [Phys. Rev. A 57 (1998), 830–839](https://doi.org/10.1103/PhysRevA.57.830).
- [SS07] G. Smith and J. A. Smolin, *Degenerate quantum codes for Pauli channels*,
  [Phys. Rev. Lett. 98 (2007), 030501](https://doi.org/10.1103/PhysRevLett.98.030501).
- [SSWR17] D. Sutter, V. B. Scholz, A. Winter, and R. Renner, *Approximate degradable quantum
  channels*, [IEEE Trans. Inform. Theory 63 (2017), no. 12, 7832–7844](https://doi.org/10.1109/TIT.2017.2754268),
  [arXiv:1412.0980](https://arxiv.org/abs/1412.0980).
- [LLS18] F. Leditzky, D. Leung, and G. Smith, *Quantum and private capacities of low-noise
  channels*, [Phys. Rev. Lett. 120 (2018), 160503](https://doi.org/10.1103/PhysRevLett.120.160503),
  [arXiv:1705.04335](https://arxiv.org/abs/1705.04335).
- [Llo97] S. Lloyd, *Capacity of the noisy quantum channel*,
  [Phys. Rev. A 55 (1997), 1613–1622](https://doi.org/10.1103/PhysRevA.55.1613).
- [Sho02] P. W. Shor, *The quantum channel capacity and coherent information*, Lecture Notes,
  MSRI Workshop on Quantum Computation (2002).
- [Dev05] I. Devetak, *The private classical capacity and quantum capacity of a quantum channel*,
  [IEEE Trans. Inform. Theory 51 (2005), no. 1, 44–55](https://doi.org/10.1109/TIT.2004.839515).
-/

@[expose] public section

namespace DepolarizingChannelCapacity

open scoped BigOperators ComplexOrder

/-- A complex square matrix is a **density matrix** (quantum state) if it is positive semidefinite
and has trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The four single-qubit Pauli matrices $(I, X, Y, Z)$, indexed by `Fin 4`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The Pauli $X$ matrix. -/
abbrev pauliX : Matrix (Fin 2) (Fin 2) ℂ := pauli 1

/-- The Pauli $Y$ matrix. -/
abbrev pauliY : Matrix (Fin 2) (Fin 2) ℂ := pauli 2

/-- The Pauli $Z$ matrix. -/
abbrev pauliZ : Matrix (Fin 2) (Fin 2) ℂ := pauli 3

/-- The single-qubit depolarizing channel with noise parameter $p$:
$\mathcal{D}_p(\rho) = (1 - p)\rho + \frac{p}{3}(X\rho X + Y\rho Y + Z\rho Z)$. -/
noncomputable def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- Extract the $k$-th qubit basis bit of a computational-basis index $i \in \mathrm{Fin}(2^n)$. -/
def qubitBit {n : ℕ} (k : Fin n) (i : Fin (2 ^ n)) : Fin 2 :=
  ⟨(i.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by omega)⟩

/-- Extract the $k$-th base-$4$ Pauli digit of an $n$-qubit Pauli index $a \in \mathrm{Fin}(4^n)$. -/
def pauliDigit {n : ℕ} (k : Fin n) (a : Fin (4 ^ n)) : Fin 4 :=
  ⟨(a.val / 4 ^ k.val) % 4, Nat.mod_lt _ (by omega)⟩

/-- The $n$-qubit tensor-product Pauli operator $P_a = \bigotimes_{k=0}^{n-1} P_{a_k}$ on
$\mathbb{C}^{2^n}$. -/
def pauliTensor (n : ℕ) (a : Fin (4 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j => ∏ k : Fin n, pauli (pauliDigit k a) (qubitBit k i) (qubitBit k j)

/-- The single-qubit Pauli error probabilities $(1 - p, p/3, p/3, p/3)$ for $\mathcal{D}_p$. -/
noncomputable def pauliWeight (p : ℝ) : Fin 4 → ℝ
  | 0 => 1 - p
  | 1 => p / 3
  | 2 => p / 3
  | 3 => p / 3

/-- The $n$-qubit product Pauli error probability $q_p(a) = \prod_{k=0}^{n-1} w_p(a_k)$. -/
noncomputable def pauliWeightProd (p : ℝ) (n : ℕ) (a : Fin (4 ^ n)) : ℝ :=
  ∏ k : Fin n, pauliWeight p (pauliDigit k a)

/-- The $n$-fold tensor product $\mathcal{D}_p^{\otimes n}$ of the single-qubit depolarizing
channel, given in Kraus form by
$\mathcal{D}_p^{\otimes n}(\rho) = \sum_{a \in \{0,1,2,3\}^n} q_p(a)\, P_a \rho P_a$. -/
noncomputable def depolarizingChannelPow (p : ℝ) (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ a : Fin (4 ^ n), ((pauliWeightProd p n a : ℝ) : ℂ) • (pauliTensor n a * ρ * pauliTensor n a)

/-- The canonical complementary channel $\mathcal{D}_p^{c, \otimes n}$ into $M_{4^n}(\mathbb{C})$
associated with the Pauli Kraus operators $K_a = \sqrt{q_p(a)}\, P_a$:
$(\mathcal{D}_p^{c, \otimes n}(\rho))_{a,b} = \operatorname{Tr}(K_a \rho K_b^\dagger)
= \sqrt{q_p(a)}\sqrt{q_p(b)} \operatorname{Tr}(P_a \rho P_b)$. -/
noncomputable def complementaryDepolarizingPow (p : ℝ) (n : ℕ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ :=
  Matrix.of fun a b =>
    ((Real.sqrt (pauliWeightProd p n a) * Real.sqrt (pauliWeightProd p n b) : ℝ) : ℂ) *
      (pauliTensor n a * ρ * pauliTensor n b).trace

open scoped Classical in
/-- The von Neumann entropy in bits of a Hermitian matrix $\rho$,
$S(\rho) = -\sum_i \lambda_i \log_2 \lambda_i$ (with the convention $0 \log_2 0 = 0$), returning
`0` if $\rho$ is not Hermitian. -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  if h : ρ.IsHermitian then
    (∑ i : ι, Real.negMulLog (h.eigenvalues i)) / Real.log 2
  else
    0

/-- The coherent information of $\mathcal{D}_p^{\otimes n}$ at an $n$-qubit input state $\rho$:
$I_c(\rho, \mathcal{D}_p^{\otimes n}) = S(\mathcal{D}_p^{\otimes n}(\rho)) -
S(\mathcal{D}_p^{c, \otimes n}(\rho))$. -/
noncomputable def coherentInfo (p : ℝ) (n : ℕ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  vonNeumannEntropy (depolarizingChannelPow p n ρ) -
    vonNeumannEntropy (complementaryDepolarizingPow p n ρ)

/-- The $n$-letter maximized coherent information
$Q^{(1)}(\mathcal{D}_p^{\otimes n}) = \sup_{\rho} I_c(\rho, \mathcal{D}_p^{\otimes n})$,
where the supremum ranges over all $n$-qubit density matrices $\rho$. -/
noncomputable def maxCoherentInfo (p : ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    IsDensityMatrix ρ ∧ r = coherentInfo p n ρ }

/-- The single-shot (one-letter) coherent information capacity
$Q^{(1)}(\mathcal{D}_p) = \sup_{\rho} I_c(\rho, \mathcal{D}_p)$. -/
noncomputable def singleShotCapacity (p : ℝ) : ℝ :=
  maxCoherentInfo p 1

/-- The regularized quantum capacity of the qubit depolarizing channel $\mathcal{D}_p$:
$Q(\mathcal{D}_p) = \sup_{n \ge 1} \frac{1}{n} Q^{(1)}(\mathcal{D}_p^{\otimes n})$.
By superadditivity of $n \mapsto Q^{(1)}(\mathcal{D}_p^{\otimes n})$ and Fekete's lemma, this
equals $\lim_{n \to \infty} \frac{1}{n} Q^{(1)}(\mathcal{D}_p^{\otimes n})$ for all
$p \in (0, 1)$. -/
noncomputable def quantumCapacity (p : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = maxCoherentInfo p n / (n : ℝ) }

/-- Binary entropy in bits, $H_2(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- The single-letter hashing rate of the qubit depolarizing channel $\mathcal{D}_p$:
$Q^{(1)}_{\mathrm{hash}}(p) = 1 - H_2(p) - p \log_2 3$. -/
noncomputable def hashingRate (p : ℝ) : ℝ :=
  1 - binEntropyBits p - p * Real.logb 2 3

/-- **Low-noise hashing-bound tightness for the qubit depolarizing channel.**
There exists a noise threshold $p_0 \in (0, 1)$ such that for all $p \in (0, p_0]$, the
regularized quantum capacity of the qubit depolarizing channel $\mathcal{D}_p$ equals the
single-letter hashing rate $1 - H_2(p) - p \log_2 3$. -/
@[category research open, AMS 81 94]
theorem depolarizing_low_noise_hashing_tight :
    ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioc 0 p₀,
      quantumCapacity p = hashingRate p := by
  sorry

/-- **Low-noise additivity of the qubit depolarizing channel.**
There exists a noise threshold $p_0 \in (0, 1)$ such that for all $p \in (0, p_0]$, the quantum
capacity of the qubit depolarizing channel $\mathcal{D}_p$ is additive:
$Q(\mathcal{D}_p) = Q^{(1)}(\mathcal{D}_p)$. -/
@[category research open, AMS 81 94]
theorem depolarizing_low_noise_additive :
    ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioc 0 p₀,
      quantumCapacity p = singleShotCapacity p := by
  sorry

/-- **Multi-letter coherent-information optimality of the maximally mixed state at low noise.**
There exists $p_0 \in (0, 1)$ such that for every $p \in (0, p_0]$, every blocklength $n \ge 0$,
and every $n$-qubit density matrix $\rho$,
$I_c(\rho, \mathcal{D}_p^{\otimes n}) \le n(1 - H_2(p) - p \log_2 3)$. -/
@[category research open, AMS 81 94]
theorem depolarizing_low_noise_hashing_tight.variants.multi_letter :
    ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioc 0 p₀, ∀ (n : ℕ)
      (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), IsDensityMatrix ρ →
      coherentInfo p n ρ ≤ (n : ℝ) * hashingRate p := by
  sorry

end DepolarizingChannelCapacity
