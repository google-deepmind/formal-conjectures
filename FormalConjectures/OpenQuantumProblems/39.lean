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
# Open Quantum Problem 39: Steering bound for qubits and POVMs

## Mathematical problem

Alice and Bob share a bipartite state $\rho$ on $\mathbb{C}^d \otimes \mathbb{C}^d$. If Alice
performs a measurement $\{M_a\}_a$, Bob's (subnormalized) conditional state is
$\sigma_{a} = \operatorname{Tr}_A[(M_a \otimes I)\rho]$. The state is *unsteerable* (from Alice
to Bob) for a class $\mathcal{F}$ of measurements if it admits a *local hidden state (LHS)
model*: a probability space $(\Lambda, \mu)$, states $\tau_\lambda$ of Bob, and response
functions $p(a \mid x, \lambda) \ge 0$ with $\sum_a p(a \mid x, \lambda) = 1$, such that for every
measurement $x \in \mathcal{F}$ and outcome $a$,
$$\sigma_{a \mid x} = \int_\Lambda p(a \mid x, \lambda) \, \tau_\lambda \, d\mu(\lambda).$$

For the two-qubit Werner family
$$\rho_f = \frac{(2 - f) I + (2f - 1) \mathbb{F}}{6}, \qquad -1 \le f \le 1,$$
where $\mathbb{F}$ is the swap operator and $f = \operatorname{Tr}(\rho_f \mathbb{F})$, the problem
asks for the critical value $f_s$ such that $\rho_f$ admits an LHS model for $f > f_s$ and is
steerable for $f < f_s$, and whether this threshold for general POVMs differs from the threshold
for projective measurements (PVMs).

Equivalently $\rho_f = r \, |\Psi^-\rangle\langle\Psi^-| + (1 - r) I/4$ with $r = (1 - 2f)/3$,
where $|\Psi^-\rangle = (|01\rangle - |10\rangle)/\sqrt{2}$.

## Status

- For PVMs, Werner's 1989 hidden-variable model and Wiseman–Jones–Doherty (2007) show that the
  two-qubit Werner state is unsteerable if and only if $r \le 1/2$, i.e. $f \ge -1/4$.
- For general POVMs, Zhang–Chitambar (2024) and, independently, Renner (2024) constructed LHS
  models for all $r \le 1/2$; since PVMs are POVMs, the POVM threshold equals the PVM threshold.
  The OQP page lists the qubit problem as solved.
- The analogous question for Werner states in dimension $d \ge 3$ remains open.

*Note.* The OQP page writes the threshold as $f = -1/3$ in its parametrization; with
$f = \operatorname{Tr}(\rho_f \mathbb{F})$ as above, the Bloch radius $r = 1/2$ of
Zhang–Chitambar and Wiseman–Jones–Doherty corresponds to $f = -1/4$. This file states the
thresholds in terms of the visibility $r$, where the literature is unambiguous.

## Formalization notes

- A measurement with finitely many outcomes on $\mathbb{C}^d$ is an element of
  `Measurement d`, i.e. a number of outcomes `n` together with operators `Fin n → Matrix`.
- The hidden-variable space is an arbitrary measurable type `Λ : Type` with a probability
  measure; the LHS condition is imposed entrywise, with integrability required explicitly.
- The higher-dimensional Werner family uses Werner's original parametrization
  $W_f = ((d - f) I + (d f - 1) \mathbb{F})/(d^3 - d)$, which reduces to $\rho_f$ for $d = 2$.

*References:*
- Open Quantum Problems, Problem 39:
  <https://oqp.iqoqi.oeaw.ac.at/steering-bound-for-qubits-and-povms>
- Formal Conjectures issue #3456:
  <https://github.com/google-deepmind/formal-conjectures/issues/3456>
- R. F. Werner, *Quantum states with Einstein–Podolsky–Rosen correlations admitting a
  hidden-variable model*, Phys. Rev. A 40, 4277–4281 (1989).
- H. M. Wiseman, S. J. Jones and A. C. Doherty, *Steering, entanglement, nonlocality, and the
  Einstein–Podolsky–Rosen paradox*, Phys. Rev. Lett. 98, 140402 (2007),
  [arXiv:quant-ph/0612147](https://arxiv.org/abs/quant-ph/0612147).
- Y. Zhang and E. Chitambar, *Exact steering bound for two-qubit Werner states*,
  Phys. Rev. Lett. 132, 250201 (2024), [arXiv:2309.09960](https://arxiv.org/abs/2309.09960).
- M. J. Renner, *Compatibility of generalized noisy qubit measurements*,
  Phys. Rev. Lett. 132, 250202 (2024), [arXiv:2309.12290](https://arxiv.org/abs/2309.12290).
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix ComplexOrder Kronecker

namespace OpenQuantumProblem39

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A finite-outcome measurement on $\mathbb{C}^d$: a number of outcomes and an operator for
each outcome. -/
abbrev Measurement (d : ℕ) : Type := Σ n : ℕ, Fin n → Matrix (Fin d) (Fin d) ℂ

/-- A POVM: positive semidefinite effects summing to the identity. -/
def IsPOVM {d n : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

/-- A projective measurement (PVM): a POVM whose effects are idempotent. -/
def IsProjective {d n : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPOVM M ∧ ∀ a, M a * M a = M a

/-- The class of all POVMs on $\mathbb{C}^d$. -/
def povms (d : ℕ) : Set (Measurement d) := {x | IsPOVM x.2}

/-- The class of all projective measurements on $\mathbb{C}^d$. -/
def pvms (d : ℕ) : Set (Measurement d) := {x | IsProjective x.2}

/-- Partial trace over Alice's (first) tensor factor. -/
def partialTraceA {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun j k => ∑ i, X (i, j) (i, k)

/-- Bob's subnormalized conditional state $\operatorname{Tr}_A[(E \otimes I) \rho]$. -/
def conditionalState {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  partialTraceA ((E ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * ρ)

/-- `ρ` is *unsteerable* from Alice to Bob for the measurement class `𝓕` if it admits a local
hidden state model. -/
def IsUnsteerable {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (𝓕 : Set (Measurement d)) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (μ : Measure Λ) (τ : Λ → Matrix (Fin d) (Fin d) ℂ)
    (p : (x : Measurement d) → Fin x.1 → Λ → ℝ),
    IsProbabilityMeasure μ ∧ (∀ l, IsDensityMatrix (τ l)) ∧
    (∀ x ∈ 𝓕, ∀ l, (∀ a, 0 ≤ p x a l) ∧ ∑ a, p x a l = 1) ∧
    ∀ x ∈ 𝓕, ∀ a j k, Integrable (fun l => (p x a l : ℂ) * τ l j k) μ ∧
      conditionalState ρ (x.2 a) j k = ∫ l, (p x a l : ℂ) * τ l j k ∂μ

/-- The swap operator $\mathbb{F} |i j\rangle = |j i\rangle$ on
$\mathbb{C}^d \otimes \mathbb{C}^d$. -/
def swap (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- Werner's family $W_f = ((d - f) I + (d f - 1) \mathbb{F})/(d^3 - d)$, with
$f = \operatorname{Tr}(W_f \mathbb{F})$. For `d = 2` this is
$((2 - f) I + (2 f - 1) \mathbb{F})/6$. -/
noncomputable def wernerState (d : ℕ) (f : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℂ) ^ 3 - d)⁻¹ * ((d : ℂ) - f)) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    (((d : ℂ) ^ 3 - d)⁻¹ * ((d : ℂ) * f - 1)) • swap d

/-- The unnormalized singlet vector $|01\rangle - |10\rangle$. -/
def singletVec : Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

/-- The singlet projector $|\Psi^-\rangle\langle\Psi^-|$. -/
noncomputable def singletProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • vecMulVec singletVec (star singletVec)

/-- The two-qubit Werner state with visibility `r`:
$r \, |\Psi^-\rangle\langle\Psi^-| + (1 - r) I / 4$. -/
noncomputable def qubitWerner (r : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (r : ℂ) • singletProj + ((1 - r) / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-! ### Basic API -/

/-- Every projective measurement is a POVM. -/
@[category API, AMS 81]
theorem pvms_subset_povms (d : ℕ) : pvms d ⊆ povms d :=
  fun _ hx => hx.1

/-- An LHS model for a larger class of measurements is an LHS model for a smaller class. -/
@[category API, AMS 81]
theorem IsUnsteerable.mono {d : ℕ} {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {𝓕 𝓖 : Set (Measurement d)} (h𝓕𝓖 : 𝓕 ⊆ 𝓖) (h : IsUnsteerable ρ 𝓖) :
    IsUnsteerable ρ 𝓕 := by
  obtain ⟨Λ, mΛ, μ, τ, p, hμ, hτ, hp, hmodel⟩ := h
  exact ⟨Λ, mΛ, μ, τ, p, hμ, hτ, fun x hx => hp x (h𝓕𝓖 hx),
    fun x hx => hmodel x (h𝓕𝓖 hx)⟩

/-- POVM-unsteerability implies PVM-unsteerability. -/
@[category API, AMS 81]
theorem IsUnsteerable.pvms_of_povms {d : ℕ} {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : IsUnsteerable ρ (povms d)) : IsUnsteerable ρ (pvms d) :=
  h.mono (pvms_subset_povms d)

/-- Unsteerability with respect to the empty class of measurements is trivial. -/
@[category test, AMS 81]
theorem isUnsteerable_empty {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : IsUnsteerable ρ ∅ := by
  let e : Fin d := ⟨0, hd⟩
  refine ⟨Unit, ⊤, Measure.dirac (), fun _ => diagonal (Pi.single e 1), fun _ _ _ => 0,
    inferInstance, fun _ => ⟨?_, ?_⟩, fun x hx => hx.elim,
    fun x hx => hx.elim⟩
  · exact PosSemidef.diagonal (Pi.single_nonneg.mpr zero_le_one)
  · rw [trace_diagonal, Finset.sum_pi_single' e (1 : ℂ) Finset.univ,
      if_pos (Finset.mem_univ e)]

/-- The two parametrizations of the two-qubit Werner family agree:
$\rho_f = \rho_W(r)$ with $r = (1 - 2 f)/3$. -/
@[category test, AMS 81]
theorem wernerState_two_eq_qubitWerner (f : ℝ) :
    wernerState 2 f = qubitWerner ((1 - 2 * f) / 3) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp (config := { decide := true }) only [wernerState, qubitWerner, singletProj, singletVec,
      swap, Matrix.add_apply, Matrix.smul_apply, one_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, ↓reduceIte, star_one, star_neg, star_zero, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
      Nat.cast_ofNat] <;>
    ring

/-- The parameter changes $r = (1 - 2f)/3$ and $f = (1 - 3r)/2$ are mutually inverse; in
particular the PVM threshold $r = 1/2$ corresponds to $f = -1/4$. -/
@[category test, AMS 81]
theorem threshold_conversion : (1 - 2 * (-1 / 4 : ℝ)) / 3 = 1 / 2 ∧
    ∀ r : ℝ, (1 - 2 * ((1 - 3 * r) / 2)) / 3 = r := by
  refine ⟨by norm_num1, fun r => by ring⟩

/-! ### Main statements -/

/-- **Steering bound for projective measurements** (Werner 1989; Wiseman–Jones–Doherty 2007).
For $-1/3 \le r \le 1$, the two-qubit Werner state is PVM-unsteerable if and only if
$r \le 1/2$. -/
@[category research solved, AMS 81]
theorem qubitWerner_isUnsteerable_pvms_iff (r : ℝ) (hr₀ : -1 / 3 ≤ r) (hr₁ : r ≤ 1) :
    IsUnsteerable (qubitWerner r) (pvms 2) ↔ r ≤ 1 / 2 := by
  sorry

/-- **Steering bound for POVMs** (Zhang–Chitambar 2024; Renner 2024).
For $-1/3 \le r \le 1$, the two-qubit Werner state is POVM-unsteerable if and only if
$r \le 1/2$. -/
@[category research solved, AMS 81]
theorem qubitWerner_isUnsteerable_povms_iff (r : ℝ) (hr₀ : -1 / 3 ≤ r) (hr₁ : r ≤ 1) :
    IsUnsteerable (qubitWerner r) (povms 2) ↔ r ≤ 1 / 2 := by
  sorry

/-- **Open Quantum Problem 39 (qubits).** Do general POVMs give the same steering threshold as
projective measurements for the two-qubit Werner family $\rho_f$? Answered affirmatively by
Zhang–Chitambar (2024) and Renner (2024). -/
@[category research solved, question, AMS 81]
theorem oqp39 (f : ℝ) (hf₀ : -1 ≤ f) (hf₁ : f ≤ 1) :
    IsUnsteerable (wernerState 2 f) (povms 2) ↔ IsUnsteerable (wernerState 2 f) (pvms 2) := by
  sorry

/-- **Open Quantum Problem 39, higher-dimensional extension.** For every $d \ge 3$, do general
POVMs give the same steering threshold as projective measurements for the $d$-dimensional
Werner family $W_f$? -/
@[category research open, question, AMS 81]
theorem oqp39_higher_dim (d : ℕ) (hd : 3 ≤ d) (f : ℝ) (hf₀ : -1 ≤ f) (hf₁ : f ≤ 1) :
    IsUnsteerable (wernerState d f) (povms d) ↔ IsUnsteerable (wernerState d f) (pvms d) := by
  sorry

end OpenQuantumProblem39
