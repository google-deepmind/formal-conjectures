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
# Instantaneous uniform mixing on cycles

A particle starts at vertex $0$ of a cycle $C_n$. Its amplitude at vertex $j$ at time $t$ is
the $(j,0)$ entry of $\exp(-itA/2)$, where $A$ is the adjacency matrix. The walk mixes
uniformly if all vertices have probability $1/n$ at the same positive time.
Ahmadi, Belk, Tamon and Wendler conjecture that only $C_3$ and $C_4$ do so.

*References:*
- A. Ahmadi, R. Belk, C. Tamon and C. Wendler, *Mixing in Continuous Quantum Walks on Graphs*,
  [arXiv:quant-ph/0209106](https://arxiv.org/abs/quant-ph/0209106), Definition 1 and
  Section 6.1, Conjecture 1.
- X. Cao and C. Zhu, *Uniform mixing and $\varepsilon$-uniform mixing on cycles*,
  [arXiv:2607.04207](https://arxiv.org/abs/2607.04207), Theorems 2.4 and 3.2 and Section 6.
-/

@[expose] public section

namespace Arxiv.«quant-ph.0209106»

open scoped Matrix

/-- The adjacency matrix divided by two, the degree of every vertex of a cycle for $n\ge 3$. -/
noncomputable def cycleHamiltonian (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ

/-- The transition matrix at real time $t$ for the continuous-time walk. -/
noncomputable def transition (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • cycleHamiltonian n)

/-- The squared modulus of each amplitude is exactly $1/n$ for $n>0$. -/
def IsUniform {n : ℕ} (ψ : Fin n → ℂ) : Prop :=
  ∀ j, (n : ℝ) * ‖ψ j‖ ^ 2 = 1

@[category test, AMS 5 81]
theorem cycleHamiltonian_diagonal (n : ℕ) (i : Fin n) : cycleHamiltonian n i i = 0 := by
  simp [cycleHamiltonian]

@[category test, AMS 5 81]
theorem cycleHamiltonian_wrap : cycleHamiltonian 5 0 4 = (2 : ℂ)⁻¹ := by
  have h : (SimpleGraph.cycleGraph 5).Adj 0 4 := by decide
  simp [cycleHamiltonian, h]

@[category test, AMS 5 81]
theorem cycleHamiltonian_nonedge : cycleHamiltonian 5 0 2 = 0 := by
  have h : ¬ (SimpleGraph.cycleGraph 5).Adj 0 2 := by decide
  simp [cycleHamiltonian, h]

@[category test, AMS 5 81]
theorem transition_zero (n : ℕ) : transition n 0 = 1 := by
  simp [transition]

@[category test, AMS 5 81]
theorem transition_transpose (n : ℕ) (t : ℝ) : (transition n t)ᵀ = transition n t := by
  unfold transition cycleHamiltonian
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    SimpleGraph.transpose_adjMatrix]

@[category test, AMS 5 81]
theorem transition_neg (n : ℕ) (t : ℝ) : transition n (-t) = (transition n t)⁻¹ := by
  unfold transition
  rw [Complex.ofReal_neg, mul_neg, neg_smul, Matrix.exp_neg]

/-- At time zero, any vertex distinct from the starting vertex has probability zero. -/
@[category test, AMS 5 81]
theorem not_uniform_at_zero {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ¬ IsUniform (fun u => transition n 0 u j) := by
  intro hu
  have hi := hu i
  simp [transition_zero, h] at hi

/-- The four-cycle sample amplitudes give four equal probabilities despite differing phases. -/
@[category test, AMS 5 81]
theorem uniform_four_amplitudes :
    IsUniform (![1 / 2, -Complex.I / 2, -1 / 2, -Complex.I / 2] : Fin 4 → ℂ) := by
  intro j
  fin_cases j <;> norm_num [norm_div]

/-- **Ahmadi–Belk–Tamon–Wendler, Conjecture 1.** No cycle $C_n$ with $n\ge 5$ admits
instantaneous uniform mixing under the continuous-time quantum walk starting at vertex $0$. -/
@[category research open, AMS 5 81]
theorem cycle_mixing (n : ℕ) (hn : 5 ≤ n) :
    ¬ ∃ t : ℝ, 0 < t ∧ IsUniform (fun j => transition n t j ⟨0, by omega⟩) := by
  sorry

end Arxiv.«quant-ph.0209106»
