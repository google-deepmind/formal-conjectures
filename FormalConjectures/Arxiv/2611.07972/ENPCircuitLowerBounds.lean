/-
Copyright 2027 The Formal Conjectures Authors.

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
public import FormalConjectures.Paper.HardnessVsRandomness

/-!
# Circuit Lower Bounds for $\mathsf{E}^{\mathsf{NP}}$

This file formalizes Open Problem 1 and its polynomial-margin variant from Chukhin, Gajulapalli,
Golovnev, and Mihajlin ([arXiv:2611.07972](https://arxiv.org/abs/2611.07972)).

Noting that subexponential 3SAT algorithms yield a language in
$\mathsf{E}^{\mathsf{NP}} = \mathrm{DTIME}(2^{O(n)})^{\mathsf{NP}}$ requiring Boolean circuits
of size $\Omega(n \sqrt{\log n})$ at infinitely many input lengths, the authors pose
**Open Problem 1**: whether there is a language in $\mathsf{E}^{\mathsf{NP}}$ requiring fan-in-2
Boolean circuits over the full binary basis $B_2$ of size $\Omega(n \log n)$ (infinitely often),
together with its polynomial-margin variant $n^{1+\delta}$.

*Reference:*
- Nikolai Chukhin, Karthik Gajulapalli, Alexander Golovnev, and Ivan Mihajlin,
  *A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree
  PIT*, Open Problem 1, [arXiv:2611.07972](https://arxiv.org/abs/2611.07972).
-/

@[expose] public section

namespace Arxiv.«2611.07972»

/--
Adaptive oracle transcript of length `k`: starting from `[]`, at step `i` the query generator `Q`
receives `(x, pad, prev)` and produces a query to oracle `O`, whose Boolean answer is appended to
the transcript.
-/
def oracleTranscript (O : ComplexityTheory.DecisionProblem)
    (Q : List Bool × List Bool × List Bool → List Bool)
    (x pad : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let prev := oracleTranscript O Q x pad k
    prev ++ [O (Q (x, pad, prev))]

/--
The complexity class $\mathsf{E}^{\mathsf{NP}} = \mathrm{DTIME}(2^{O(n)})^{\mathsf{NP}}$,
characterized via polynomial-time adaptive oracle computation over unary-padded inputs
`(x, 1^{2^{|x|}})` (parallel to `HardnessVsRandomness.InE`): `L` belongs to `InENP` if there exist
an oracle `O ∈ NP`, a polynomial query-count bound `p` evaluated at $2^{|x|}$ (yielding $2^{O(|x|)}$
adaptive queries), a polynomial-time query generator `Q`, and a polynomial-time finalizer `D` that
decides `L x` from `(x, 1^{2^{|x|}}, transcript)`.
-/
def InENP (L : ComplexityTheory.DecisionProblem) : Prop :=
  ∃ (O : ComplexityTheory.DecisionProblem) (p : Polynomial ℕ)
    (Q : List Bool × List Bool × List Bool → List Bool)
    (D : List Bool × List Bool × List Bool → Bool),
    O ∈ ComplexityTheory.NP ∧
    ComplexityTheory.IsPolyTime Q ∧
    ComplexityTheory.IsPolyTime D ∧
    ∀ x : List Bool,
      let pad := List.replicate (2 ^ x.length) true
      D (x, pad, oracleTranscript O Q x pad (p.eval (2 ^ x.length))) = L x

/--
**Open Problem 1** (Chukhin, Gajulapalli, Golovnev, and Mihajlin,
[arXiv:2611.07972](https://arxiv.org/abs/2611.07972)).

Is there a language in $\mathsf{E}^{\mathsf{NP}}$ that requires fan-in-2 Boolean circuits over
the full binary basis $B_2$ of size $\Omega(n \log n)$ at infinitely many input lengths?
-/
@[category research open, question, AMS 68]
theorem enp_circuit_lower_bound_n_log_n :
    ∃ L : ComplexityTheory.DecisionProblem,
      InENP L ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ᶠ n : ℕ in Filter.atTop,
          ∀ (k : ℕ) (C : HardnessVsRandomness.Circuit n k),
            (k : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) →
            ∃ x : Fin n → Bool, C.eval x ≠ L (List.ofFn x) := by
  sorry

/--
**Polynomial-margin superlinear circuit lower bound for $\mathsf{E}^{\mathsf{NP}}$** (stronger
variant of Open Problem 1 in [arXiv:2611.07972](https://arxiv.org/abs/2611.07972)).

Is there a language in $\mathsf{E}^{\mathsf{NP}}$ and a constant $\delta > 0$ such that the
language requires fan-in-2 $B_2$ Boolean circuits of size strictly greater than $n^{1+\delta}$ at
infinitely many input lengths?
-/
@[category research open, question, AMS 68]
theorem enp_circuit_lower_bound_poly_margin :
    ∃ L : ComplexityTheory.DecisionProblem,
      InENP L ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ n : ℕ in Filter.atTop,
          ∀ (k : ℕ) (C : HardnessVsRandomness.Circuit n k),
            (k : ℝ) ≤ (n : ℝ) ^ (1 + δ) →
            ∃ x : Fin n → Bool, C.eval x ≠ L (List.ofFn x) := by
  sorry

/-- The length of an adaptive oracle transcript after `k` steps is `k`. -/
@[category API, AMS 68]
theorem oracleTranscript_length (O : ComplexityTheory.DecisionProblem)
    (Q : List Bool × List Bool × List Bool → List Bool)
    (x pad : List Bool) (k : ℕ) :
    (oracleTranscript O Q x pad k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oracleTranscript, ih]

/-- Any infinitely-often $n^{1+\delta}$ circuit lower bound implies an infinitely-often
$\Omega(n \log n)$ circuit lower bound. -/
@[category API, AMS 68]
theorem circuit_lower_bound_n_log_n_of_poly_margin {L : ComplexityTheory.DecisionProblem}
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      ∀ (k : ℕ) (C : HardnessVsRandomness.Circuit n k),
        (k : ℝ) ≤ (n : ℝ) ^ (1 + δ) → ∃ x : Fin n → Bool, C.eval x ≠ L (List.ofFn x)) :
    ∃ c : ℝ, 0 < c ∧
      ∃ᶠ n : ℕ in Filter.atTop,
        ∀ (k : ℕ) (C : HardnessVsRandomness.Circuit n k),
          (k : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) →
          ∃ x : Fin n → Bool, C.eval x ≠ L (List.ofFn x) := by
  refine ⟨δ, hδ, ?_⟩
  rw [Filter.frequently_atTop] at h ⊢
  intro N
  obtain ⟨n, hn, hhard⟩ := h (max N 1)
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨n, hnN, fun k C hk => hhard k C ?_⟩
  have hlog : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hbound : δ * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
    calc δ * (n : ℝ) * Real.log (n : ℝ)
        = (n : ℝ) * (δ * Real.log (n : ℝ)) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ δ := by gcongr
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + δ) := (Real.rpow_add hn_pos 1 δ).symm
  exact hk.trans hbound

end Arxiv.«2611.07972»
