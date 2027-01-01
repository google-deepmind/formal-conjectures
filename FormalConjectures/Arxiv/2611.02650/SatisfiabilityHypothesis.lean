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
public import FormalConjectures.Paper.HardnessVsRandomness

/-!
# Satisfiability Hypothesis, Weak ETH, and Circuit Lower Bounds for $\mathsf{E}^{\mathsf{NP}}$

This file formalizes open fine-grained and circuit complexity problems from two related preprints:

1. **Satisfiability Hypothesis (SH) and Weak ETH**
   ([arXiv:2611.02650](https://arxiv.org/abs/2611.02650)):
   Following the refutation of Impagliazzo and Paturi's Exponential Time Hypothesis (ETH) via
   $2^{O(n \log\log n / \sqrt{\log n})}$-time algorithms for $k$-SAT, the MIT Hardness Group
   advocates returning to Stearns and Hunt's 1990 **Satisfiability Hypothesis (SH)**, which asserts
   that CNF satisfiability on formulas of length $L = n + m + \sum_{c} |c|$ cannot be decided in
   $O(2^{L^{1-\varepsilon}})$ time for any constant $\varepsilon > 0$. They prove SH is equivalent
   to **Weak ETH** (3SAT on $n$ variables cannot be decided in $O(2^{n^{1-\varepsilon}})$ time for
   any $\varepsilon > 0$) and to Weak $k$-ETH for every fixed $k \ge 3$, with analogous counting
   hypotheses **#SH** and **Weak #ETH**.

2. **Circuit lower bounds for $\mathsf{E}^{\mathsf{NP}}$**
   ([arXiv:2611.07972](https://arxiv.org/abs/2611.07972)):
   Chukhin, Gajulapalli, Golovnev, and Mihajlin note that the subexponential 3SAT algorithms yield
   a language in $\mathsf{E}^{\mathsf{NP}} = \mathrm{DTIME}(2^{O(n)})^{\mathsf{NP}}$ requiring
   Boolean circuits of size $\Omega(n \sqrt{\log n})$ at infinitely many input lengths, and pose
   **Open Problem 1**: whether there is a language in $\mathsf{E}^{\mathsf{NP}}$ requiring fan-in-2
   Boolean circuits over the full binary basis $B_2$ of size $\Omega(n \log n)$ (infinitely often),
   together with its polynomial-margin variant $n^{1+\delta}$.

*References:*
- MIT Hardness Group, Josh Brunner, Erik D. Demaine, Fabian Frei, Timothy Gomez, Markus Hecher,
  Jeffery Li, and Jayson Lynch, *ETH is Dead, Long Live SH*,
  [arXiv:2611.02650](https://arxiv.org/abs/2611.02650).
- Richard E. Stearns and Harry B. Hunt III, *Power indices and easier hard problems*,
  Mathematical Systems Theory 23(1):209--225, 1990.
- Nikolai Chukhin, Karthik Gajulapalli, Alexander Golovnev, and Ivan Mihajlin,
  *A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree
  PIT*, Open Problem 1, [arXiv:2611.07972](https://arxiv.org/abs/2611.07972).
-/

@[expose] public section

namespace Arxiv.«2611.02650»

/-! ## CNF formulas, SAT, and #SAT -/

/--
A propositional formula in conjunctive normal form (CNF) on `numVars` Boolean variables indexed
by `Fin numVars`. Each clause is a `Finset` of literals `(v, sign)` (with `sign = true` for $x_v$
and `sign = false` for $\neg x_v$), enforcing no repeated literals within a clause; `clauses` is a
`Finset` of clauses, enforcing no duplicate clauses. Unused variables are counted in `numVars`.
-/
structure CNF where
  /-- Number of variables $n$. -/
  numVars : ℕ
  /-- Finite set of clauses without duplicates or repeated literals within a clause. -/
  clauses : Finset (Finset (Fin numVars × Bool))

/-- Canonical bitstring encoding of `CNF` via `Σ n : ℕ, Finset (Finset (Fin n × Bool))`. -/
instance : BitstringEncoding CNF :=
  BitstringEncoding.ofLeftInverse
    (fun F => (⟨F.numVars, F.clauses⟩ : Σ n : ℕ, Finset (Finset (Fin n × Bool))))
    (fun p => some ⟨p.1, p.2⟩)
    (fun _ => rfl)

/--
The length $L$ of a CNF formula: the number of variables plus the number of clauses plus the
total number of literal occurrences.
-/
def CNF.length (F : CNF) : ℕ :=
  F.numVars + F.clauses.card + ∑ c ∈ F.clauses, c.card

/-- A CNF formula is a $k$-CNF formula if every clause has at most $k$ literals. -/
def CNF.IsKCNF (k : ℕ) (F : CNF) : Prop :=
  ∀ c ∈ F.clauses, c.card ≤ k

instance (k : ℕ) : DecidablePred (CNF.IsKCNF k) :=
  fun F => inferInstanceAs (Decidable (∀ c ∈ F.clauses, c.card ≤ k))

/-- The subtype of $k$-CNF formulas, inheriting the canonical bitstring encoding from `CNF`. -/
abbrev KCNF (k : ℕ) := { F : CNF // F.IsKCNF k }

instance (k : ℕ) : BitstringEncoding (KCNF k) :=
  BitstringEncoding.ofSubtype

/-- Evaluate a CNF formula `F` under truth assignment `α : Fin F.numVars → Bool`. -/
def CNF.eval (F : CNF) (α : Fin F.numVars → Bool) : Bool :=
  decide (∀ c ∈ F.clauses, ∃ l ∈ c, α l.1 = l.2)

/-- Whether a CNF formula `F` is satisfiable (the decision problem `SAT`). -/
def CNF.isSatisfiable (F : CNF) : Bool :=
  decide (∃ α : Fin F.numVars → Bool, F.eval α = true)

/-- The number of assignments in `{0, 1}^n` satisfying `F` (the counting problem `#SAT`). -/
def CNF.numSatAssignments (F : CNF) : ℕ :=
  (Finset.univ.filter fun α : Fin F.numVars → Bool => F.eval α = true).card

/-! ## Instance-dependent Turing machine time bounds -/

/--
A function `f : α → β` between types with canonical bitstring encodings is computable in time
bounded by `T : α → ℕ` if there is a deterministic `FinTM2` Turing machine (the machine model
underlying `ComplexityTheory.IsPolyTime`) that, on the bitstring encoding of any `a : α`, halts
with the bitstring encoding of `f a` in at most `T a` steps.
-/
def ComputableInTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (T : α → ℕ) : Prop :=
  ∃ M : Turing.TM2ComputableAux Bool Bool,
    ∀ a : α,
      Nonempty (Turing.TM2OutputsInTime M.tm
        (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode a))
        (Option.some (List.map M.outputAlphabet.invFun (BitstringEncoding.bitEncode (f a))))
        (T a))

/--
The assertion that a function `f : α → β` has no $O(2^{s(a)^{1-\varepsilon}})$-time algorithm
for any constant $\varepsilon > 0$, with respect to an instance size parameter `s : α → ℕ`.
-/
def NoSubexpPowerTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (s : α → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℕ,
    ¬ ComputableInTime f (fun a => C * 2 ^ ⌈(s a : ℝ) ^ (1 - ε)⌉₊)

/-! ## Satisfiability Hypothesis and Weak ETH -/

/--
**Satisfiability Hypothesis (SH)** (Stearns–Hunt 1990; MIT Hardness Group,
[arXiv:2611.02650](https://arxiv.org/abs/2611.02650)).

For every constant $\varepsilon > 0$, CNF satisfiability on formulas of length
$L = n + m + \sum_{c} |c|$ cannot be decided in $O(2^{L^{1-\varepsilon}})$ time
(equivalently, for every $p < 1$, not in $2^{O(L^p)}$ time).
-/
@[category research open, AMS 68]
theorem satisfiability_hypothesis :
    NoSubexpPowerTime CNF.isSatisfiable CNF.length := by
  sorry

/--
**Weak Exponential Time Hypothesis (Weak ETH)**
([arXiv:2611.02650](https://arxiv.org/abs/2611.02650)).

For every constant $\varepsilon > 0$, 3SAT on $n$-variable 3CNF formulas cannot be decided in
$O(2^{n^{1-\varepsilon}})$ time (equivalently, for every $p < 1$, not in $2^{O(n^p)}$ time).
-/
@[category research open, AMS 68]
theorem weak_eth :
    NoSubexpPowerTime (fun F : KCNF 3 => F.val.isSatisfiable) (fun F => F.val.numVars) := by
  sorry

/--
**Weak $k$-ETH** ([arXiv:2611.02650](https://arxiv.org/abs/2611.02650), Corollary 2.5).

For every fixed integer $k \ge 3$ and every constant $\varepsilon > 0$, $k$-SAT on $n$-variable
$k$-CNF formulas cannot be decided in $O(2^{n^{1-\varepsilon}})$ time.
-/
@[category research open, AMS 68]
theorem weak_k_eth (k : ℕ) (hk : 3 ≤ k) :
    NoSubexpPowerTime (fun F : KCNF k => F.val.isSatisfiable) (fun F => F.val.numVars) := by
  sorry

/--
**Counting Satisfiability Hypothesis (#SH)**
([arXiv:2611.02650](https://arxiv.org/abs/2611.02650), Section 2).

For every constant $\varepsilon > 0$, no deterministic algorithm counts the satisfying assignments
of a CNF formula of length $L$ in $O(2^{L^{1-\varepsilon}})$ time.
-/
@[category research open, AMS 68]
theorem counting_satisfiability_hypothesis :
    NoSubexpPowerTime CNF.numSatAssignments CNF.length := by
  sorry

/--
**Weak #ETH** ([arXiv:2611.02650](https://arxiv.org/abs/2611.02650), Section 2).

For every constant $\varepsilon > 0$, no deterministic algorithm counts the satisfying assignments
of an $n$-variable 3CNF formula in $O(2^{n^{1-\varepsilon}})$ time.
-/
@[category research open, AMS 68]
theorem weak_counting_eth :
    NoSubexpPowerTime (fun F : KCNF 3 => F.val.numSatAssignments) (fun F => F.val.numVars) := by
  sorry

/-! ## $\mathsf{E}^{\mathsf{NP}}$ and circuit lower bounds -/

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

/-! ## API lemmas and unit tests -/

/-- Monotonicity of `ComputableInTime` in the step bound. -/
@[category API, AMS 68]
theorem computableInTime_mono {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} {T₁ T₂ : α → ℕ} (hT : ∀ a, T₁ a ≤ T₂ a)
    (hf : ComputableInTime f T₁) : ComputableInTime f T₂ := by
  rcases hf with ⟨M, hM⟩
  refine ⟨M, fun a => ?_⟩
  rcases hM a with ⟨h⟩
  exact ⟨{ h with steps_le_m := h.steps_le_m.trans (hT a) }⟩

/-- Any polynomial-time function is `ComputableInTime` with a polynomial bound in its encoded
bitstring length. -/
@[category API, AMS 68]
theorem computableInTime_of_isPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : ComplexityTheory.IsPolyTime f) :
    ∃ p : Polynomial ℕ,
      ComputableInTime f (fun a => p.eval (BitstringEncoding.bitEncode a).length) := by
  rcases hf with ⟨M⟩
  exact ⟨M.time, M.toTM2ComputableAux, fun a => ⟨M.outputsFun a⟩⟩

/--
Placing a constant factor inside the exponent does not change `NoSubexpPowerTime`: ruling out
$O(2^{s(a)^{1-\varepsilon}})$ time for all $\varepsilon > 0$ is equivalent to ruling out
$2^{O(s(a)^p)}$ time for all $p < 1$ ([arXiv:2611.02650](https://arxiv.org/abs/2611.02650),
footnote 2).
-/
@[category API, AMS 68]
theorem noSubexpPowerTime_iff_exp_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (s : α → ℕ) :
    NoSubexpPowerTime f s ↔
      ∀ p : ℝ, p < 1 → ∀ C c : ℕ,
        ¬ ComputableInTime f (fun a => C * 2 ^ (c * ⌈(s a : ℝ) ^ p⌉₊)) := by
  constructor
  · intro h p hp C c hcomp
    by_cases hc : c = 0
    · subst hc
      apply h (1 / 2) (by norm_num) C
      refine computableInTime_mono (fun a => ?_) hcomp
      simp only [zero_mul, pow_zero, mul_one]
      exact Nat.le_mul_of_pos_right C (by positivity)
    · by_cases hp0 : p ≤ 0
      · apply h (1 / 2) (by norm_num) (C * 2 ^ c)
        refine computableInTime_mono (fun a => ?_) hcomp
        have hceil : ⌈(s a : ℝ) ^ p⌉₊ ≤ 1 := by
          rcases eq_or_ne (s a) 0 with h0 | hpos
          · rw [h0, Nat.cast_zero]
            rcases lt_or_eq_of_le hp0 with hlt | rfl
            · rw [Real.zero_rpow (ne_of_lt hlt)]; simp
            · simp
          · have h1 : (1 : ℝ) ≤ (s a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
            have hrpow : (s a : ℝ) ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 hp0
            exact Nat.ceil_le.mpr (by simpa using hrpow)
        calc C * 2 ^ (c * ⌈(s a : ℝ) ^ p⌉₊)
            ≤ C * 2 ^ (c * 1) := by gcongr
          _ = C * 2 ^ c := by rw [mul_one]
          _ ≤ (C * 2 ^ c) * 2 ^ ⌈(s a : ℝ) ^ (1 - (1 / 2 : ℝ))⌉₊ :=
              Nat.le_mul_of_pos_right _ (by positivity)
      · push Not at hp0
        set q : ℝ := (p + 1) / 2
        have hpq : p < q := by dsimp [q]; linarith
        have hq1 : q < 1 := by dsimp [q]; linarith
        have hε : 0 < 1 - q := by linarith
        have hqp : 0 < q - p := by linarith
        set N₀ : ℕ := ⌈((2 * c : ℝ) ^ (1 / (q - p)))⌉₊ + 1
        set C' : ℕ := C * 2 ^ (c * ⌈(N₀ : ℝ) ^ p⌉₊)
        apply h (1 - q) hε C'
        refine computableInTime_mono (fun a => ?_) hcomp
        have h1q : 1 - (1 - q) = q := by ring
        rw [h1q]
        by_cases hlt : s a < N₀
        · have hmono : ⌈(s a : ℝ) ^ p⌉₊ ≤ ⌈(N₀ : ℝ) ^ p⌉₊ := by
            apply Nat.ceil_mono
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) hp0.le
          calc C * 2 ^ (c * ⌈(s a : ℝ) ^ p⌉₊)
              ≤ C * 2 ^ (c * ⌈(N₀ : ℝ) ^ p⌉₊) := by gcongr
            _ = C' := rfl
            _ ≤ C' * 2 ^ ⌈(s a : ℝ) ^ q⌉₊ := Nat.le_mul_of_pos_right C' (by positivity)
        · push Not at hlt
          have hpos_sa : (1 : ℝ) ≤ (s a : ℝ) := by
            have : 1 ≤ N₀ := Nat.succ_le_succ (Nat.zero_le _)
            exact_mod_cast this.trans hlt
          have h2c_pos : (0 : ℝ) < 2 * c := by
            have : 0 < c := Nat.pos_of_ne_zero hc
            positivity
          have hpow_ge : (2 * c : ℝ) ≤ (s a : ℝ) ^ (q - p) := by
            have h1 : (2 * c : ℝ) ^ (1 / (q - p)) ≤ (s a : ℝ) := by
              have hN : ((2 * c : ℝ) ^ (1 / (q - p))) ≤ (N₀ : ℝ) := by
                have := Nat.le_ceil ((2 * c : ℝ) ^ (1 / (q - p)))
                have hN1 : (⌈((2 * c : ℝ) ^ (1 / (q - p)))⌉₊ : ℝ) ≤ (N₀ : ℝ) := by
                  dsimp [N₀]
                  exact_mod_cast Nat.le_succ _
                linarith
              exact hN.trans (by exact_mod_cast hlt)
            have h2 := Real.rpow_le_rpow (by positivity) h1 hqp.le
            rwa [← Real.rpow_mul h2c_pos.le, one_div_mul_cancel hqp.ne', Real.rpow_one] at h2
          have hxp_ge1 : (1 : ℝ) ≤ (s a : ℝ) ^ p := Real.one_le_rpow hpos_sa hp0.le
          have hceil_le : (⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ 2 * (s a : ℝ) ^ p := by
            have hlt1 : (⌈(s a : ℝ) ^ p⌉₊ : ℝ) < (s a : ℝ) ^ p + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            linarith
          have hexp_real : (c * ⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ (s a : ℝ) ^ q := by
            calc (c * ⌈(s a : ℝ) ^ p⌉₊ : ℝ)
                ≤ (c : ℝ) * (2 * (s a : ℝ) ^ p) := by gcongr
              _ = (2 * c : ℝ) * (s a : ℝ) ^ p := by ring
              _ ≤ (s a : ℝ) ^ (q - p) * (s a : ℝ) ^ p := by gcongr
              _ = (s a : ℝ) ^ ((q - p) + p) :=
                  (Real.rpow_add (by linarith : (0 : ℝ) < s a) _ _).symm
              _ = (s a : ℝ) ^ q := by ring_nf
          have hexp_nat : c * ⌈(s a : ℝ) ^ p⌉₊ ≤ ⌈(s a : ℝ) ^ q⌉₊ := by
            exact_mod_cast hexp_real.trans (Nat.le_ceil _)
          have hC_le : C ≤ C' := Nat.le_mul_of_pos_right C (by positivity)
          exact Nat.mul_le_mul hC_le (Nat.pow_le_pow_right (by norm_num) hexp_nat)
  · intro h ε hε C hcomp
    apply h (1 - ε) (by linarith) C 1
    simpa [one_mul] using hcomp

/-- Weak $k_1$-ETH implies Weak $k_2$-ETH whenever $k_1 \le k_2$, since every $k_1$-CNF formula is
a $k_2$-CNF formula with identical bitstring encoding. -/
@[category API, AMS 68]
theorem weak_k_eth_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : NoSubexpPowerTime (fun F : KCNF k₁ => F.val.isSatisfiable) (fun F => F.val.numVars)) :
    NoSubexpPowerTime (fun F : KCNF k₂ => F.val.isSatisfiable) (fun F => F.val.numVars) := by
  intro ε hε C ⟨M, hM⟩
  apply h ε hε C
  exact ⟨M, fun F => hM ⟨F.val, fun c hc => (F.property c hc).trans hk⟩⟩

/-- For any $k$-CNF formula, the input length satisfies $L \le n + (k + 1) m$. -/
@[category API, AMS 68]
theorem kcnf_length_le {k : ℕ} {F : CNF} (hF : F.IsKCNF k) :
    F.length ≤ F.numVars + (k + 1) * F.clauses.card := by
  unfold CNF.length
  have hsum : ∑ c ∈ F.clauses, c.card ≤ F.clauses.card * k := by
    calc ∑ c ∈ F.clauses, c.card
        ≤ ∑ _c ∈ F.clauses, k := Finset.sum_le_sum fun c hc => hF c hc
      _ = F.clauses.card * k := by simp
  linarith

/-- A CNF formula is satisfiable iff its satisfying assignment count is positive. -/
@[category API, AMS 68]
theorem cnf_isSatisfiable_iff_numSatAssignments_pos (F : CNF) :
    F.isSatisfiable = true ↔ 0 < F.numSatAssignments := by
  simp [CNF.isSatisfiable, CNF.numSatAssignments, Finset.card_pos, Finset.filter_nonempty_iff]

/-- The number of satisfying assignments of an $n$-variable CNF formula is at most $2^n$. -/
@[category API, AMS 68]
theorem cnf_numSatAssignments_le (F : CNF) : F.numSatAssignments ≤ 2 ^ F.numVars := by
  calc F.numSatAssignments
      ≤ (Finset.univ : Finset (Fin F.numVars → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ F.numVars := by simp

/-- An empty CNF formula on $n$ variables has length $n$, is satisfiable, and has $2^n$
satisfying assignments (counting unused variables). -/
@[category API, AMS 68]
theorem empty_cnf_props (n : ℕ) :
    let F : CNF := ⟨n, ∅⟩
    F.length = n ∧ F.isSatisfiable = true ∧ F.numSatAssignments = 2 ^ n := by
  refine ⟨by simp [CNF.length], by simp [CNF.isSatisfiable, CNF.eval],
    by simp [CNF.numSatAssignments, CNF.eval]⟩

/-- Any CNF formula containing the empty clause is unsatisfiable and has $0$ satisfying
assignments. -/
@[category API, AMS 68]
theorem empty_clause_unsat (F : CNF) (h : ∅ ∈ F.clauses) :
    F.isSatisfiable = false ∧ F.numSatAssignments = 0 := by
  have heval : ∀ α, F.eval α = false := by
    intro α
    simp only [CNF.eval, decide_eq_false_iff_not, not_forall]
    exact ⟨∅, h, by simp⟩
  constructor
  · simp [CNF.isSatisfiable, heval]
  · simp [CNF.numSatAssignments, heval]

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

/-- Unit test: the 1-variable contradiction $(x_0) \land (\neg x_0)$ is a 3CNF of length $5$
with $0$ satisfying assignments. -/
@[category test, AMS 68]
theorem contradiction_3cnf_test :
    let F : CNF := ⟨1, {{(0, true)}, {(0, false)}}⟩
    F.length = 5 ∧ F.IsKCNF 3 ∧ F.isSatisfiable = false ∧ F.numSatAssignments = 0 := by
  decide

/-- Unit test: the 2-variable clause $(x_0 \lor \neg x_1)$ is a 3CNF of length $5$ with $3$
satisfying assignments. -/
@[category test, AMS 68]
theorem satisfiable_2var_3cnf_test :
    let F : CNF := ⟨2, {{(0, true), (1, false)}}⟩
    F.length = 5 ∧ F.IsKCNF 3 ∧ F.isSatisfiable = true ∧ F.numSatAssignments = 3 := by
  decide

/-- Unit test: the 2-variable formula $(x_0)$ with unused variable $x_1$ has length $4$ and $2$
satisfying assignments. -/
@[category test, AMS 68]
theorem unused_var_cnf_test :
    let F : CNF := ⟨2, {{(0, true)}}⟩
    F.length = 4 ∧ F.isSatisfiable = true ∧ F.numSatAssignments = 2 := by
  decide

end Arxiv.«2611.02650»
