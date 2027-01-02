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
# Satisfiability Hypothesis and Weak ETH

This file formalizes open fine-grained complexity conjectures from the MIT Hardness Group's
preprint *ETH is Dead, Long Live SH* ([arXiv:2611.02650](https://arxiv.org/abs/2611.02650)).

Following the refutation of Impagliazzo and Paturi's Exponential Time Hypothesis (ETH) via
$2^{O(n \log\log n / \sqrt{\log n})}$-time algorithms for $k$-SAT, the authors advocate returning
to Stearns and Hunt's 1990 **Satisfiability Hypothesis (SH)**, which asserts that CNF
satisfiability on formulas of length $L = n + m + \sum_{c} |c|$ cannot be decided in
$O(2^{L^{1-\varepsilon}})$ time for any constant $\varepsilon > 0$. They prove SH is equivalent
to **Weak ETH** (3SAT on $n$ variables cannot be decided in $O(2^{n^{1-\varepsilon}})$ time for
any $\varepsilon > 0$) and to Weak $k$-ETH for every fixed $k \ge 3$, with analogous counting
hypotheses **#SH** and **Weak #ETH**.

*References:*
- MIT Hardness Group, Josh Brunner, Erik D. Demaine, Fabian Frei, Timothy Gomez, Markus Hecher,
  Jeffery Li, and Jayson Lynch, *ETH is Dead, Long Live SH*,
  [arXiv:2611.02650](https://arxiv.org/abs/2611.02650).
- Richard E. Stearns and Harry B. Hunt III, *Power indices and easier hard problems*,
  Mathematical Systems Theory 23(1):209--225, 1990.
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

/-! ## API lemmas and unit tests -/

/-- Monotonicity of `ComputableInTime` in the step bound. -/
@[category API, AMS 68]
theorem computableInTime_mono {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} {T₁ T₂ : α → ℕ} (hT : ∀ a, T₁ a ≤ T₂ a)
    (hf : ComputableInTime f T₁) : ComputableInTime f T₂ :=
  let ⟨M, hM⟩ := hf
  ⟨M, fun a => (hM a).map fun h => { h with steps_le_m := h.steps_le_m.trans (hT a) }⟩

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
  refine ⟨fun h p hp C c hcomp => ?_, fun h ε hε C hcomp =>
    h (1 - ε) (by linarith) C 1 (by simpa [one_mul] using hcomp)⟩
  set p' : ℝ := max p 0; set q : ℝ := (p' + 1) / 2
  have hqp : 0 < q - p' := by dsimp [q, p']; linarith [max_lt hp (by norm_num : (0 : ℝ) < 1)]
  set N₀ : ℕ := ⌈((2 * c + 1 : ℝ) ^ (1 / (q - p')))⌉₊ + 1
  set C' : ℕ := C * 2 ^ (c * (⌈(N₀ : ℝ) ^ p'⌉₊ + 1))
  apply h (1 - q) (by dsimp [q, p']; linarith [max_lt hp (by norm_num : (0 : ℝ) < 1)]) C'
  refine computableInTime_mono (fun a => ?_) hcomp
  rw [show 1 - (1 - q) = q by ring]
  by_cases hlt : s a < N₀
  · have hle : ⌈(s a : ℝ) ^ p⌉₊ ≤ ⌈(N₀ : ℝ) ^ p'⌉₊ + 1 := by
      rcases eq_or_ne (s a) 0 with h0 | h0
      · rw [h0]; by_cases hp0 : p = 0 <;> simp [hp0]
      · have h1 : (1 : ℝ) ≤ s a := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
        exact (Nat.ceil_mono ((Real.rpow_le_rpow_of_exponent_le h1 (le_max_left p 0)).trans
          (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hlt.le) (le_max_right p 0)))).trans
          (Nat.le_succ _)
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left c hle))).trans (Nat.le_mul_of_pos_right C' (by positivity))
  · have hsa1 : (1 : ℝ) ≤ s a :=
      Nat.one_le_cast.mpr ((Nat.succ_le_succ (Nat.zero_le _)).trans (not_lt.mp hlt))
    have hpow_ge : (2 * c + 1 : ℝ) ≤ (s a : ℝ) ^ (q - p') := by
      have h1 : (2 * c + 1 : ℝ) ^ (1 / (q - p')) ≤ s a :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (not_lt.mp hlt)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 hqp.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hqp.ne', Real.rpow_one] at h2
    have hceil_le : (⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ 2 * (s a : ℝ) ^ p' := by
      have h1 := Nat.ceil_lt_add_one (a := (s a : ℝ) ^ p') (by positivity)
      have h2 : (⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ ⌈(s a : ℝ) ^ p'⌉₊ :=
        Nat.cast_le.mpr (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hsa1 (le_max_left p 0)))
      linarith [Real.one_le_rpow hsa1 (le_max_right p 0)]
    have hexp_real : (c * ⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ (s a : ℝ) ^ q := by
      calc (c * ⌈(s a : ℝ) ^ p⌉₊ : ℝ) ≤ (2 * c + 1 : ℝ) * (s a : ℝ) ^ p' := by nlinarith
        _ ≤ (s a : ℝ) ^ (q - p') * (s a : ℝ) ^ p' := by gcongr
        _ = (s a : ℝ) ^ q := by rw [← Real.rpow_add (by linarith), sub_add_cancel]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right C (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by exact_mod_cast hexp_real.trans (Nat.le_ceil _)))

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
