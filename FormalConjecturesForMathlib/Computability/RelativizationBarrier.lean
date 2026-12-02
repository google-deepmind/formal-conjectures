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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Countable.Small
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Baker–Gill–Solovay (1975) Relativization Barrier

This file formalizes the Baker–Gill–Solovay (1975) Relativization Barrier for `P` vs `NP`:
there exist oracles `A` and `B` such that `P^A = NP^A` and `P^B ≠ NP^B`.

## Main Definitions and Results

1. **Concrete Countable Oracle Machine Model (`OracleTM`)**:
   - `Oracle := List Bool → Bool` and `Language := List Bool → Bool`.
   - `OracleTM`: a concrete deterministic oracle Turing machine with finite control states
     (`Fin numStates`), a read-only input tape, two bidirectional work stacks (a full Turing
     work tape), finite unary counters (`Fin numRegs → ℕ`), and an explicit oracle query tape
     supporting `pushQuery`, `clearQuery`, and single-step `queryOracle`.
   - `Encodable OracleTM` and `Countable (OracleTM × Polynomial ℕ)`.
   - Query-complexity invariants: in `t` steps, an `OracleTM` makes at most `t` oracle queries
     (`length_queries_le`), every queried string has length strictly less than `t`
     (`mem_queries_length_lt`), and execution depends only on the oracle's values on queried
     strings (`run_congr_queries`, `run_congr_lt`).
2. **Relativized Complexity Classes (`P_O`, `NP_O`)**:
   - `P_O A`: languages decided by an `OracleTM` with oracle `A` in polynomial time.
   - `NP_O A`: languages verified by a deterministic polynomial-time `OracleTM` with oracle `A`
     and polynomial-length witnesses.
   - `P_O_subset_NP_O`: for every oracle `A`, `P_O A ⊆ NP_O A`.
3. **Collapsing Oracle (`baker_gill_solovay_equal`)**:
   - `univOracle`: a stratified universal oracle defined by well-founded recursion on query
     length `q.length`. Because a `t`-step oracle computation only queries strings of length
     `< t`, evaluating an encoded `NP` verifier on a query of length `> t` is non-circular.
   - Composable finite-state machine blocks (`Block`) with Horner polynomial evaluation
     (`Block.evalPoly`) construct a polynomial-time deterministic machine querying `univOracle`.
   - `P_O_eq_NP_O_univOracle : P_O univOracle = NP_O univOracle` and
     `baker_gill_solovay_equal : ∃ A : Oracle, P_O A = NP_O A`.
4. **Separating Oracle (`baker_gill_solovay_not_equal`)**:
   - `unaryExistsLang B`: the canonical `NP^B` language `{ x | ∃ y, |y| = |x| ∧ B y = true }`,
     proved to belong to `NP_O B` for every oracle `B` (`unaryExistsLang_mem_NP_O`).
   - `diagOracle`: constructed by stage-by-stage diagonalization over all pairs `(M, p)` of
     `OracleTM × Polynomial ℕ`, using `p(n) < 2^n` and pigeonhole to diagonalize each machine
     while freezing all queries from prior stages.
   - `P_O_ne_NP_O_diagOracle : P_O diagOracle ≠ NP_O diagOracle` and
     `baker_gill_solovay_not_equal : ∃ B : Oracle, P_O B ≠ NP_O B`.
5. **Relativization Barrier (`baker_gill_solovay_barrier`)**:
   - `(∃ A : Oracle, P_O A = NP_O A) ∧ (∃ B : Oracle, P_O B ≠ NP_O B)`.

*References:*
- T. Baker, J. Gill, and R. Solovay, *Relativizations of the P =? NP question*,
  SIAM Journal on Computing 4(4), 1975, 431–442.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, Chapter 3.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Oracles, Languages, and Prefix-Free Pair Encoding -/

/-- An oracle is a Boolean decision predicate on binary strings. -/
abbrev Oracle := List Bool → Bool

/-- A decision language is a Boolean predicate on binary strings. -/
abbrev Language := List Bool → Bool

/-- Prefix-free encoding of a pair of bitstrings `(x, w)`:
each bit `b` of `x` is encoded as `[true, b]`, terminated by `false`, followed by `w` verbatim. -/
def encodePair (x w : List Bool) : List Bool :=
  (x.flatMap fun b => [true, b]) ++ false :: w

@[simp]
theorem encodePair_nil (w : List Bool) : encodePair [] w = false :: w := rfl

@[simp]
theorem encodePair_cons (b : Bool) (x w : List Bool) :
    encodePair (b :: x) w = true :: b :: encodePair x w := rfl

/-- `encodePair` is injective on pairs of bitstrings. -/
theorem encodePair_injective :
    Function.Injective (fun p : List Bool × List Bool => encodePair p.1 p.2) := by
  rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ h
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil =>
      simp only [encodePair_nil, List.cons.injEq, true_and] at h
      exact Prod.ext rfl h
    | cons b x₂ =>
      simp only [encodePair_nil, encodePair_cons, List.cons.injEq, Bool.false_eq_true,
        false_and] at h
  | cons b₁ x₁ ih =>
    cases x₂ with
    | nil =>
      simp only [encodePair_cons, encodePair_nil, List.cons.injEq, Bool.true_eq_false,
        false_and] at h
    | cons b₂ x₂ =>
      simp only [encodePair_cons, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ih x₂ hrest)
      rfl

/-! ## Section 2: Concrete Deterministic Oracle Turing Machines -/

/-- A single-step instruction of a deterministic oracle Turing machine with `s` control states
and `r` unary counter registers. -/
inductive Instr (s r : ℕ) : Type
  | accept : Instr s r
  | reject : Instr s r
  | readInput (onFalse onTrue onEnd : Fin s) : Instr s r
  | pushWork (tape : Bool) (b : Bool) (next : Fin s) : Instr s r
  | popWork (tape : Bool) (onFalse onTrue onEmpty : Fin s) : Instr s r
  | incReg (reg : Fin r) (next : Fin s) : Instr s r
  | decReg (reg : Fin r) (onZero onSucc : Fin s) : Instr s r
  | pushQuery (b : Bool) (next : Fin s) : Instr s r
  | clearQuery (next : Fin s) : Instr s r
  | queryOracle (onFalse onTrue : Fin s) : Instr s r
  deriving DecidableEq

/-- Remap the target states of an instruction along `f : Fin s₁ → Fin s₂`. -/
def Instr.mapState {s₁ s₂ r : ℕ} (f : Fin s₁ → Fin s₂) : Instr s₁ r → Instr s₂ r
  | .accept => .accept
  | .reject => .reject
  | .readInput onF onT onE => .readInput (f onF) (f onT) (f onE)
  | .pushWork tape b next => .pushWork tape b (f next)
  | .popWork tape onF onT onE => .popWork tape (f onF) (f onT) (f onE)
  | .incReg reg next => .incReg reg (f next)
  | .decReg reg onZ onS => .decReg reg (f onZ) (f onS)
  | .pushQuery b next => .pushQuery b (f next)
  | .clearQuery next => .clearQuery (f next)
  | .queryOracle onF onT => .queryOracle (f onF) (f onT)

/-- The data configuration (tapes, unary registers, and oracle query tape) of an oracle machine
with `r` unary registers. -/
structure TapeConfig (r : ℕ) where
  input : List Bool
  workL : List Bool
  workR : List Bool
  regs : Fin r → ℕ
  query : List Bool

/-- Initial tape configuration on input `x`, with empty work stacks, zeroed registers, and
an empty query tape. -/
def initTape (r : ℕ) (x : List Bool) : TapeConfig r where
  input := x
  workL := []
  workR := []
  regs := fun _ => 0
  query := []

/-- Execute one instruction on a tape configuration with oracle `A`.
Returns `Sum.inl b` on halting (`accept`/`reject`), or `Sum.inr (nextState, nextCfg)` otherwise. -/
def stepInstr {s r : ℕ} (A : Oracle) (instr : Instr s r) (cfg : TapeConfig r) :
    Sum Bool (Fin s × TapeConfig r) :=
  match instr with
  | .accept => Sum.inl true
  | .reject => Sum.inl false
  | .readInput onF onT onE =>
    match cfg.input with
    | [] => Sum.inr (onE, cfg)
    | false :: rest => Sum.inr (onF, { cfg with input := rest })
    | true :: rest => Sum.inr (onT, { cfg with input := rest })
  | .pushWork false b next => Sum.inr (next, { cfg with workL := b :: cfg.workL })
  | .pushWork true b next => Sum.inr (next, { cfg with workR := b :: cfg.workR })
  | .popWork false onF onT onE =>
    match cfg.workL with
    | [] => Sum.inr (onE, cfg)
    | false :: rest => Sum.inr (onF, { cfg with workL := rest })
    | true :: rest => Sum.inr (onT, { cfg with workL := rest })
  | .popWork true onF onT onE =>
    match cfg.workR with
    | [] => Sum.inr (onE, cfg)
    | false :: rest => Sum.inr (onF, { cfg with workR := rest })
    | true :: rest => Sum.inr (onT, { cfg with workR := rest })
  | .incReg reg next =>
    Sum.inr (next, { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 1) })
  | .decReg reg onZ onS =>
    match cfg.regs reg with
    | 0 => Sum.inr (onZ, cfg)
    | k + 1 => Sum.inr (onS, { cfg with regs := Function.update cfg.regs reg k })
  | .pushQuery b next => Sum.inr (next, { cfg with query := cfg.query ++ [b] })
  | .clearQuery next => Sum.inr (next, { cfg with query := [] })
  | .queryOracle onF onT => Sum.inr (if A cfg.query then onT else onF, cfg)

/-- Remapping states commutes with `stepInstr`. -/
theorem stepInstr_mapState {s₁ s₂ r : ℕ} (A : Oracle) (f : Fin s₁ → Fin s₂)
    (instr : Instr s₁ r) (cfg : TapeConfig r) :
    stepInstr A (instr.mapState f) cfg =
      (stepInstr A instr cfg).map id (fun p => (f p.1, p.2)) := by
  cases instr with
  | accept | reject | pushQuery _ _ | clearQuery _ => rfl
  | queryOracle _ _ =>
    simp only [Instr.mapState, stepInstr]
    split <;> rfl
  | readInput _ _ _ =>
    simp only [Instr.mapState, stepInstr]
    cases cfg.input with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  | pushWork tape _ _ =>
    cases tape <;> rfl
  | popWork tape _ _ _ =>
    cases tape with
    | false =>
      simp only [Instr.mapState, stepInstr]
      cases cfg.workL with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    | true =>
      simp only [Instr.mapState, stepInstr]
      cases cfg.workR with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  | incReg _ _ => rfl
  | decReg reg _ _ =>
    simp only [Instr.mapState, stepInstr]
    cases cfg.regs reg <;> rfl

/-- Non-query instructions execute identically under any two oracles. -/
theorem stepInstr_congr_nonQuery {s r : ℕ} (A₁ A₂ : Oracle) (instr : Instr s r)
    (cfg : TapeConfig r) (h : ∀ onF onT, instr ≠ .queryOracle onF onT) :
    stepInstr A₁ instr cfg = stepInstr A₂ instr cfg := by
  cases instr with
  | accept | reject | readInput _ _ _ | incReg _ _ | decReg _ _ _
  | pushQuery _ _ | clearQuery _ => rfl
  | pushWork tape _ _ => cases tape <;> rfl
  | popWork tape _ _ _ => cases tape <;> rfl
  | queryOracle onF onT => exact absurd rfl (h onF onT)

/-- A concrete deterministic oracle Turing machine with finite control, two work stacks,
unary counters, and a query tape. -/
structure OracleTM where
  numStates : ℕ
  numRegs : ℕ
  start : Fin numStates
  trans : Fin numStates → Instr numStates numRegs

namespace OracleTM

/-- Run machine `M` with oracle `A` for at most `fuel` steps from control state `st` and
tape configuration `cfg`. Returns `some true` on accept, `some false` on reject, or `none`
if `fuel` is exhausted before halting. -/
def runFrom (M : OracleTM) (A : Oracle) :
    ℕ → Fin M.numStates → TapeConfig M.numRegs → Option Bool
  | 0, _, _ => none
  | fuel + 1, st, cfg =>
    match stepInstr A (M.trans st) cfg with
    | Sum.inl b => some b
    | Sum.inr (st', cfg') => M.runFrom A fuel st' cfg'

theorem runFrom_succ (M : OracleTM) (A : Oracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) :
    M.runFrom A (fuel + 1) st cfg =
      match stepInstr A (M.trans st) cfg with
      | Sum.inl b => some b
      | Sum.inr (st', cfg') => M.runFrom A fuel st' cfg' := rfl

/-- Run machine `M` with oracle `A` on input `x` for at most `t` steps. -/
def run (M : OracleTM) (A : Oracle) (t : ℕ) (x : List Bool) : Option Bool :=
  M.runFrom A t M.start (initTape M.numRegs x)

/-- Record the list of oracle queries made by `M` during up to `fuel` steps from `(st, cfg)`. -/
def queriesFrom (M : OracleTM) (A : Oracle) :
    ℕ → Fin M.numStates → TapeConfig M.numRegs → List (List Bool)
  | 0, _, _ => []
  | fuel + 1, st, cfg =>
    match M.trans st with
    | .queryOracle onF onT =>
      cfg.query :: M.queriesFrom A fuel (if A cfg.query then onT else onF) cfg
    | instr =>
      match stepInstr A instr cfg with
      | Sum.inl _ => []
      | Sum.inr (st', cfg') => M.queriesFrom A fuel st' cfg'

/-- The list of oracle queries made by `M` on input `x` during up to `t` steps. -/
def queries (M : OracleTM) (A : Oracle) (t : ℕ) (x : List Bool) : List (List Bool) :=
  M.queriesFrom A t M.start (initTape M.numRegs x)

/-- Halting runs are monotone in the step budget. -/
theorem runFrom_mono (M : OracleTM) (A : Oracle) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) {b : Bool}
    (h : M.runFrom A t₁ st cfg = some b) :
    M.runFrom A t₂ st cfg = some b := by
  induction t₁ generalizing t₂ st cfg with
  | zero => simp [runFrom] at h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      simp only [runFrom] at h ⊢
      cases hstep : stepInstr A (M.trans st) cfg with
      | inl res => simpa [hstep] using h
      | inr nxt =>
        simp only [hstep] at h
        exact ih (Nat.le_of_succ_le_succ hle) nxt.1 nxt.2 h

/-- Halting runs from the initial configuration are monotone in the time bound. -/
theorem run_mono (M : OracleTM) (A : Oracle) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (x : List Bool) {b : Bool} (h : M.run A t₁ x = some b) :
    M.run A t₂ x = some b :=
  M.runFrom_mono A hle M.start (initTape M.numRegs x) h

/-- A single step increases the query tape length by at most `1`. -/
theorem stepInstr_query_length_le {s r : ℕ} (A : Oracle) (instr : Instr s r)
    (cfg : TapeConfig r) {st' : Fin s} {cfg' : TapeConfig r}
    (h : stepInstr A instr cfg = Sum.inr (st', cfg')) :
    cfg'.query.length ≤ cfg.query.length + 1 := by
  cases instr with
  | accept | reject => simp [stepInstr] at h
  | readInput _ _ _ =>
    simp only [stepInstr] at h
    cases h_in : cfg.input with
    | nil => simp [h_in] at h; rcases h with ⟨_, rfl⟩; omega
    | cons b rest =>
      cases b <;> (simp [h_in] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega)
  | pushWork tape _ _ =>
    cases tape <;> (simp [stepInstr] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega)
  | popWork tape _ _ _ =>
    cases tape with
    | false =>
      simp only [stepInstr] at h
      cases h_w : cfg.workL with
      | nil => simp [h_w] at h; rcases h with ⟨_, rfl⟩; omega
      | cons b rest =>
        cases b <;> (simp [h_w] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega)
    | true =>
      simp only [stepInstr] at h
      cases h_w : cfg.workR with
      | nil => simp [h_w] at h; rcases h with ⟨_, rfl⟩; omega
      | cons b rest =>
        cases b <;> (simp [h_w] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega)
  | incReg _ _ => simp [stepInstr] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
  | decReg reg _ _ =>
    simp only [stepInstr] at h
    cases h_r : cfg.regs reg with
    | zero => simp [h_r] at h; rcases h with ⟨_, rfl⟩; omega
    | succ k => simp [h_r] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega
  | pushQuery b _ =>
    simp only [stepInstr, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | clearQuery _ =>
    simp only [stepInstr, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | queryOracle _ _ =>
    simp only [stepInstr, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    omega

/-- In `fuel` steps, `M` makes at most `fuel` oracle queries. -/
theorem length_queriesFrom_le (M : OracleTM) (A : Oracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) :
    (M.queriesFrom A fuel st cfg).length ≤ fuel := by
  induction fuel generalizing st cfg with
  | zero => simp [queriesFrom]
  | succ fuel ih =>
    simp only [queriesFrom]
    generalize M.trans st = instr
    cases instr with
    | queryOracle onF onT =>
      simp only [List.length_cons]
      have := ih (if A cfg.query then onT else onF) cfg
      omega
    | accept | reject | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
    | decReg _ _ _ | pushQuery _ _ | clearQuery _ =>
      dsimp only
      split
      · simp
      · rename_i st' cfg' _
        have := ih st' cfg'
        omega

/-- In `t` steps, `M` makes at most `t` oracle queries. -/
theorem length_queries_le (M : OracleTM) (A : Oracle) (t : ℕ) (x : List Bool) :
    (M.queries A t x).length ≤ t :=
  M.length_queriesFrom_le A t M.start (initTape M.numRegs x)

/-- Every oracle query made during `fuel` steps has length strictly less than
`cfg.query.length + fuel`. -/
theorem mem_queriesFrom_length_lt (M : OracleTM) (A : Oracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) {q : List Bool}
    (hq : q ∈ M.queriesFrom A fuel st cfg) :
    q.length < cfg.query.length + fuel := by
  induction fuel generalizing st cfg with
  | zero => simp [queriesFrom] at hq
  | succ fuel ih =>
    simp only [queriesFrom] at hq
    generalize M.trans st = instr at hq
    cases instr with
    | queryOracle onF onT =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | htail
      · omega
      · have := ih (if A cfg.query then onT else onF) cfg htail
        omega
    | accept | reject | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
    | decReg _ _ _ | pushQuery _ _ | clearQuery _ =>
      dsimp only at hq
      split at hq
      · simp at hq
      · rename_i st' cfg' hstep
        have hlen := stepInstr_query_length_le A _ cfg hstep
        have hlt := ih st' cfg' hq
        omega

/-- Every oracle query made during a `t`-step run has length strictly less than `t`. -/
theorem mem_queries_length_lt (M : OracleTM) (A : Oracle) (t : ℕ) (x : List Bool)
    {q : List Bool} (hq : q ∈ M.queries A t x) :
    q.length < t := by
  have := M.mem_queriesFrom_length_lt A t M.start (initTape M.numRegs x) hq
  simpa [initTape] using this

/-- If two oracles agree on every query made by `M` under `A₁`, then `M` produces the exact
same result under `A₁` and `A₂`. -/
theorem runFrom_congr_queries (M : OracleTM) (A₁ A₂ : Oracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs)
    (hagree : ∀ q ∈ M.queriesFrom A₁ fuel st cfg, A₁ q = A₂ q) :
    M.runFrom A₁ fuel st cfg = M.runFrom A₂ fuel st cfg := by
  induction fuel generalizing st cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [runFrom]
    by_cases hq : ∃ onF onT, M.trans st = .queryOracle onF onT
    · rcases hq with ⟨onF, onT, htr⟩
      have hhead : cfg.query ∈ M.queriesFrom A₁ (fuel + 1) st cfg := by
        simp [queriesFrom, htr]
      have hA : A₁ cfg.query = A₂ cfg.query := hagree cfg.query hhead
      simp only [htr, stepInstr, hA]
      apply ih
      intro q hmem
      apply hagree
      simp only [queriesFrom, htr, hA, List.mem_cons]
      exact Or.inr hmem
    · have hnq : ∀ onF onT, M.trans st ≠ .queryOracle onF onT := by
        intro onF onT h; exact hq ⟨onF, onT, h⟩
      have heq : stepInstr A₁ (M.trans st) cfg = stepInstr A₂ (M.trans st) cfg :=
        stepInstr_congr_nonQuery A₁ A₂ (M.trans st) cfg hnq
      rw [heq]
      cases hstep : stepInstr A₂ (M.trans st) cfg with
      | inl _ => rfl
      | inr nxt =>
        apply ih
        intro q hmem
        apply hagree
        simp only [queriesFrom]
        generalize htr : M.trans st = instr
        rw [htr] at hnq heq hstep
        cases instr with
        | queryOracle onF onT => exact absurd rfl (hnq onF onT)
        | accept | reject | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
        | decReg _ _ _ | pushQuery _ _ | clearQuery _ =>
          simpa [heq, hstep] using hmem

/-- If two oracles agree on every string queried during `M.run A₁ t x`, then `M` outputs the
same value under `A₁` and `A₂`. -/
theorem run_congr_queries (M : OracleTM) (A₁ A₂ : Oracle) (t : ℕ) (x : List Bool)
    (hagree : ∀ q ∈ M.queries A₁ t x, A₁ q = A₂ q) :
    M.run A₁ t x = M.run A₂ t x :=
  M.runFrom_congr_queries A₁ A₂ t M.start (initTape M.numRegs x) hagree

/-- If two oracles agree on all strings of length strictly less than `t`, then `M.run` for `t`
steps yields the exact same result under both oracles. -/
theorem run_congr_lt (M : OracleTM) (A₁ A₂ : Oracle) (t : ℕ) (x : List Bool)
    (hagree : ∀ q, q.length < t → A₁ q = A₂ q) :
    M.run A₁ t x = M.run A₂ t x :=
  M.run_congr_queries A₁ A₂ t x (fun q hq => hagree q (M.mem_queries_length_lt A₁ t x hq))

end OracleTM

/-! ## Section 3: Encodability and Countability of `OracleTM` and `Polynomial ℕ` -/

/-- Explicit equivalence between `Instr s r` and a nested sum of encodable types. -/
def instrEquiv (s r : ℕ) :
    Instr s r ≃
      Unit ⊕ Unit ⊕ (Fin s × Fin s × Fin s) ⊕ (Bool × Bool × Fin s) ⊕
      (Bool × Fin s × Fin s × Fin s) ⊕ (Fin r × Fin s) ⊕ (Fin r × Fin s × Fin s) ⊕
      (Bool × Fin s) ⊕ Fin s ⊕ (Fin s × Fin s) where
  toFun
    | .accept => Sum.inl ()
    | .reject => Sum.inr (Sum.inl ())
    | .readInput a b c => Sum.inr (Sum.inr (Sum.inl (a, b, c)))
    | .pushWork t b n => Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, n))))
    | .popWork t a b c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c)))))
    | .incReg g n => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, n))))))
    | .decReg g a b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, a, b)))))))
    | .pushQuery b n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, n))))))))
    | .clearQuery n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))))))
    | .queryOracle a b =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))))))))
  invFun
    | Sum.inl () => .accept
    | Sum.inr (Sum.inl ()) => .reject
    | Sum.inr (Sum.inr (Sum.inl (a, b, c))) => .readInput a b c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, n)))) => .pushWork t b n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c))))) => .popWork t a b c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, n)))))) => .incReg g n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, a, b))))))) =>
      .decReg g a b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, n)))))))) =>
      .pushQuery b n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))))))) =>
      .clearQuery n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b))))))))) =>
      .queryOracle a b
  left_inv i := by cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | ⟨a, b, c⟩ | ⟨t, b, n⟩ | ⟨t, a, b, c⟩ | ⟨g, n⟩ | ⟨g, a, b⟩ |
      ⟨b, n⟩ | n | ⟨a, b⟩ <;> rfl

instance (s r : ℕ) : Encodable (Instr s r) :=
  Encodable.ofEquiv _ (instrEquiv s r)

/-- Explicit equivalence packing an `OracleTM` into a sigma type of encodable components. -/
def oracleTMEquiv :
    OracleTM ≃ (s : ℕ) × (r : ℕ) × Fin s × (Fin s → Instr s r) where
  toFun M := ⟨M.numStates, M.numRegs, M.start, M.trans⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by rcases p with ⟨s, r, st, tr⟩; rfl

instance : Encodable OracleTM :=
  Encodable.ofEquiv _ oracleTMEquiv

/-- A trivial 1-state rejecting machine, witnessing `Nonempty OracleTM`. -/
def rejectTM : OracleTM where
  numStates := 1
  numRegs := 0
  start := ⟨0, Nat.zero_lt_one⟩
  trans := fun _ => .reject

instance : Nonempty OracleTM := ⟨rejectTM⟩

/-- `Polynomial ℕ` is countable, via the injective map sending a polynomial to its list of
coefficients up to `natDegree`. -/
theorem countable_polynomial_nat : Countable (Polynomial ℕ) := by
  refine Function.Injective.countable (f := fun p : Polynomial ℕ =>
    List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i.val)) ?_
  intro p q h
  ext n
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    have := congrArg List.length h
    simpa using this
  have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
  by_cases hn : n < p.natDegree + 1
  · have hget := congrArg (fun l => l[n]?) h
    have hn' : n < q.natDegree + 1 := hdeg ▸ hn
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
    simpa [hn, hn'] using hget
  · have hp : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp, hq]

/-- There exists a surjection `ℕ → OracleTM × Polynomial ℕ` enumerating all polynomial-time
oracle machine candidates. -/
theorem exists_surjective_enum : ∃ f : ℕ → OracleTM × Polynomial ℕ, Function.Surjective f := by
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  exact exists_surjective_nat (OracleTM × Polynomial ℕ)

/-! ## Section 4: Relativized Complexity Classes `P_O`, `NP_O`, and `P_O A ⊆ NP_O A` -/

/-- The relativized complexity class `P^A`: languages decided by a deterministic `OracleTM`
with oracle `A` within a polynomial number of steps `p(|x|)`. -/
def P_O (A : Oracle) : Set Language :=
  { L | ∃ (M : OracleTM) (p : Polynomial ℕ),
    ∀ x : List Bool, M.run A (p.eval x.length) x = some (L x) }

/-- The relativized complexity class `NP^A`: languages accepted by a deterministic polynomial-time
`OracleTM` verifier with oracle `A` and polynomial-length witnesses `w`. -/
def NP_O (A : Oracle) : Set Language :=
  { L | ∃ (M : OracleTM) (p q : Polynomial ℕ),
    ∀ x : List Bool,
      L x = true ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧
        M.run A (p.eval x.length) (encodePair x w) = some true }

/-- Helper machine simulating `M` on `x` when given `encodePair x []` on the input tape.
State `2 * s` represents `M`'s state `s`; state `2 * s + 1` reads the payload bit after a
leading `true` marker in `encodePair x []`. -/
def ignoreWitnessTM (M : OracleTM) : OracleTM where
  numStates := 2 * M.numStates
  numRegs := M.numRegs
  start := ⟨2 * M.start.val, by omega⟩
  trans := fun st =>
    let orig : Fin M.numStates := ⟨st.val / 2, by omega⟩
    let dbl : Fin M.numStates → Fin (2 * M.numStates) := fun j => ⟨2 * j.val, by omega⟩
    if st.val % 2 = 0 then
      match M.trans orig with
      | .readInput _ _ onE =>
        .readInput (dbl onE) ⟨2 * orig.val + 1, by omega⟩ (dbl onE)
      | instr => instr.mapState dbl
    else
      match M.trans orig with
      | .readInput onF onT onE => .readInput (dbl onF) (dbl onT) (dbl onE)
      | _ => .reject

/-- Even state index `2 * st` inside `ignoreWitnessTM M`. -/
def ignoreWitnessDbl (M : OracleTM) (st : Fin M.numStates) :
    Fin (ignoreWitnessTM M).numStates :=
  ⟨2 * st.val, by dsimp [ignoreWitnessTM]; omega⟩

/-- Odd state index `2 * st + 1` inside `ignoreWitnessTM M`. -/
def ignoreWitnessOdd (M : OracleTM) (st : Fin M.numStates) :
    Fin (ignoreWitnessTM M).numStates :=
  ⟨2 * st.val + 1, by dsimp [ignoreWitnessTM]; omega⟩

theorem ignoreWitnessTM_trans_dbl (M : OracleTM) (st : Fin M.numStates) :
    (ignoreWitnessTM M).trans (ignoreWitnessDbl M st) =
      match M.trans st with
      | .readInput _ _ onE =>
        .readInput (ignoreWitnessDbl M onE) (ignoreWitnessOdd M st) (ignoreWitnessDbl M onE)
      | instr => instr.mapState (ignoreWitnessDbl M) := by
  have heven : (2 * st.val) % 2 = 0 := by omega
  have hdiv : (2 * st.val) / 2 = st.val := by omega
  dsimp only [ignoreWitnessTM, ignoreWitnessDbl, ignoreWitnessOdd]
  simp only [heven, ↓reduceIte, hdiv]
  cases M.trans st <;> rfl

theorem ignoreWitnessTM_trans_odd (M : OracleTM) (st : Fin M.numStates) :
    (ignoreWitnessTM M).trans (ignoreWitnessOdd M st) =
      match M.trans st with
      | .readInput onF onT onE =>
        .readInput (ignoreWitnessDbl M onF) (ignoreWitnessDbl M onT) (ignoreWitnessDbl M onE)
      | _ => .reject := by
  have hodd : ¬ ((2 * st.val + 1) % 2 = 0) := by omega
  have hdiv : (2 * st.val + 1) / 2 = st.val := by omega
  have horig : (⟨(2 * st.val + 1) / 2, by omega⟩ : Fin M.numStates) = st := Fin.ext hdiv
  dsimp only [ignoreWitnessTM, ignoreWitnessDbl, ignoreWitnessOdd]
  simp only [hodd, ↓reduceIte, horig]

/-- Any instruction other than `readInput` ignores and preserves the `input` tape. -/
theorem stepInstr_nonReadInput {s r : ℕ} (A : Oracle) (instr : Instr s r)
    (cfg cfg' : TapeConfig r) (hni : ∀ a b c, instr ≠ .readInput a b c)
    (hwL : cfg'.workL = cfg.workL) (hwR : cfg'.workR = cfg.workR)
    (hregs : cfg'.regs = cfg.regs) (hq : cfg'.query = cfg.query) :
    stepInstr A instr cfg' =
      (stepInstr A instr cfg).map id (fun p => (p.1, { p.2 with input := cfg'.input })) ∧
    (∀ st' cfg₁, stepInstr A instr cfg = Sum.inr (st', cfg₁) → cfg₁.input = cfg.input) := by
  cases cfg with
  | mk in1 wL1 wR1 r1 q1 =>
    cases cfg' with
    | mk in2 wL2 wR2 r2 q2 =>
      dsimp only at hwL hwR hregs hq
      subst hwL hwR hregs hq
      cases instr with
      | readInput a b c => exact absurd rfl (hni a b c)
      | accept | reject => simp [stepInstr]
      | pushWork tape bit next => cases tape <;> simp [stepInstr]
      | popWork tape onF onT onE =>
        cases tape with
        | false =>
          cases wL2 with
          | nil => simp [stepInstr]
          | cons b rest => cases b <;> simp [stepInstr]
        | true =>
          cases wR2 with
          | nil => simp [stepInstr]
          | cons b rest => cases b <;> simp [stepInstr]
      | incReg reg next => simp [stepInstr]
      | decReg reg onZ onS =>
        cases hrv : r2 reg <;> simp [stepInstr, hrv]
      | pushQuery bit next => simp [stepInstr]
      | clearQuery next => simp [stepInstr]
      | queryOracle onF onT => simp [stepInstr]

/-- Input-tape simulation invariant for `ignoreWitnessTM`: `y` is either `encodePair x []`,
or both `x` and `y` have reached end-of-input. -/
def InputSim (x y : List Bool) : Prop :=
  y = encodePair x [] ∨ (x = [] ∧ y = [])

theorem ignoreWitnessTM_runFrom (M : OracleTM) (A : Oracle) :
    ∀ (t : ℕ) (st : Fin M.numStates) (cfg cfg' : TapeConfig M.numRegs) (b : Bool),
      InputSim cfg.input cfg'.input →
      cfg'.workL = cfg.workL → cfg'.workR = cfg.workR →
      cfg'.regs = cfg.regs → cfg'.query = cfg.query →
      M.runFrom A t st cfg = some b →
      (ignoreWitnessTM M).runFrom A (2 * t) (ignoreWitnessDbl M st) cfg' = some b := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [OracleTM.runFrom] at h
  | succ t ih =>
    intro st cfg cfg' b hsim hwL hwR hregs hq hrun
    simp only [OracleTM.runFrom] at hrun
    have htr_dbl := ignoreWitnessTM_trans_dbl M st
    by_cases hri : ∃ onF onT onE, M.trans st = .readInput onF onT onE
    · rcases hri with ⟨onF, onT, onE, htr⟩
      rw [htr] at hrun htr_dbl
      have htr_odd := ignoreWitnessTM_trans_odd M st
      rw [htr] at htr_odd
      rw [Nat.mul_succ]
      rcases hsim with hy | ⟨hx, hy⟩
      · cases hxin : cfg.input with
        | nil =>
          simp only [stepInstr, hxin] at hrun
          have hstep1 :
              (ignoreWitnessTM M).runFrom A (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
              (ignoreWitnessTM M).runFrom A (2 * t + 1) (ignoreWitnessDbl M onE)
                { cfg' with input := [] } := by
            simp [OracleTM.runFrom, htr_dbl, stepInstr, hy, hxin]
          rw [hstep1]
          exact (ignoreWitnessTM M).runFrom_mono A (by omega) _ _
            (ih onE cfg { cfg' with input := [] } b (Or.inr ⟨hxin, rfl⟩) hwL hwR hregs hq hrun)
        | cons bit rest =>
          have hstep1 :
              (ignoreWitnessTM M).runFrom A (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
              (ignoreWitnessTM M).runFrom A (2 * t + 1) (ignoreWitnessOdd M st)
                { cfg' with input := bit :: encodePair rest [] } := by
            simp [OracleTM.runFrom, htr_dbl, stepInstr, hy, hxin]
          rw [hstep1]
          cases bit with
          | false =>
            simp only [stepInstr, hxin] at hrun
            have hstep2 :
                (ignoreWitnessTM M).runFrom A (2 * t + 1) (ignoreWitnessOdd M st)
                  { cfg' with input := false :: encodePair rest [] } =
                (ignoreWitnessTM M).runFrom A (2 * t) (ignoreWitnessDbl M onF)
                  { cfg' with input := encodePair rest [] } := by
              simp [OracleTM.runFrom, htr_odd, stepInstr]
            rw [hstep2]
            exact ih onF { cfg with input := rest } { cfg' with input := encodePair rest [] } b
              (Or.inl rfl) hwL hwR hregs hq hrun
          | true =>
            simp only [stepInstr, hxin] at hrun
            have hstep2 :
                (ignoreWitnessTM M).runFrom A (2 * t + 1) (ignoreWitnessOdd M st)
                  { cfg' with input := true :: encodePair rest [] } =
                (ignoreWitnessTM M).runFrom A (2 * t) (ignoreWitnessDbl M onT)
                  { cfg' with input := encodePair rest [] } := by
              simp [OracleTM.runFrom, htr_odd, stepInstr]
            rw [hstep2]
            exact ih onT { cfg with input := rest } { cfg' with input := encodePair rest [] } b
              (Or.inl rfl) hwL hwR hregs hq hrun
      · simp only [stepInstr, hx] at hrun
        have hstep1 :
            (ignoreWitnessTM M).runFrom A (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
            (ignoreWitnessTM M).runFrom A (2 * t + 1) (ignoreWitnessDbl M onE) cfg' := by
          simp [OracleTM.runFrom, htr_dbl, stepInstr, hy]
        rw [hstep1]
        exact (ignoreWitnessTM M).runFrom_mono A (by omega) _ _
          (ih onE cfg cfg' b (Or.inr ⟨hx, hy⟩) hwL hwR hregs hq hrun)
    · have hni : ∀ a b c, M.trans st ≠ .readInput a b c := by
        intro a b c h; exact hri ⟨a, b, c, h⟩
      have htr_map : (ignoreWitnessTM M).trans (ignoreWitnessDbl M st) =
          (M.trans st).mapState (ignoreWitnessDbl M) := by
        rw [htr_dbl]
        generalize htr : M.trans st = instr
        rw [htr] at hni
        cases instr with
        | readInput a b c => exact absurd rfl (hni a b c)
        | accept | reject | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
        | decReg _ _ _ | pushQuery _ _ | clearQuery _ | queryOracle _ _ => rfl
      obtain ⟨hrel, hin_pres⟩ := stepInstr_nonReadInput A (M.trans st) cfg cfg' hni hwL hwR hregs hq
      have hmap : stepInstr A ((M.trans st).mapState (ignoreWitnessDbl M)) cfg' =
          (stepInstr A (M.trans st) cfg).map id
            (fun p => (ignoreWitnessDbl M p.1, { p.2 with input := cfg'.input })) := by
        rw [stepInstr_mapState, hrel]
        cases stepInstr A (M.trans st) cfg <;> rfl
      have hstep_full :
          stepInstr A ((ignoreWitnessTM M).trans (ignoreWitnessDbl M st))
            (cfg' : TapeConfig (ignoreWitnessTM M).numRegs) =
          (stepInstr A (M.trans st) cfg).map id
            (fun p => (ignoreWitnessDbl M p.1,
              ({ p.2 with input := cfg'.input } : TapeConfig (ignoreWitnessTM M).numRegs))) :=
        (congrArg (fun i => stepInstr A i cfg') htr_map).trans hmap
      have ht2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [ht2]
      refine (OracleTM.runFrom_succ (ignoreWitnessTM M) A (2 * t + 1)
        (ignoreWitnessDbl M st) cfg').trans ?_
      rw [hstep_full]
      cases hst : stepInstr A (M.trans st) cfg with
      | inl res => simpa [hst] using hrun
      | inr nxt =>
        simp only [hst, Sum.map_inr] at hrun ⊢
        have hin : nxt.2.input = cfg.input := hin_pres nxt.1 nxt.2 hst
        exact (ignoreWitnessTM M).runFrom_mono A (by omega) _ _
          (ih nxt.1 nxt.2 { nxt.2 with input := cfg'.input } b
            (hin.symm ▸ hsim) rfl rfl rfl rfl hrun)

/-- For every oracle `A`, `P^A ⊆ NP^A`. -/
theorem P_O_subset_NP_O (A : Oracle) : P_O A ⊆ NP_O A := by
  rintro L ⟨M, p, hM⟩
  refine ⟨ignoreWitnessTM M, Polynomial.C 2 * p, 0, fun x => ?_⟩
  have hsim : (ignoreWitnessTM M).run A ((Polynomial.C 2 * p).eval x.length) (encodePair x []) =
      some (L x) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact ignoreWitnessTM_runFrom M A (p.eval x.length) M.start
      (initTape M.numRegs x) (initTape M.numRegs (encodePair x [])) (L x)
      (Or.inl rfl) rfl rfl rfl rfl (hM x)
  constructor
  · intro hL
    refine ⟨[], by simp, ?_⟩
    simpa [hL] using hsim
  · rintro ⟨w, hw, hacc⟩
    have hw0 : w = [] := by
      have : w.length = 0 := by simpa using hw
      exact List.eq_nil_of_length_eq_zero this
    subst hw0
    rw [hsim] at hacc
    exact Option.some.inj hacc

/-! ## Section 5: Composable Machine Blocks and Polynomial Evaluation -/

/-- A composable finite-state subroutine with `size` internal states (`0 .. size - 1`)
and a single distinguished exit state `Fin.last size`. -/
structure Block (r : ℕ) where
  size : ℕ
  body : Fin size → Instr (size + 1) r

namespace Block

/-- Exact multi-step execution relation within a `Block r`. -/
inductive Steps {r : ℕ} (A : Oracle) (B : Block r) :
    ℕ → Fin (B.size + 1) → TapeConfig r → Fin (B.size + 1) → TapeConfig r → Prop
  | zero (st : Fin (B.size + 1)) (cfg : TapeConfig r) :
      Steps A B 0 st cfg st cfg
  | step {n : ℕ} {st st₁ st₂ : Fin (B.size + 1)} {cfg cfg₁ cfg₂ : TapeConfig r}
      (hlt : st.val < B.size)
      (hstep : stepInstr A (B.body ⟨st.val, hlt⟩) cfg = Sum.inr (st₁, cfg₁))
      (hrest : Steps A B n st₁ cfg₁ st₂ cfg₂) :
      Steps A B (n + 1) st cfg st₂ cfg₂

/-- Convenience constructor for `Steps.step` that infers the state `st : Fin B.size` directly
from `hstep` without requiring a separate bounds proof. -/
theorem Steps.step' {r : ℕ} {A : Oracle} {B : Block r} {n : ℕ}
    (st : Fin B.size) {st₁ st₂ : Fin (B.size + 1)} {cfg cfg₁ cfg₂ : TapeConfig r}
    (hstep : stepInstr A (B.body st) cfg = Sum.inr (st₁, cfg₁))
    (hrest : Steps A B n st₁ cfg₁ st₂ cfg₂) :
    Steps A B (n + 1) ⟨st.val, Nat.lt_succ_of_lt st.isLt⟩ cfg st₂ cfg₂ :=
  Steps.step st.isLt hstep hrest

/-- Transitivity of `Block.Steps`. -/
theorem Steps.trans {r : ℕ} {A : Oracle} {B : Block r} {n₁ n₂ : ℕ}
    {st₀ st₁ st₂ : Fin (B.size + 1)} {cfg₀ cfg₁ cfg₂ : TapeConfig r}
    (h₁ : Steps A B n₁ st₀ cfg₀ st₁ cfg₁) (h₂ : Steps A B n₂ st₁ cfg₁ st₂ cfg₂) :
    Steps A B (n₁ + n₂) st₀ cfg₀ st₂ cfg₂ := by
  induction h₁ with
  | zero => simpa using h₂
  | step hlt hstep _ ih =>
    rw [Nat.add_right_comm]
    exact Steps.step hlt hstep (ih h₂)

/-- Complete execution of a `Block r` from entry state `0` to exit state `Fin.last B.size`
in exactly `n` steps. -/
def Exec {r : ℕ} (A : Oracle) (B : Block r) (cfg₁ : TapeConfig r) (n : ℕ)
    (cfg₂ : TapeConfig r) : Prop :=
  Steps A B n ⟨0, Nat.zero_lt_succ B.size⟩ cfg₁ (Fin.last B.size) cfg₂

/-- Empty no-op block (`0` states, `0` steps). -/
def nop (r : ℕ) : Block r where
  size := 0
  body := fun i => Fin.elim0 i

theorem exec_nop {r : ℕ} (A : Oracle) (cfg : TapeConfig r) :
    Exec A (nop r) cfg 0 cfg :=
  Steps.zero _ _

/-- Sequential composition of two blocks `B₁` and `B₂`. -/
def seq {r : ℕ} (B₁ B₂ : Block r) : Block r where
  size := B₁.size + B₂.size
  body := fun st =>
    if h : st.val < B₁.size then
      (B₁.body ⟨st.val, h⟩).mapState (fun j => ⟨j.val, by omega⟩)
    else
      (B₂.body ⟨st.val - B₁.size, by omega⟩).mapState (fun j => ⟨B₁.size + j.val, by omega⟩)

theorem steps_seq_left {r : ℕ} {A : Oracle} (B₁ B₂ : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B₁.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps A B₁ n st₁ cfg₁ st₂ cfg₂) :
    Steps A (B₁.seq B₂) n ⟨st₁.val, by dsimp [seq]; omega⟩ cfg₁
      ⟨st₂.val, by dsimp [seq]; omega⟩ cfg₂ := by
  induction h with
  | zero st cfg => exact Steps.zero _ _
  | @step m st st' st'' cfg cfg' cfg'' hlt hstep _ ih =>
    have hlt' : st.val < (B₁.seq B₂).size := by dsimp [seq]; omega
    refine Steps.step hlt' ?_ ih
    simp only [seq, hlt, ↓reduceDIte, stepInstr_mapState, hstep, Sum.map_inr]

theorem steps_seq_right {r : ℕ} {A : Oracle} (B₁ B₂ : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B₂.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps A B₂ n st₁ cfg₁ st₂ cfg₂) :
    Steps A (B₁.seq B₂) n ⟨B₁.size + st₁.val, by dsimp [seq]; omega⟩ cfg₁
      ⟨B₁.size + st₂.val, by dsimp [seq]; omega⟩ cfg₂ := by
  induction h with
  | zero st cfg => exact Steps.zero _ _
  | @step m st st' st'' cfg cfg' cfg'' hlt hstep _ ih =>
    have hlt' : B₁.size + st.val < (B₁.seq B₂).size := by dsimp [seq]; omega
    have hnot : ¬ (B₁.size + st.val < B₁.size) := by omega
    refine Steps.step hlt' ?_ ih
    have hsub : (⟨B₁.size + st.val - B₁.size, by omega⟩ : Fin B₂.size) = ⟨st.val, hlt⟩ :=
      Fin.ext (by dsimp only; omega)
    simp only [seq, hnot, ↓reduceDIte, hsub, stepInstr_mapState, hstep, Sum.map_inr]

/-- Sequential composition adds step counts and composes tape transformations. -/
theorem Exec.seq {r : ℕ} {A : Oracle} {B₁ B₂ : Block r} {n₁ n₂ : ℕ}
    {cfg₀ cfg₁ cfg₂ : TapeConfig r}
    (h₁ : Exec A B₁ cfg₀ n₁ cfg₁) (h₂ : Exec A B₂ cfg₁ n₂ cfg₂) :
    Exec A (B₁.seq B₂) cfg₀ (n₁ + n₂) cfg₂ := by
  have hL := steps_seq_left B₁ B₂ h₁
  have hR := steps_seq_right B₁ B₂ h₂
  have hmid : (⟨(Fin.last B₁.size).val, by dsimp [Block.seq]; omega⟩ :
      Fin ((B₁.seq B₂).size + 1)) =
      ⟨B₁.size + (0 : Fin (B₂.size + 1)).val, by dsimp [Block.seq]; omega⟩ :=
    Fin.ext (by simp [Fin.last])
  have hend : (⟨B₁.size + (Fin.last B₂.size).val, by dsimp [Block.seq]; omega⟩ :
      Fin ((B₁.seq B₂).size + 1)) = Fin.last (B₁.seq B₂).size :=
    Fin.ext (by simp [Fin.last, Block.seq])
  rw [hmid] at hL
  rw [hend] at hR
  exact hL.trans hR

/-- Convert a `Block r` into an `OracleTM` that executes `B`, then queries the oracle on the
resulting query tape and accepts iff the oracle returns `true`. -/
def toQueryOracleTM {r : ℕ} (B : Block r) : OracleTM where
  numStates := B.size + 3
  numRegs := r
  start := ⟨0, by omega⟩
  trans := fun st =>
    if h : st.val < B.size then
      (B.body ⟨st.val, h⟩).mapState (fun j => ⟨j.val, by omega⟩)
    else if st.val = B.size then
      .queryOracle ⟨B.size + 1, by omega⟩ ⟨B.size + 2, by omega⟩
    else if st.val = B.size + 1 then
      .reject
    else
      .accept

theorem toQueryOracleTM_steps {r : ℕ} {A : Oracle} (B : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps A B n st₁ cfg₁ st₂ cfg₂) (fuel : ℕ) :
    B.toQueryOracleTM.runFrom A (n + fuel) ⟨st₁.val, by dsimp [toQueryOracleTM]; omega⟩ cfg₁ =
      B.toQueryOracleTM.runFrom A fuel ⟨st₂.val, by dsimp [toQueryOracleTM]; omega⟩ cfg₂ := by
  induction h with
  | zero => simp
  | @step m st st' st'' cfg cfg' cfg'' hlt hstep _ ih =>
    rw [Nat.add_right_comm]
    simp only [OracleTM.runFrom, toQueryOracleTM, hlt, ↓reduceDIte, stepInstr_mapState, hstep,
      Sum.map_inr]
    exact ih

/-- If `B` transforms `initTape r x` into `cfg` in `t` steps, then `B.toQueryOracleTM` outputs
`some (A cfg.query)` within any budget `fuel ≥ t + 2`. -/
theorem toQueryOracleTM_run {r : ℕ} {A : Oracle} (B : Block r) {x : List Bool} {t : ℕ}
    {cfg : TapeConfig r} (h : Exec A B (initTape r x) t cfg) {fuel : ℕ} (hfuel : t + 2 ≤ fuel) :
    B.toQueryOracleTM.run A fuel x = some (A cfg.query) := by
  apply B.toQueryOracleTM.run_mono A hfuel
  unfold OracleTM.run
  have h1 := toQueryOracleTM_steps B h 2
  have hstart : (⟨0, by dsimp [toQueryOracleTM]; omega⟩ : Fin B.toQueryOracleTM.numStates) =
      B.toQueryOracleTM.start := rfl
  rw [hstart] at h1
  change B.toQueryOracleTM.runFrom A (t + 2) B.toQueryOracleTM.start (initTape r x) = _
  rw [h1]
  cases hA : A cfg.query <;>
    simp [OracleTM.runFrom, toQueryOracleTM, Fin.last, stepInstr, hA]

/-- Single-state block that pushes bit `b` onto the query tape in `1` step. -/
def pushQuery (r : ℕ) (b : Bool) : Block r where
  size := 1
  body := fun _ => .pushQuery b (Fin.last 1)

@[simp] theorem pushQuery_size (r : ℕ) (b : Bool) : (pushQuery r b).size = 1 := rfl

theorem exec_pushQuery {r : ℕ} (A : Oracle) (b : Bool) (cfg : TapeConfig r) :
    Exec A (pushQuery r b) cfg 1 { cfg with query := cfg.query ++ [b] } :=
  Steps.step (by simp) rfl (Steps.zero _ _)

/-- Single-state block that increments register `reg` in `1` step. -/
def incReg {r : ℕ} (reg : Fin r) : Block r where
  size := 1
  body := fun _ => .incReg reg (Fin.last 1)

@[simp] theorem incReg_size {r : ℕ} (reg : Fin r) : (incReg reg).size = 1 := rfl

theorem exec_incReg {r : ℕ} (A : Oracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec A (incReg reg) cfg 1
      { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 1) } :=
  Steps.step (by simp) rfl (Steps.zero _ _)

/-- Block that adds a fixed constant `c` to register `reg` in `c` steps. -/
def addConst {r : ℕ} (reg : Fin r) : ℕ → Block r
  | 0 => nop r
  | c + 1 => (incReg reg).seq (addConst reg c)

theorem exec_addConst {r : ℕ} (A : Oracle) (reg : Fin r) (c : ℕ) (cfg : TapeConfig r) :
    Exec A (addConst reg c) cfg c
      { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + c) } := by
  induction c generalizing cfg with
  | zero =>
    have hcfg : { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 0) } = cfg := by
      cases cfg; simp
    rw [hcfg]
    exact exec_nop A cfg
  | succ c ih =>
    have h1 := exec_incReg A reg cfg
    have h2 := ih { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 1) }
    have hcomp := h1.seq h2
    have hupd : Function.update (Function.update cfg.regs reg (cfg.regs reg + 1)) reg
        (Function.update cfg.regs reg (cfg.regs reg + 1) reg + c) =
        Function.update cfg.regs reg (cfg.regs reg + (c + 1)) := by
      funext i
      by_cases hi : i = reg
      · subst hi; simp; omega
      · simp [hi]
    rw [Nat.add_comm 1 c] at hcomp
    dsimp only at hcomp
    rw [hupd] at hcomp
    exact hcomp

/-- Block that pushes `k` copies of `true` followed by `false` onto the query tape in `k + 1`
steps. -/
def pushConstUnary (r : ℕ) : ℕ → Block r
  | 0 => pushQuery r false
  | k + 1 => (pushQuery r true).seq (pushConstUnary r k)

theorem exec_pushConstUnary {r : ℕ} (A : Oracle) (k : ℕ) (cfg : TapeConfig r) :
    Exec A (pushConstUnary r k) cfg (k + 1)
      { cfg with query := cfg.query ++ List.replicate k true ++ [false] } := by
  induction k generalizing cfg with
  | zero => simpa [pushConstUnary] using exec_pushQuery A false cfg
  | succ k ih =>
    have h1 := exec_pushQuery A true cfg
    have h2 := ih { cfg with query := cfg.query ++ [true] }
    have hcomp := h1.seq h2
    have hq : cfg.query ++ [true] ++ List.replicate k true ++ [false] =
        cfg.query ++ List.replicate (k + 1) true ++ [false] := by
      simp [List.replicate_succ, List.append_assoc]
    have ht : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [ht] at hcomp
    dsimp only at hcomp
    rw [hq] at hcomp
    exact hcomp

/-- 2-state block that drains register `reg`, pushing `cfg.regs reg` copies of `true` onto
the query tape in `2 * cfg.regs reg + 1` steps. -/
def pushUnary {r : ℕ} (reg : Fin r) : Block r where
  size := 2
  body := fun st =>
    match st.val with
    | 0 => .decReg reg (Fin.last 2) ⟨1, by decide⟩
    | _ => .pushQuery true ⟨0, by decide⟩

@[simp] theorem pushUnary_size {r : ℕ} (reg : Fin r) : (pushUnary reg).size = 2 := rfl

theorem exec_pushUnary {r : ℕ} (A : Oracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec A (pushUnary reg) cfg (2 * cfg.regs reg + 1)
      { cfg with
        regs := Function.update cfg.regs reg 0
        query := cfg.query ++ List.replicate (cfg.regs reg) true } := by
  generalize hk : cfg.regs reg = k
  induction k generalizing cfg with
  | zero =>
    have hcfg : { cfg with
        regs := Function.update cfg.regs reg 0
        query := cfg.query ++ List.replicate 0 true } = cfg := by
      cases cfg
      dsimp only at hk
      simp only [List.replicate_zero, List.append_nil, TapeConfig.mk.injEq, true_and, and_true]
      funext i
      by_cases hi : i = reg
      · subst hi; simp [hk]
      · simp [hi]
    rw [hcfg]
    have hstep : stepInstr A ((pushUnary reg).body ⟨0, by simp⟩) cfg =
        Sum.inr (Fin.last 2, cfg) := by
      simp [pushUnary, stepInstr, hk]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ k ih =>
    have hstep1 : stepInstr A ((pushUnary reg).body ⟨0, by simp⟩) cfg =
        Sum.inr (⟨1, by simp⟩, { cfg with regs := Function.update cfg.regs reg k }) := by
      simp [pushUnary, stepInstr, hk]
    let cfg1 : TapeConfig r := { cfg with regs := Function.update cfg.regs reg k }
    have hstep2 : stepInstr A ((pushUnary reg).body ⟨1, by simp⟩) cfg1 =
        Sum.inr (⟨0, by simp⟩, { cfg1 with query := cfg1.query ++ [true] }) := by
      simp [pushUnary, stepInstr]
    let cfg2 : TapeConfig r := { cfg1 with query := cfg1.query ++ [true] }
    have hrest := ih cfg2 (by simp [cfg2, cfg1])
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 hrest)
    have hupd : Function.update cfg2.regs reg 0 = Function.update cfg.regs reg 0 := by
      funext i
      by_cases hi : i = reg
      · subst hi; simp [cfg2, cfg1]
      · simp [cfg2, cfg1, hi]
    have hq : cfg2.query ++ List.replicate k true =
        cfg.query ++ List.replicate (k + 1) true := by
      simp [cfg2, cfg1, List.replicate_succ, List.append_assoc]
    have ht : 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 := by omega
    rw [ht] at hcomb
    dsimp only [cfg2, cfg1] at hcomb hupd hq ⊢
    rw [hupd, hq] at hcomb
    exact hcomb

/-- 7-state block that consumes `cfg.input`, appends
`(cfg.input.flatMap fun b => [true, b]) ++ [false]` to `cfg.query`, and adds `cfg.input.length`
to register `reg`, in `4 * cfg.input.length + 2` steps. -/
def scanInput {r : ℕ} (reg : Fin r) : Block r where
  size := 7
  body := fun st =>
    match st.val with
    | 0 => .readInput ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨6, by decide⟩
    | 1 => .pushQuery true ⟨3, by decide⟩
    | 2 => .pushQuery true ⟨4, by decide⟩
    | 3 => .pushQuery false ⟨5, by decide⟩
    | 4 => .pushQuery true ⟨5, by decide⟩
    | 5 => .incReg reg ⟨0, by decide⟩
    | _ => .pushQuery false (Fin.last 7)

@[simp] theorem scanInput_size {r : ℕ} (reg : Fin r) : (scanInput reg).size = 7 := rfl

theorem exec_scanInput {r : ℕ} (A : Oracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec A (scanInput reg) cfg (4 * cfg.input.length + 2)
      { cfg with
        input := []
        regs := Function.update cfg.regs reg (cfg.regs reg + cfg.input.length)
        query := cfg.query ++ (cfg.input.flatMap fun b => [true, b]) ++ [false] } := by
  generalize hx : cfg.input = x
  induction x generalizing cfg with
  | nil =>
    have hstep1 : stepInstr A ((scanInput reg).body ⟨0, by simp⟩) cfg =
        Sum.inr (⟨6, by simp⟩, cfg) := by
      simp [scanInput, stepInstr, hx]
    have hstep2 : stepInstr A ((scanInput reg).body ⟨6, by simp⟩) cfg =
        Sum.inr (Fin.last 7, { cfg with query := cfg.query ++ [false] }) := by
      simp [scanInput, stepInstr]
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 (Steps.zero _ _))
    have hcfg : { cfg with
        input := ([] : List Bool)
        regs := Function.update cfg.regs reg (cfg.regs reg + ([] : List Bool).length)
        query := cfg.query ++ (([] : List Bool).flatMap fun b => [true, b]) ++ [false] } =
        { cfg with query := cfg.query ++ [false] } := by
      cases cfg; simp_all
    rw [hcfg]
    exact hcomb
  | cons b rest ih =>
    cases b with
    | false =>
      have hstep1 : stepInstr A ((scanInput reg).body ⟨0, by simp⟩) cfg =
          Sum.inr (⟨1, by simp⟩, { cfg with input := rest }) := by
        simp [scanInput, stepInstr, hx]
      let c1 : TapeConfig r := { cfg with input := rest }
      have hstep2 : stepInstr A ((scanInput reg).body ⟨1, by simp⟩) c1 =
          Sum.inr (⟨3, by simp⟩, { c1 with query := c1.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c2 : TapeConfig r := { c1 with query := c1.query ++ [true] }
      have hstep3 : stepInstr A ((scanInput reg).body ⟨3, by simp⟩) c2 =
          Sum.inr (⟨5, by simp⟩, { c2 with query := c2.query ++ [false] }) := by
        simp [scanInput, stepInstr]
      let c3 : TapeConfig r := { c2 with query := c2.query ++ [false] }
      have hstep4 : stepInstr A ((scanInput reg).body ⟨5, by simp⟩) c3 =
          Sum.inr (⟨0, by simp⟩,
            { c3 with regs := Function.update c3.regs reg (c3.regs reg + 1) }) := by
        simp [scanInput, stepInstr]
      let c4 : TapeConfig r := { c3 with regs := Function.update c3.regs reg (c3.regs reg + 1) }
      have hrest := ih c4 rfl
      have hcomb := Steps.step' _ hstep1
        (Steps.step' _ hstep2
          (Steps.step' _ hstep3
            (Steps.step' _ hstep4 hrest)))
      have hupd : Function.update c4.regs reg (c4.regs reg + rest.length) =
          Function.update cfg.regs reg (cfg.regs reg + (false :: rest).length) := by
        funext i
        by_cases hi : i = reg
        · subst hi; simp [c4, c3, c2, c1]; omega
        · simp [c4, c3, c2, c1, hi]
      have hq : c4.query ++ (rest.flatMap fun b => [true, b]) ++ [false] =
          cfg.query ++ ((false :: rest).flatMap fun b => [true, b]) ++ [false] := by
        simp [c4, c3, c2, c1, List.append_assoc]
      have ht : 4 * rest.length + 2 + 1 + 1 + 1 + 1 = 4 * (false :: rest).length + 2 := by
        simp; omega
      rw [ht] at hcomb
      dsimp only [c4, c3, c2, c1] at hcomb hupd hq ⊢
      rw [hupd, hq] at hcomb
      exact hcomb
    | true =>
      have hstep1 : stepInstr A ((scanInput reg).body ⟨0, by simp⟩) cfg =
          Sum.inr (⟨2, by simp⟩, { cfg with input := rest }) := by
        simp [scanInput, stepInstr, hx]
      let c1 : TapeConfig r := { cfg with input := rest }
      have hstep2 : stepInstr A ((scanInput reg).body ⟨2, by simp⟩) c1 =
          Sum.inr (⟨4, by simp⟩, { c1 with query := c1.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c2 : TapeConfig r := { c1 with query := c1.query ++ [true] }
      have hstep3 : stepInstr A ((scanInput reg).body ⟨4, by simp⟩) c2 =
          Sum.inr (⟨5, by simp⟩, { c2 with query := c2.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c3 : TapeConfig r := { c2 with query := c2.query ++ [true] }
      have hstep4 : stepInstr A ((scanInput reg).body ⟨5, by simp⟩) c3 =
          Sum.inr (⟨0, by simp⟩,
            { c3 with regs := Function.update c3.regs reg (c3.regs reg + 1) }) := by
        simp [scanInput, stepInstr]
      let c4 : TapeConfig r := { c3 with regs := Function.update c3.regs reg (c3.regs reg + 1) }
      have hrest := ih c4 rfl
      have hcomb := Steps.step' _ hstep1
        (Steps.step' _ hstep2
          (Steps.step' _ hstep3
            (Steps.step' _ hstep4 hrest)))
      have hupd : Function.update c4.regs reg (c4.regs reg + rest.length) =
          Function.update cfg.regs reg (cfg.regs reg + (true :: rest).length) := by
        funext i
        by_cases hi : i = reg
        · subst hi; simp [c4, c3, c2, c1]; omega
        · simp [c4, c3, c2, c1, hi]
      have hq : c4.query ++ (rest.flatMap fun b => [true, b]) ++ [false] =
          cfg.query ++ ((true :: rest).flatMap fun b => [true, b]) ++ [false] := by
        simp [c4, c3, c2, c1, List.append_assoc]
      have ht : 4 * rest.length + 2 + 1 + 1 + 1 + 1 = 4 * (true :: rest).length + 2 := by
        simp; omega
      rw [ht] at hcomb
      dsimp only [c4, c3, c2, c1] at hcomb hupd hq ⊢
      rw [hupd, hq] at hcomb
      exact hcomb

/-- Fixed 4-register assignment for Horner polynomial evaluation:
`rN = 0` holds `n = |x|`, `rAcc = 1` holds the accumulator, `rTmp = 2` and `rNCopy = 3` are
scratch registers (invariant `0` at entry/exit). -/
abbrev rN : Fin 4 := 0
abbrev rAcc : Fin 4 := 1
abbrev rTmp : Fin 4 := 2
abbrev rNCopy : Fin 4 := 3

/-- Helper register vector `![n, acc, tmp, nCopy]` for `Fin 4 → ℕ`. -/
def regs4 (n acc tmp nCopy : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => n
  | ⟨1, _⟩ => acc
  | ⟨2, _⟩ => tmp
  | ⟨3, _⟩ => nCopy

@[simp] theorem regs4_0 (n a t c : ℕ) : regs4 n a t c 0 = n := rfl
@[simp] theorem regs4_1 (n a t c : ℕ) : regs4 n a t c 1 = a := rfl
@[simp] theorem regs4_2 (n a t c : ℕ) : regs4 n a t c 2 = t := rfl
@[simp] theorem regs4_3 (n a t c : ℕ) : regs4 n a t c 3 = c := rfl

theorem update_regs4_rN (n a t c n' : ℕ) :
    Function.update (regs4 n a t c) rN n' = regs4 n' a t c := by
  funext ⟨i, hi⟩; interval_cases i <;> rfl

theorem update_regs4_rAcc (n a t c a' : ℕ) :
    Function.update (regs4 n a t c) rAcc a' = regs4 n a' t c := by
  funext ⟨i, hi⟩; interval_cases i <;> rfl

theorem update_regs4_rTmp (n a t c t' : ℕ) :
    Function.update (regs4 n a t c) rTmp t' = regs4 n a t' c := by
  funext ⟨i, hi⟩; interval_cases i <;> rfl

theorem update_regs4_rNCopy (n a t c c' : ℕ) :
    Function.update (regs4 n a t c) rNCopy c' = regs4 n a t c' := by
  funext ⟨i, hi⟩; interval_cases i <;> rfl

/-- 8-state block that multiplies `rAcc` by `rN` (preserving `rN`, with scratch registers
`rTmp = rNCopy = 0`), in exactly `acc * (5 * n + 5) + 2` steps. -/
def mulAccByN : Block 4 where
  size := 8
  body := fun st =>
    match st.val with
    | 0 => .decReg rAcc ⟨2, by decide⟩ ⟨1, by decide⟩
    | 1 => .incReg rTmp ⟨0, by decide⟩
    | 2 => .decReg rTmp (Fin.last 8) ⟨3, by decide⟩
    | 3 => .decReg rN ⟨6, by decide⟩ ⟨4, by decide⟩
    | 4 => .incReg rNCopy ⟨5, by decide⟩
    | 5 => .incReg rAcc ⟨3, by decide⟩
    | 6 => .decReg rNCopy ⟨2, by decide⟩ ⟨7, by decide⟩
    | _ => .incReg rN ⟨6, by decide⟩

theorem mulAccByN_loop1 (A : Oracle) (cfg : TapeConfig 4) (n a t : ℕ)
    (hregs : cfg.regs = regs4 n a t 0) :
    Steps A mulAccByN (2 * a + 1) ⟨0, by decide⟩ cfg
      ⟨2, by decide⟩ { cfg with regs := regs4 n 0 (t + a) 0 } := by
  induction a generalizing cfg t with
  | zero =>
    have hstep : stepInstr A (mulAccByN.body ⟨0, by decide⟩) cfg =
        Sum.inr (⟨2, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 n 0 (t + 0) 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ a ih =>
    have hstep1 : stepInstr A (mulAccByN.body ⟨0, by decide⟩) cfg =
        Sum.inr (⟨1, by decide⟩, { cfg with regs := regs4 n a t 0 }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rAcc]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t 0 }
    have hstep2 : stepInstr A (mulAccByN.body ⟨1, by decide⟩) c1 =
        Sum.inr (⟨0, by decide⟩, { c1 with regs := regs4 n a (t + 1) 0 }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rTmp]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n a (t + 1) 0 }
    have hrest := ih c2 (t + 1) rfl
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 hrest)
    have ht : 2 * a + 1 + 1 + 1 = 2 * (a + 1) + 1 := by omega
    have ha : t + 1 + a = t + (a + 1) := by omega
    rw [ht] at hcomb
    simpa [c2, c1, ha] using hcomb

theorem mulAccByN_loop2a (A : Oracle) (cfg : TapeConfig 4) (n a t c : ℕ)
    (hregs : cfg.regs = regs4 n a t c) :
    Steps A mulAccByN (3 * n + 1) ⟨3, by decide⟩ cfg
      ⟨6, by decide⟩ { cfg with regs := regs4 0 (a + n) t (c + n) } := by
  induction n generalizing cfg a c with
  | zero =>
    have hstep : stepInstr A (mulAccByN.body ⟨3, by decide⟩) cfg =
        Sum.inr (⟨6, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 0 (a + 0) t (c + 0) } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ n ih =>
    have hstep1 : stepInstr A (mulAccByN.body ⟨3, by decide⟩) cfg =
        Sum.inr (⟨4, by decide⟩, { cfg with regs := regs4 n a t c }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rN]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t c }
    have hstep2 : stepInstr A (mulAccByN.body ⟨4, by decide⟩) c1 =
        Sum.inr (⟨5, by decide⟩, { c1 with regs := regs4 n a t (c + 1) }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rNCopy]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n a t (c + 1) }
    have hstep3 : stepInstr A (mulAccByN.body ⟨5, by decide⟩) c2 =
        Sum.inr (⟨3, by decide⟩, { c2 with regs := regs4 n (a + 1) t (c + 1) }) := by
      simp [mulAccByN, stepInstr, c2, update_regs4_rAcc]
    let c3 : TapeConfig 4 := { c2 with regs := regs4 n (a + 1) t (c + 1) }
    have hrest := ih c3 (a + 1) (c + 1) rfl
    have hcomb := Steps.step' _ hstep1
      (Steps.step' _ hstep2 (Steps.step' _ hstep3 hrest))
    have ht : 3 * n + 1 + 1 + 1 + 1 = 3 * (n + 1) + 1 := by omega
    have ha : a + 1 + n = a + (n + 1) := by omega
    have hc : c + 1 + n = c + (n + 1) := by omega
    rw [ht] at hcomb
    simpa [c3, c2, c1, ha, hc] using hcomb

theorem mulAccByN_loop2b (A : Oracle) (cfg : TapeConfig 4) (n a t c : ℕ)
    (hregs : cfg.regs = regs4 n a t c) :
    Steps A mulAccByN (2 * c + 1) ⟨6, by decide⟩ cfg
      ⟨2, by decide⟩ { cfg with regs := regs4 (n + c) a t 0 } := by
  induction c generalizing cfg n with
  | zero =>
    have hstep : stepInstr A (mulAccByN.body ⟨6, by decide⟩) cfg =
        Sum.inr (⟨2, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 (n + 0) a t 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ c ih =>
    have hstep1 : stepInstr A (mulAccByN.body ⟨6, by decide⟩) cfg =
        Sum.inr (⟨7, by decide⟩, { cfg with regs := regs4 n a t c }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rNCopy]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t c }
    have hstep2 : stepInstr A (mulAccByN.body ⟨7, by decide⟩) c1 =
        Sum.inr (⟨6, by decide⟩, { c1 with regs := regs4 (n + 1) a t c }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rN]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 (n + 1) a t c }
    have hrest := ih c2 (n + 1) rfl
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 hrest)
    have ht : 2 * c + 1 + 1 + 1 = 2 * (c + 1) + 1 := by omega
    have hn : n + 1 + c = n + (c + 1) := by omega
    rw [ht] at hcomb
    simpa [c2, c1, hn] using hcomb

theorem mulAccByN_loop2 (A : Oracle) (cfg : TapeConfig 4) (n a t : ℕ)
    (hregs : cfg.regs = regs4 n a t 0) :
    Steps A mulAccByN (t * (5 * n + 3) + 1) ⟨2, by decide⟩ cfg
      (Fin.last 8) { cfg with regs := regs4 n (a + t * n) 0 0 } := by
  induction t generalizing cfg a with
  | zero =>
    have hstep : stepInstr A (mulAccByN.body ⟨2, by decide⟩) cfg =
        Sum.inr (Fin.last 8, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 n (a + 0 * n) 0 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg, Nat.zero_mul]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ t ih =>
    have hstep1 : stepInstr A (mulAccByN.body ⟨2, by decide⟩) cfg =
        Sum.inr (⟨3, by decide⟩, { cfg with regs := regs4 n a t 0 }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rTmp]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t 0 }
    have h2a := mulAccByN_loop2a A c1 n a t 0 rfl
    let c2 : TapeConfig 4 := { c1 with regs := regs4 0 (a + n) t (0 + n) }
    have h2b := mulAccByN_loop2b A c2 0 (a + n) t (0 + n) rfl
    let c3 : TapeConfig 4 := { c2 with regs := regs4 (0 + (0 + n)) (a + n) t 0 }
    have hrest := ih c3 (a + n) (by simp [c3])
    have h12 := Steps.step' _ hstep1 (h2a.trans (h2b.trans hrest))
    have ht : 3 * n + 1 + (2 * (0 + n) + 1 + (t * (5 * n + 3) + 1)) + 1 =
        (t + 1) * (5 * n + 3) + 1 := by ring
    have ha : a + n + t * n = a + (t + 1) * n := by ring
    rw [ht] at h12
    simpa [c3, c2, c1, ha] using h12

theorem exec_mulAccByN (A : Oracle) (cfg : TapeConfig 4) (n a : ℕ)
    (hregs : cfg.regs = regs4 n a 0 0) :
    Exec A mulAccByN cfg (a * (5 * n + 5) + 2)
      { cfg with regs := regs4 n (a * n) 0 0 } := by
  have h1 := mulAccByN_loop1 A cfg n a 0 hregs
  let c1 : TapeConfig 4 := { cfg with regs := regs4 n 0 (0 + a) 0 }
  have h2 := mulAccByN_loop2 A c1 n 0 (0 + a) rfl
  have hcomb := h1.trans h2
  have ht : 2 * a + 1 + ((0 + a) * (5 * n + 3) + 1) = a * (5 * n + 5) + 2 := by ring
  rw [ht] at hcomb
  have hzero : 0 + (0 + a) * n = a * n := by ring
  dsimp only [c1] at hcomb
  rw [hzero] at hcomb
  exact hcomb

/-- Polynomial value represented by a low-to-high list of coefficients (Horner form). -/
noncomputable def evalPolyVal : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * evalPolyVal cs

/-- Exact step-count polynomial of `evalCoeffs cs`. -/
noncomputable def evalPolySteps : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs =>
    evalPolySteps cs + evalPolyVal cs * (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) +
      Polynomial.C (2 + c)

/-- Block evaluating `evalPolyVal cs` at `n` (stored in `rN`) into `rAcc`, using Horner's rule. -/
def evalCoeffs : List ℕ → Block 4
  | [] => nop 4
  | c :: cs => ((evalCoeffs cs).seq mulAccByN).seq (addConst rAcc c)

theorem exec_evalCoeffs (A : Oracle) (cs : List ℕ) (cfg : TapeConfig 4) (n : ℕ)
    (hregs : cfg.regs = regs4 n 0 0 0) :
    Exec A (evalCoeffs cs) cfg ((evalPolySteps cs).eval n)
      { cfg with regs := regs4 n ((evalPolyVal cs).eval n) 0 0 } := by
  induction cs generalizing cfg with
  | nil =>
    have hcfg : { cfg with regs := regs4 n 0 0 0 } = cfg := by cases cfg; simp_all
    simpa [evalCoeffs, evalPolySteps, evalPolyVal, hcfg] using exec_nop A cfg
  | cons c cs ih =>
    have h1 := ih cfg hregs
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n ((evalPolyVal cs).eval n) 0 0 }
    have h2 := exec_mulAccByN A c1 n ((evalPolyVal cs).eval n) rfl
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n ((evalPolyVal cs).eval n * n) 0 0 }
    have h3 := exec_addConst A rAcc c c2
    have hcomb := (h1.seq h2).seq h3
    have hupd : Function.update c2.regs rAcc (c2.regs rAcc + c) =
        regs4 n ((evalPolyVal (c :: cs)).eval n) 0 0 := by
      simp only [c2, regs4_1, update_regs4_rAcc, evalPolyVal, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      congr 1
      ring
    have ht : (evalPolySteps cs).eval n + ((evalPolyVal cs).eval n * (5 * n + 5) + 2) + c =
        (evalPolySteps (c :: cs)).eval n := by
      simp only [evalPolySteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    rw [ht] at hcomb
    dsimp only [evalCoeffs, c2, c1] at hcomb hupd ⊢
    rw [hupd] at hcomb
    exact hcomb

/-- Low-to-high list of coefficients of a polynomial `p : Polynomial ℕ`. -/
noncomputable def polyCoeffs (p : Polynomial ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i.val)

theorem evalPolyVal_ofFn_shift (p : Polynomial ℕ) (k offset : ℕ) (n : ℕ) :
    (evalPolyVal (List.ofFn fun i : Fin k => p.coeff (offset + i.val))).eval n =
      ∑ i ∈ Finset.range k, p.coeff (offset + i) * n ^ i := by
  induction k generalizing offset with
  | zero => simp [evalPolyVal]
  | succ k ih =>
    rw [List.ofFn_succ, evalPolyVal]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hshift : (fun i : Fin k => p.coeff (offset + (i.val + 1))) =
        (fun i : Fin k => p.coeff ((offset + 1) + i.val)) := by
      funext i; congr 1; omega
    rw [hshift, ih (offset + 1), Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h1 : i + (offset + 1) = offset + (i + 1) := by omega
    rw [h1, pow_succ]
    ring

theorem evalPolyVal_polyCoeffs_eval (p : Polynomial ℕ) (n : ℕ) :
    (evalPolyVal (polyCoeffs p)).eval n = p.eval n := by
  unfold polyCoeffs
  have h := evalPolyVal_ofFn_shift p (p.natDegree + 1) 0 n
  simp only [Nat.zero_add] at h
  rw [h, ← Polynomial.eval_eq_sum_range]

/-- Block evaluating `p.eval n` (for `n` in `rN`) into `rAcc`. -/
noncomputable def evalPoly (p : Polynomial ℕ) : Block 4 :=
  evalCoeffs (polyCoeffs p)

/-- Step-count polynomial for `evalPoly p`. -/
noncomputable def polyEvalSteps (p : Polynomial ℕ) : Polynomial ℕ :=
  evalPolySteps (polyCoeffs p)

theorem exec_evalPoly (A : Oracle) (p : Polynomial ℕ) (cfg : TapeConfig 4) (n : ℕ)
    (hregs : cfg.regs = regs4 n 0 0 0) :
    Exec A (evalPoly p) cfg ((polyEvalSteps p).eval n)
      { cfg with regs := regs4 n (p.eval n) 0 0 } := by
  simpa [evalPoly, polyEvalSteps, evalPolyVal_polyCoeffs_eval] using
    exec_evalCoeffs A (polyCoeffs p) cfg n hregs

end Block

/-! ## Section 6: Half 1 — Collapsing Oracle (`∃ A, P^A = NP^A`) -/

/-- Prefix-free unary-padded encoding of `(e, x, m, t)` for the stratified universal oracle.
Its length is `e + 2 * x.length + m + t + 4 > t`, ensuring non-circular recursion on length. -/
def encodeUni (e : ℕ) (x : List Bool) (m t : ℕ) : List Bool :=
  List.replicate e true ++ [false] ++
  (x.flatMap fun b => [true, b]) ++ [false] ++
  List.replicate m true ++ [false] ++
  List.replicate t true ++ [false]

/-- Decode leading `true`s terminated by `false` into `(count, rest)`. -/
def decodeUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeUnary rest with
    | none => none
    | some (k, rest') => some (k + 1, rest')

/-- Decode doubled-bit string `(x.flatMap fun b => [true, b]) ++ false :: rest` into `(x, rest)`. -/
def decodeDoubled : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
    match decodeDoubled rest with
    | none => none
    | some (xs, rest') => some (b :: xs, rest')
  | [true] => none

/-- Left-inverse decoder for `encodeUni`. -/
def decodeUni (q : List Bool) : Option (ℕ × List Bool × ℕ × ℕ) :=
  match decodeUnary q with
  | none => none
  | some (e, r1) =>
    match decodeDoubled r1 with
    | none => none
    | some (x, r2) =>
      match decodeUnary r2 with
      | none => none
      | some (m, r3) =>
        match decodeUnary r3 with
        | some (t, []) => some (e, x, m, t)
        | _ => none

theorem decodeUnary_append (k : ℕ) (rest : List Bool) :
    decodeUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeUnary, ih]

theorem decodeDoubled_append (x rest : List Bool) :
    decodeDoubled ((x.flatMap fun b => [true, b]) ++ false :: rest) = some (x, rest) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [decodeDoubled, ih]

theorem decodeUni_encodeUni (e : ℕ) (x : List Bool) (m t : ℕ) :
    decodeUni (encodeUni e x m t) = some (e, x, m, t) := by
  unfold encodeUni decodeUni
  have h1 : List.replicate e true ++ [false] ++ (x.flatMap fun b => [true, b]) ++ [false] ++
      List.replicate m true ++ [false] ++ List.replicate t true ++ [false] =
      List.replicate e true ++ false ::
        ((x.flatMap fun b => [true, b]) ++ false ::
          (List.replicate m true ++ false :: (List.replicate t true ++ false :: []))) := by
    simp [List.append_assoc]
  rw [h1]
  simp [decodeUnary_append, decodeDoubled_append]

theorem lt_length_encodeUni (e : ℕ) (x : List Bool) (m t : ℕ) :
    t < (encodeUni e x m t).length := by
  simp only [encodeUni, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- The stratified Baker–Gill–Solovay universal oracle, defined by well-founded recursion on
query length `q.length`. On a query `encodeUni e x m t`, it decides whether the machine `M_e`
accepts `(x, w)` within `t` steps for some witness `w` of length `≤ m`, using oracle queries
strictly shorter than `|q|`. -/
noncomputable def univOracle (q : List Bool) : Bool :=
  match decodeUni q with
  | none => false
  | some (e, x, m, t) =>
    match Encodable.decode (α := OracleTM) e with
    | none => false
    | some M =>
      let A_prev : Oracle := fun q' =>
        if q'.length < q.length then univOracle q' else false
      @decide (∃ w : List Bool, w.length ≤ m ∧ M.run A_prev t (encodePair x w) = some true)
        (Classical.propDecidable _)
termination_by q.length

/-- Characterization of `univOracle` on encoded universal queries: because a `t`-step run of `M`
only makes oracle queries of length `< t < |encodeUni e x m t|`, the truncated oracle `A_prev`
agrees with `univOracle` on every query made by `M`. -/
theorem univOracle_encodeUni (M : OracleTM) (x : List Bool) (m t : ℕ) :
    univOracle (encodeUni (Encodable.encode M) x m t) = true ↔
      ∃ w : List Bool, w.length ≤ m ∧ M.run univOracle t (encodePair x w) = some true := by
  rw [univOracle]
  simp only [decodeUni_encodeUni, Encodable.encodek, decide_eq_true_eq]
  have hlt : t < (encodeUni (Encodable.encode M) x m t).length :=
    lt_length_encodeUni (Encodable.encode M) x m t
  constructor <;> rintro ⟨w, hw, hrun⟩ <;> refine ⟨w, hw, ?_⟩
  · rwa [M.run_congr_lt _ univOracle t (encodePair x w) (fun q hq => by
      have : q.length < (encodeUni (Encodable.encode M) x m t).length := lt_trans hq hlt
      simp [this])] at hrun
  · rwa [M.run_congr_lt _ univOracle t (encodePair x w) (fun q hq => by
      have : q.length < (encodeUni (Encodable.encode M) x m t).length := lt_trans hq hlt
      simp [this])]

/-- Deterministic polynomial-time block that constructs `encodeUni e x (q(|x|)) (p(|x|))` on
the query tape. -/
noncomputable def uniQueryBlock (e : ℕ) (p q : Polynomial ℕ) : Block 4 :=
  (((((((Block.pushConstUnary 4 e).seq (Block.scanInput Block.rN)).seq
    (Block.evalPoly q)).seq
    (Block.pushUnary Block.rAcc)).seq
    (Block.pushQuery 4 false)).seq
    (Block.evalPoly p)).seq
    (Block.pushUnary Block.rAcc)).seq
    (Block.pushQuery 4 false)

/-- Polynomial upper bound on the runtime of `(uniQueryBlock e p q).toQueryOracleTM`. -/
noncomputable def uniQueryTimePoly (e : ℕ) (p q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (e + 1) +
  (Polynomial.C 4 * Polynomial.X + Polynomial.C 2) +
  Block.polyEvalSteps q +
  (Polynomial.C 2 * q + Polynomial.C 1) +
  Polynomial.C 1 +
  Block.polyEvalSteps p +
  (Polynomial.C 2 * p + Polynomial.C 1) +
  Polynomial.C 1 +
  Polynomial.C 2

theorem exec_uniQueryBlock (A : Oracle) (e : ℕ) (p q : Polynomial ℕ) (x : List Bool) :
    ∃ cfg : TapeConfig 4,
      cfg.query = encodeUni e x (q.eval x.length) (p.eval x.length) ∧
      Block.Exec A (uniQueryBlock e p q) (initTape 4 x)
        ((uniQueryTimePoly e p q).eval x.length - 2) cfg := by
  have hinit : (initTape 4 x).regs = Block.regs4 0 0 0 0 := by
    funext ⟨i, hi⟩; interval_cases i <;> rfl
  have h1 := Block.exec_pushConstUnary A e (initTape 4 x)
  set c1 : TapeConfig 4 :=
    { initTape 4 x with query := (initTape 4 x).query ++ List.replicate e true ++ [false] }
  have h2 := Block.exec_scanInput A Block.rN c1
  set c2 : TapeConfig 4 :=
    { c1 with
      input := []
      regs := Function.update c1.regs Block.rN (c1.regs Block.rN + c1.input.length)
      query := c1.query ++ (c1.input.flatMap fun b => [true, b]) ++ [false] }
  have hc2_regs : c2.regs = Block.regs4 x.length 0 0 0 := by
    have hc1r : c1.regs = Block.regs4 0 0 0 0 := hinit
    have hc1i : c1.input = x := rfl
    simp [c2, hc1r, hc1i, Block.update_regs4_rN]
  have h3 := Block.exec_evalPoly A q c2 x.length hc2_regs
  set c3 : TapeConfig 4 := { c2 with regs := Block.regs4 x.length (q.eval x.length) 0 0 }
  have h4 := Block.exec_pushUnary A Block.rAcc c3
  set c4 : TapeConfig 4 :=
    { c3 with
      regs := Function.update c3.regs Block.rAcc 0
      query := c3.query ++ List.replicate (c3.regs Block.rAcc) true }
  have h5 := Block.exec_pushQuery A false c4
  set c5 : TapeConfig 4 := { c4 with query := c4.query ++ [false] }
  have hc5_regs : c5.regs = Block.regs4 x.length 0 0 0 := by
    simp [c5, c4, c3, Block.update_regs4_rAcc]
  have h6 := Block.exec_evalPoly A p c5 x.length hc5_regs
  set c6 : TapeConfig 4 := { c5 with regs := Block.regs4 x.length (p.eval x.length) 0 0 }
  have h7 := Block.exec_pushUnary A Block.rAcc c6
  set c7 : TapeConfig 4 :=
    { c6 with
      regs := Function.update c6.regs Block.rAcc 0
      query := c6.query ++ List.replicate (c6.regs Block.rAcc) true }
  have h8 := Block.exec_pushQuery A false c7
  set c8 : TapeConfig 4 := { c7 with query := c7.query ++ [false] }
  have hcomb := ((((((h1.seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8
  refine ⟨c8, ?_, ?_⟩
  · simp [c8, c7, c6, c5, c4, c3, c2, c1, initTape, encodeUni, List.append_assoc]
  · have ht : e + 1 + (4 * c1.input.length + 2) + (Block.polyEvalSteps q).eval x.length +
        (2 * c3.regs Block.rAcc + 1) + 1 + (Block.polyEvalSteps p).eval x.length +
        (2 * c6.regs Block.rAcc + 1) + 1 =
        (uniQueryTimePoly e p q).eval x.length - 2 := by
      simp only [c1, c3, c6, initTape, Block.regs4_1, uniQueryTimePoly,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    rw [ht] at hcomb
    exact hcomb

/-- Every language in `NP^{univOracle}` belongs to `P^{univOracle}`. -/
theorem NP_O_subset_P_O_univOracle : NP_O univOracle ⊆ P_O univOracle := by
  rintro L ⟨M, p, q, hL⟩
  let e := Encodable.encode M
  refine ⟨(uniQueryBlock e p q).toQueryOracleTM, uniQueryTimePoly e p q, fun x => ?_⟩
  obtain ⟨cfg, hq, hexec⟩ := exec_uniQueryBlock univOracle e p q x
  have hge2 : 2 ≤ (uniQueryTimePoly e p q).eval x.length := by
    simp only [uniQueryTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hrun := Block.toQueryOracleTM_run (uniQueryBlock e p q) hexec
    (fuel := (uniQueryTimePoly e p q).eval x.length) (by omega)
  rw [hrun, hq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [univOracle_encodeUni M x (q.eval x.length) (p.eval x.length), ← hL x]

/-- Under `univOracle`, `P` and `NP` collapse: `P^{univOracle} = NP^{univOracle}`. -/
theorem P_O_eq_NP_O_univOracle : P_O univOracle = NP_O univOracle :=
  Set.Subset.antisymm (P_O_subset_NP_O univOracle) NP_O_subset_P_O_univOracle

/-- Baker–Gill–Solovay (1975), Part 1: there exists an oracle `A` relative to which
`P^A = NP^A`. -/
theorem baker_gill_solovay_equal : ∃ A : Oracle, P_O A = NP_O A :=
  ⟨univOracle, P_O_eq_NP_O_univOracle⟩

/-! ## Section 7: Half 2 — Separating Oracle (`∃ B, P^B ≠ NP^B`) -/

/-- The canonical unary-length existential oracle language:
`x ∈ unaryExistsLang B` iff there exists a bitstring `y` of length `|x|` with `B y = true`. -/
def unaryExistsLang (B : Oracle) : Language :=
  fun x => decide (∃ f : Fin x.length → Bool, B (List.ofFn f) = true)

theorem unaryExistsLang_eq_true_iff (B : Oracle) (x : List Bool) :
    unaryExistsLang B x = true ↔ ∃ y : List Bool, y.length = x.length ∧ B y = true := by
  simp only [unaryExistsLang, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn f, List.length_ofFn, hf⟩
  · rintro ⟨y, hy, hB⟩
    refine ⟨fun i => y.get (i.cast hy.symm), ?_⟩
    have hof : List.ofFn (fun i : Fin x.length => y.get (i.cast hy.symm)) = y := by
      apply List.ext_getElem (by simp [hy])
      intro i hi₁ hi₂
      simp
    rwa [hof]

/-- Explicit 11-state `OracleTM` verifier for `unaryExistsLang B`.
Given `encodePair x w`, it counts `|x|` into register `0`, verifies `|w| = |x|` while copying
`w` onto the query tape, queries `B w`, and accepts iff `B w = true`. -/
def existsVerifier : OracleTM where
  numStates := 11
  numRegs := 1
  start := 0
  trans := fun st =>
    match st.val with
    | 0 => .readInput 2 1 10
    | 1 => .readInput 3 3 10
    | 3 => .incReg 0 0
    | 2 => .readInput 4 5 6
    | 4 => .pushQuery false 7
    | 5 => .pushQuery true 7
    | 7 => .decReg 0 10 2
    | 6 => .decReg 0 8 10
    | 8 => .queryOracle 10 9
    | 9 => .accept
    | _ => .reject

theorem existsVerifier_reject (B : Oracle) (fuel : ℕ) (cfg : TapeConfig 1) :
    existsVerifier.runFrom B fuel (10 : Fin 11) cfg ≠ some true := by
  cases fuel with
  | zero => simp [OracleTM.runFrom]
  | succ fuel => simp [OracleTM.runFrom, existsVerifier, stepInstr]

theorem existsVerifier_phase1 (B : Oracle) (x w : List Bool) (k fuel : ℕ) (cfg : TapeConfig 1)
    (hin : cfg.input = encodePair x w) (hreg : cfg.regs (0 : Fin 1) = k) :
    existsVerifier.runFrom B (3 * x.length + 1 + fuel) (0 : Fin 11) cfg =
      existsVerifier.runFrom B fuel (2 : Fin 11)
        { input := w
          workL := cfg.workL
          workR := cfg.workR
          regs := Function.update cfg.regs (0 : Fin 1) (k + x.length)
          query := cfg.query } := by
  induction x generalizing k cfg with
  | nil =>
    have hupd : cfg.regs = Function.update cfg.regs (0 : Fin 1) (k + ([] : List Bool).length) := by
      funext i
      fin_cases i
      simp [hreg]
    have ht : 3 * ([] : List Bool).length + 1 + fuel = fuel + 1 := by simp; omega
    rw [ht]
    have h1 : existsVerifier.runFrom B (fuel + 1) (0 : Fin 11) cfg =
        existsVerifier.runFrom B fuel (2 : Fin 11)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query⟩ := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
    exact h1.trans (congrArg (existsVerifier.runFrom B fuel (2 : Fin 11))
      (congrArg (fun r => TapeConfig.mk w cfg.workL cfg.workR r cfg.query) hupd))
  | cons b x ih =>
    have ht : 3 * (b :: x).length + 1 + fuel = 3 * x.length + 1 + fuel + 1 + 1 + 1 := by
      simp; omega
    rw [ht]
    have hstep1 : existsVerifier.runFrom B (3 * x.length + 1 + fuel + 1 + 1 + 1) (0 : Fin 11) cfg =
        existsVerifier.runFrom B (3 * x.length + 1 + fuel + 1 + 1) (1 : Fin 11)
          { cfg with input := b :: encodePair x w } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
    rw [hstep1]
    have hstep2 : existsVerifier.runFrom B (3 * x.length + 1 + fuel + 1 + 1) (1 : Fin 11)
          { cfg with input := b :: encodePair x w } =
        existsVerifier.runFrom B (3 * x.length + 1 + fuel + 1) (3 : Fin 11)
          { cfg with input := encodePair x w } := by
      cases b <;> simp [OracleTM.runFrom, existsVerifier, stepInstr]
    rw [hstep2]
    have hstep3 : existsVerifier.runFrom B (3 * x.length + 1 + fuel + 1) (3 : Fin 11)
          { cfg with input := encodePair x w } =
        existsVerifier.runFrom B (3 * x.length + 1 + fuel) (0 : Fin 11)
          { cfg with
            input := encodePair x w
            regs := Function.update cfg.regs (0 : Fin 1) (k + 1) } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hreg]
    rw [hstep3]
    have hrec := ih (k + 1)
      { cfg with
        input := encodePair x w
        regs := Function.update cfg.regs (0 : Fin 1) (k + 1) } rfl (by simp)
    have hupd : Function.update (Function.update cfg.regs (0 : Fin 1) (k + 1)) (0 : Fin 1)
        (k + 1 + x.length) =
        Function.update cfg.regs (0 : Fin 1) (k + (b :: x).length) := by
      funext i
      fin_cases i
      simp; omega
    exact hrec.trans (congrArg (existsVerifier.runFrom B fuel (2 : Fin 11))
      (congrArg (fun r => TapeConfig.mk w cfg.workL cfg.workR r cfg.query) hupd))

theorem existsVerifier_step2_cons (B : Oracle) (b : Bool) (w : List Bool) (k f : ℕ)
    (cfg : TapeConfig 1) (hin : cfg.input = b :: w) (hreg : cfg.regs (0 : Fin 1) = k + 1) :
    existsVerifier.runFrom B (f + 3) (2 : Fin 11) cfg =
      existsVerifier.runFrom B f (2 : Fin 11)
        { input := w
          workL := cfg.workL
          workR := cfg.workR
          regs := Function.update cfg.regs (0 : Fin 1) k
          query := cfg.query ++ [b] } := by
  cases b with
  | false =>
    have h1 : existsVerifier.runFrom B (f + 3) (2 : Fin 11) cfg =
        existsVerifier.runFrom B (f + 2) (4 : Fin 11) { cfg with input := w } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
    have h2 : existsVerifier.runFrom B (f + 2) (4 : Fin 11) { cfg with input := w } =
        existsVerifier.runFrom B (f + 1) (7 : Fin 11)
          { cfg with input := w, query := cfg.query ++ [false] } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr]
    have h3 : existsVerifier.runFrom B (f + 1) (7 : Fin 11)
          { cfg with input := w, query := cfg.query ++ [false] } =
        existsVerifier.runFrom B f (2 : Fin 11)
          { input := w
            workL := cfg.workL
            workR := cfg.workR
            regs := Function.update cfg.regs (0 : Fin 1) k
            query := cfg.query ++ [false] } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hreg]
    rw [h1, h2, h3]
  | true =>
    have h1 : existsVerifier.runFrom B (f + 3) (2 : Fin 11) cfg =
        existsVerifier.runFrom B (f + 2) (5 : Fin 11) { cfg with input := w } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
    have h2 : existsVerifier.runFrom B (f + 2) (5 : Fin 11) { cfg with input := w } =
        existsVerifier.runFrom B (f + 1) (7 : Fin 11)
          { cfg with input := w, query := cfg.query ++ [true] } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr]
    have h3 : existsVerifier.runFrom B (f + 1) (7 : Fin 11)
          { cfg with input := w, query := cfg.query ++ [true] } =
        existsVerifier.runFrom B f (2 : Fin 11)
          { input := w
            workL := cfg.workL
            workR := cfg.workR
            regs := Function.update cfg.regs (0 : Fin 1) k
            query := cfg.query ++ [true] } := by
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hreg]
    rw [h1, h2, h3]

theorem existsVerifier_phase2_eq (B : Oracle) (w : List Bool) (fuel : ℕ) (cfg : TapeConfig 1)
    (hin : cfg.input = w) (hreg : cfg.regs (0 : Fin 1) = w.length)
    (hfuel : 3 * w.length + 4 ≤ fuel) :
    existsVerifier.runFrom B fuel (2 : Fin 11) cfg = some (B (cfg.query ++ w)) := by
  induction w generalizing fuel cfg with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
    cases hB : B cfg.query <;>
      simp [OracleTM.runFrom, existsVerifier, stepInstr, hin, hreg, hB]
  | cons b w ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
    simp only [List.length_cons] at hreg
    rw [existsVerifier_step2_cons B b w w.length f cfg hin hreg]
    have hrec := ih f
      { input := w
        workL := cfg.workL
        workR := cfg.workR
        regs := Function.update cfg.regs (0 : Fin 1) w.length
        query := cfg.query ++ [b] } rfl (by simp) (by simp at hfuel; omega)
    exact hrec.trans (by simp [List.append_assoc])

theorem existsVerifier_phase2_ne (B : Oracle) (w : List Bool) (k fuel : ℕ) (cfg : TapeConfig 1)
    (hin : cfg.input = w) (hreg : cfg.regs (0 : Fin 1) = k) (hne : w.length ≠ k) :
    existsVerifier.runFrom B fuel (2 : Fin 11) cfg ≠ some true := by
  induction w generalizing k fuel cfg with
  | nil =>
    cases k with
    | zero => exact absurd rfl hne
    | succ k =>
      cases fuel with
      | zero => simp [OracleTM.runFrom]
      | succ f1 =>
        have hs1 : existsVerifier.runFrom B (f1 + 1) (2 : Fin 11) cfg =
            existsVerifier.runFrom B f1 (6 : Fin 11) cfg := by
          simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
        rw [hs1]
        cases f1 with
        | zero => simp [OracleTM.runFrom]
        | succ f2 =>
          have hs2 : existsVerifier.runFrom B (f2 + 1) (6 : Fin 11) cfg =
              existsVerifier.runFrom B f2 (10 : Fin 11)
                { cfg with regs := Function.update cfg.regs (0 : Fin 1) k } := by
            simp [OracleTM.runFrom, existsVerifier, stepInstr, hreg]
          rw [hs2]
          exact existsVerifier_reject B f2 _
  | cons b w ih =>
    cases fuel with
    | zero => simp [OracleTM.runFrom]
    | succ f1 =>
      cases f1 with
      | zero =>
        have hs1 : existsVerifier.runFrom B 1 (2 : Fin 11) cfg = none := by
          cases b <;> simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
        simp [hs1]
      | succ f2 =>
        cases f2 with
        | zero =>
          have hs2 : existsVerifier.runFrom B 2 (2 : Fin 11) cfg = none := by
            cases b <;> simp [OracleTM.runFrom, existsVerifier, stepInstr, hin]
          simp [hs2]
        | succ f3 =>
          cases k with
          | zero =>
            have hs3 : existsVerifier.runFrom B (f3 + 3) (2 : Fin 11) cfg =
                existsVerifier.runFrom B f3 (10 : Fin 11)
                  { cfg with input := w, query := cfg.query ++ [b] } := by
              cases b <;> simp [OracleTM.runFrom, existsVerifier, stepInstr, hin, hreg]
            rw [hs3]
            exact existsVerifier_reject B f3 _
          | succ k =>
            rw [existsVerifier_step2_cons B b w k f3 cfg hin hreg]
            exact ih k f3 _ rfl (Function.update_self (0 : Fin 1) k cfg.regs) (by simp at hne; omega)

/-- For every oracle `B`, the language `unaryExistsLang B` belongs to `NP^B`. -/
theorem unaryExistsLang_mem_NP_O (B : Oracle) : unaryExistsLang B ∈ NP_O B := by
  refine ⟨existsVerifier, Polynomial.C 6 * Polynomial.X + Polynomial.C 5, Polynomial.X, fun x => ?_⟩
  rw [unaryExistsLang_eq_true_iff]
  have htime : (Polynomial.C 6 * Polynomial.X + Polynomial.C 5).eval x.length =
      3 * x.length + 1 + (3 * x.length + 4) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  constructor
  · rintro ⟨w, hlen, hBw⟩
    refine ⟨w, by simpa using hlen.le, ?_⟩
    change existsVerifier.runFrom B ((Polynomial.C 6 * Polynomial.X + Polynomial.C 5).eval x.length)
      (0 : Fin 11) (initTape 1 (encodePair x w)) = some true
    rw [htime, existsVerifier_phase1 B x w 0 (3 * x.length + 4) _ rfl rfl]
    let cfg2 : TapeConfig 1 :=
      { input := w
        workL := (initTape 1 (encodePair x w)).workL
        workR := (initTape 1 (encodePair x w)).workR
        regs := Function.update (initTape 1 (encodePair x w)).regs (0 : Fin 1) (0 + x.length)
        query := (initTape 1 (encodePair x w)).query }
    have h2 := existsVerifier_phase2_eq B w (3 * x.length + 4) cfg2
      rfl (by simp [cfg2, hlen]) (by omega)
    change existsVerifier.runFrom B (3 * x.length + 4) (2 : Fin 11) cfg2 = some true
    rw [h2]
    simpa [cfg2, initTape] using congrArg some hBw
  · rintro ⟨w, _, hacc⟩
    change existsVerifier.runFrom B ((Polynomial.C 6 * Polynomial.X + Polynomial.C 5).eval x.length)
      (0 : Fin 11) (initTape 1 (encodePair x w)) = some true at hacc
    rw [htime, existsVerifier_phase1 B x w 0 (3 * x.length + 4) _ rfl rfl] at hacc
    let cfg2 : TapeConfig 1 :=
      { input := w
        workL := (initTape 1 (encodePair x w)).workL
        workR := (initTape 1 (encodePair x w)).workR
        regs := Function.update (initTape 1 (encodePair x w)).regs (0 : Fin 1) (0 + x.length)
        query := (initTape 1 (encodePair x w)).query }
    change existsVerifier.runFrom B (3 * x.length + 4) (2 : Fin 11) cfg2 = some true at hacc
    by_cases hlen : w.length = x.length
    · have h2 := existsVerifier_phase2_eq B w (3 * x.length + 4) cfg2
        rfl (by simp [cfg2, hlen]) (by omega)
      rw [h2] at hacc
      simp only [cfg2, initTape, List.nil_append, Option.some.injEq] at hacc
      exact ⟨w, hlen, hacc⟩
    · exfalso
      have hreg2 : cfg2.regs (0 : Fin 1) = x.length := by simp [cfg2]
      exact existsVerifier_phase2_ne B w x.length (3 * x.length + 4) cfg2 rfl hreg2 hlen hacc

/-- Elementary bound `m ^ 2 ≤ 2 ^ m` for `m ≥ 4`. -/
theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For any polynomial `p : Polynomial ℕ` and any `n ≥ 1`, `p.eval n ≤ p.eval 1 * n ^ p.natDegree`. -/
theorem eval_le_eval_one_mul_pow (p : Polynomial ℕ) {n : ℕ} (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left (p.coeff i) (Nat.pow_le_pow_right hn hle)

/-- For every polynomial `p : Polynomial ℕ` and every threshold `bound`, there exists `n > bound`
such that `p.eval n < 2 ^ n`. -/
theorem exists_gt_and_poly_lt_two_pow (p : Polynomial ℕ) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ p.eval n < 2 ^ n := by
  let c := p.eval 1
  let d := p.natDegree
  let m := max 4 (max (c + d + 1) (bound + 1))
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmcd : c + d + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmb : bound + 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 ^ m, ?_, ?_⟩
  · have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  · have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpoly : p.eval (2 ^ m) ≤ c * (2 ^ m) ^ d := eval_le_eval_one_mul_pow p hpos
    have hc : c < 2 ^ c := Nat.lt_two_pow_self
    have hexp : c + m * d ≤ 2 ^ m := by
      have hsq : m ^ 2 ≤ 2 ^ m := sq_le_two_pow hm4
      have hle : c + m * d ≤ m ^ 2 := by nlinarith
      exact le_trans hle hsq
    calc p.eval (2 ^ m) ≤ c * (2 ^ m) ^ d := hpoly
      _ < 2 ^ c * (2 ^ m) ^ d := Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero (by positivity))
      _ = 2 ^ (c + m * d) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hexp

/-- Pigeonhole lemma: if fewer than `2 ^ n` strings are listed in `Q`, there exists a bitstring
of length `n` not in `Q`. -/
theorem exists_unqueried_bitstring (n : ℕ) (Q : List (List Bool)) (hQ : Q.length < 2 ^ n) :
    ∃ y : List Bool, y.length = n ∧ y ∉ Q := by
  let S : Finset (List Bool) := Finset.univ.image (List.ofFn : (Fin n → Bool) → List Bool)
  have hScard : S.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  have hQcard : Q.toFinset.card < S.card := by
    calc Q.toFinset.card ≤ Q.length := List.toFinset_card_le Q
      _ < 2 ^ n := hQ
      _ = S.card := hScard.symm
  obtain ⟨y, hyS, hyQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hQcard
  rw [Finset.mem_image] at hyS
  obtain ⟨f, _, rfl⟩ := hyS
  exact ⟨List.ofFn f, List.length_ofFn, by simpa using hyQ⟩

/-- State of the stage-by-stage diagonalization construction. -/
structure DiagState where
  bound : ℕ
  oracle : Oracle

/-- Chosen enumeration of all candidate `(OracleTM, Polynomial ℕ)` pairs. -/
noncomputable def diagEnum : ℕ → OracleTM × Polynomial ℕ :=
  Classical.choose exists_surjective_enum

theorem diagEnum_surjective : Function.Surjective diagEnum :=
  Classical.choose_spec exists_surjective_enum

/-- Stage `k` of the Baker–Gill–Solovay diagonalization construction. -/
noncomputable def diagStage : ℕ → DiagState
  | 0 => ⟨0, fun _ => false⟩
  | k + 1 =>
    let st := diagStage k
    let Mp := diagEnum k
    let M := Mp.1
    let p := Mp.2
    let n := Classical.choose (exists_gt_and_poly_lt_two_pow p st.bound)
    let hn := Classical.choose_spec (exists_gt_and_poly_lt_two_pow p st.bound)
    let x := List.replicate n false
    let T := p.eval n
    let Q := M.queries st.oracle T x
    let hQ : Q.length < 2 ^ n := lt_of_le_of_lt (M.length_queries_le st.oracle T x) hn.2
    let newOracle : Oracle :=
      if M.run st.oracle T x = some true then
        st.oracle
      else
        let y := Classical.choose (exists_unqueried_bitstring n Q hQ)
        fun q => if q = y then true else st.oracle q
    ⟨max n T + 1, newOracle⟩

/-- The chosen diagonalization length `n_k` at stage `k`. -/
noncomputable def diagLen (k : ℕ) : ℕ :=
  Classical.choose (exists_gt_and_poly_lt_two_pow (diagEnum k).2 (diagStage k).bound)

theorem diagLen_gt_bound (k : ℕ) : (diagStage k).bound < diagLen k :=
  (Classical.choose_spec (exists_gt_and_poly_lt_two_pow (diagEnum k).2 (diagStage k).bound)).1

theorem diagLen_poly_lt (k : ℕ) : (diagEnum k).2.eval (diagLen k) < 2 ^ diagLen k :=
  (Classical.choose_spec (exists_gt_and_poly_lt_two_pow (diagEnum k).2 (diagStage k).bound)).2

/-- The unqueried bitstring of length `diagLen k` chosen at stage `k` when `(diagEnum k).1`
does not accept `0^{diagLen k}`. -/
noncomputable def diagWitness (k : ℕ) : List Bool :=
  Classical.choose (exists_unqueried_bitstring (diagLen k)
    ((diagEnum k).1.queries (diagStage k).oracle ((diagEnum k).2.eval (diagLen k))
      (List.replicate (diagLen k) false))
    (lt_of_le_of_lt ((diagEnum k).1.length_queries_le (diagStage k).oracle
      ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false))
      (diagLen_poly_lt k)))

theorem diagWitness_length (k : ℕ) : (diagWitness k).length = diagLen k :=
  (Classical.choose_spec (exists_unqueried_bitstring (diagLen k)
    ((diagEnum k).1.queries (diagStage k).oracle ((diagEnum k).2.eval (diagLen k))
      (List.replicate (diagLen k) false))
    (lt_of_le_of_lt ((diagEnum k).1.length_queries_le (diagStage k).oracle
      ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false))
      (diagLen_poly_lt k)))).1

theorem diagWitness_notMem_queries (k : ℕ) :
    diagWitness k ∉ (diagEnum k).1.queries (diagStage k).oracle
      ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) :=
  (Classical.choose_spec (exists_unqueried_bitstring (diagLen k)
    ((diagEnum k).1.queries (diagStage k).oracle ((diagEnum k).2.eval (diagLen k))
      (List.replicate (diagLen k) false))
    (lt_of_le_of_lt ((diagEnum k).1.length_queries_le (diagStage k).oracle
      ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false))
      (diagLen_poly_lt k)))).2

theorem diagStage_bound_succ (k : ℕ) :
    (diagStage (k + 1)).bound = max (diagLen k) ((diagEnum k).2.eval (diagLen k)) + 1 := rfl

theorem diagStage_oracle_succ (k : ℕ) (q : List Bool) :
    (diagStage (k + 1)).oracle q =
      if (diagEnum k).1.run (diagStage k).oracle ((diagEnum k).2.eval (diagLen k))
          (List.replicate (diagLen k) false) = some true then
        (diagStage k).oracle q
      else if q = diagWitness k then
        true
      else
        (diagStage k).oracle q := by
  dsimp only [diagStage, diagLen, diagWitness]
  split_ifs with h <;> (simp only [h, ↓reduceIte]; try rfl)

theorem diagStage_bound_lt_succ (k : ℕ) : (diagStage k).bound < (diagStage (k + 1)).bound := by
  have h := diagLen_gt_bound k
  rw [diagStage_bound_succ]
  omega

theorem diagStage_bound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (diagStage k₁).bound ≤ (diagStage k₂).bound := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (diagStage_bound_lt_succ _))

theorem le_diagStage_bound (k : ℕ) : k ≤ (diagStage k).bound := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := diagStage_bound_lt_succ k
    omega

/-- At stage `k`, the partial oracle returns `false` on all strings of length `≥ bound`. -/
theorem diagStage_oracle_false_ge (k : ℕ) (q : List Bool) (hq : (diagStage k).bound ≤ q.length) :
    (diagStage k).oracle q = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : (diagStage k).bound ≤ q.length :=
      le_trans (le_of_lt (diagStage_bound_lt_succ k)) hq
    have hlt_n : diagLen k < q.length := by
      rw [diagStage_bound_succ] at hq
      omega
    have hne : q ≠ diagWitness k := by
      intro heq
      rw [heq, diagWitness_length k] at hlt_n
      omega
    rw [diagStage_oracle_succ]
    simp [hne, ih hprev]

/-- Strings of length `< (diagStage k).bound` are never altered by later stages `k' ≥ k`. -/
theorem diagStage_oracle_stable {k k' : ℕ} (hle : k ≤ k') (q : List Bool)
    (hq : q.length < (diagStage k).bound) :
    (diagStage k').oracle q = (diagStage k).oracle q := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    have hq_lt_n : q.length < diagLen m :=
      lt_of_lt_of_le hq (le_trans (diagStage_bound_mono hm) (le_of_lt (diagLen_gt_bound m)))
    have hne : q ≠ diagWitness m := by
      intro heq
      rw [heq, diagWitness_length m] at hq_lt_n
      omega
    rw [diagStage_oracle_succ]
    simp [hne]

/-- The limiting Baker–Gill–Solovay diagonalizing oracle `B`. -/
noncomputable def diagOracle : Oracle :=
  fun q => (diagStage (q.length + 1)).oracle q

/-- `diagOracle` agrees with `(diagStage k).oracle` on all strings of length `< (diagStage k).bound`. -/
theorem diagOracle_eq_stage (k : ℕ) (q : List Bool) (hq : q.length < (diagStage k).bound) :
    diagOracle q = (diagStage k).oracle q := by
  unfold diagOracle
  have hqm : q.length < (diagStage (q.length + 1)).bound := by
    have := le_diagStage_bound (q.length + 1)
    omega
  rcases le_total k (q.length + 1) with hle | hle
  · exact diagStage_oracle_stable hle q hq
  · exact (diagStage_oracle_stable hle q hqm).symm

/-- `unaryExistsLang diagOracle` is not in `P^{diagOracle}`. -/
theorem unaryExistsLang_not_mem_P_O_diagOracle :
    unaryExistsLang diagOracle ∉ P_O diagOracle := by
  rintro ⟨M, p, hM⟩
  obtain ⟨k, hk⟩ := diagEnum_surjective (M, p)
  have hM_eq : (diagEnum k).1 = M := congrArg Prod.fst hk
  have hp_eq : (diagEnum k).2 = p := congrArg Prod.snd hk
  let n := diagLen k
  let x := List.replicate n false
  let T := p.eval n
  have hT_eq : (diagEnum k).2.eval (diagLen k) = T := by simp [T, n, hp_eq]
  have hbound_n : n < (diagStage (k + 1)).bound := by
    rw [diagStage_bound_succ]; omega
  have hbound_T : T < (diagStage (k + 1)).bound := by
    rw [diagStage_bound_succ, hT_eq]; omega
  have hy_not : diagWitness k ∉ M.queries (diagStage k).oracle T x := by
    simpa [hM_eq, hT_eq, x, n] using diagWitness_notMem_queries k
  -- Show that `M`'s run on `x` for `T` steps under `(diagStage k).oracle` agrees with `diagOracle`
  have hagree : ∀ q ∈ M.queries (diagStage k).oracle T x,
      (diagStage k).oracle q = diagOracle q := by
    intro q hq
    have hq_lt_T : q.length < T := M.mem_queries_length_lt (diagStage k).oracle T x hq
    have hq_lt_b : q.length < (diagStage (k + 1)).bound := lt_trans hq_lt_T hbound_T
    rw [diagOracle_eq_stage (k + 1) q hq_lt_b, diagStage_oracle_succ]
    have hne : q ≠ diagWitness k := by
      intro heq; subst heq; exact hy_not hq
    simp [hne]
  have hrun_eq : M.run (diagStage k).oracle T x = M.run diagOracle T x :=
    M.run_congr_queries (diagStage k).oracle diagOracle T x hagree
  have hMx : M.run diagOracle T x = some (unaryExistsLang diagOracle x) := by
    simpa [x, T] using hM x
  by_cases hacc : M.run (diagStage k).oracle T x = some true
  · -- Case 1: `M` accepted, so stage `k+1` added no strings of length `n`
    have hlang : unaryExistsLang diagOracle x = true := by
      have : some (unaryExistsLang diagOracle x) = some true := by
        rw [← hMx, ← hrun_eq, hacc]
      exact Option.some.inj this
    rw [unaryExistsLang_eq_true_iff] at hlang
    obtain ⟨y, hylen, hyB⟩ := hlang
    have hylen' : y.length = n := by simpa [x] using hylen
    have hy_stage : diagOracle y = (diagStage (k + 1)).oracle y :=
      diagOracle_eq_stage (k + 1) y (hylen'.symm ▸ hbound_n)
    have hstage_eq : (diagStage (k + 1)).oracle y = (diagStage k).oracle y := by
      rw [diagStage_oracle_succ, hM_eq, hT_eq]
      simp [x, n, hacc]
    have hfalse : (diagStage k).oracle y = false :=
      diagStage_oracle_false_ge k y (le_of_lt (hylen'.symm ▸ diagLen_gt_bound k))
    rw [hy_stage, hstage_eq, hfalse] at hyB
    exact Bool.false_ne_true hyB
  · -- Case 2: `M` did not accept, so stage `k+1` inserted an unqueried witness `diagWitness k`
    let y := diagWitness k
    have hylen : y.length = n := diagWitness_length k
    have hy_stage : diagOracle y = (diagStage (k + 1)).oracle y :=
      diagOracle_eq_stage (k + 1) y (hylen.symm ▸ hbound_n)
    have hy_true : (diagStage (k + 1)).oracle y = true := by
      rw [diagStage_oracle_succ, hM_eq, hT_eq]
      simp [x, n, hacc, y]
    have hlang : unaryExistsLang diagOracle x = true := by
      rw [unaryExistsLang_eq_true_iff]
      exact ⟨y, by simpa [x] using hylen, by rw [hy_stage, hy_true]⟩
    rw [hlang] at hMx
    exact hacc (hrun_eq.trans hMx)

/-- Under `diagOracle`, `P` and `NP` separate: `P^{diagOracle} ≠ NP^{diagOracle}`. -/
theorem P_O_ne_NP_O_diagOracle : P_O diagOracle ≠ NP_O diagOracle := by
  intro heq
  have hmem : unaryExistsLang diagOracle ∈ P_O diagOracle :=
    heq ▸ unaryExistsLang_mem_NP_O diagOracle
  exact unaryExistsLang_not_mem_P_O_diagOracle hmem

/-- Baker–Gill–Solovay (1975), Part 2: there exists an oracle `B` relative to which
`P^B ≠ NP^B`. -/
theorem baker_gill_solovay_not_equal : ∃ B : Oracle, P_O B ≠ NP_O B :=
  ⟨diagOracle, P_O_ne_NP_O_diagOracle⟩

/-! ## Section 8: The Baker–Gill–Solovay Relativization Barrier -/

/-- The Baker–Gill–Solovay (1975) Relativization Barrier:
there exists an oracle `A` with `P^A = NP^A` and an oracle `B` with `P^B ≠ NP^B`.
Consequently, no relativizing proof technique can resolve `P =? NP`. -/
theorem baker_gill_solovay_barrier :
    (∃ A : Oracle, P_O A = NP_O A) ∧ (∃ B : Oracle, P_O B ≠ NP_O B) :=
  ⟨baker_gill_solovay_equal, baker_gill_solovay_not_equal⟩

end ComplexityTheory
