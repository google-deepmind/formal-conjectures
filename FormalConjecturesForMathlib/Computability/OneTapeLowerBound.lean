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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hennie–Rabin $\Omega(n^2)$ Lower Bound for Palindromes on Single-Tape Turing Machines

This file formalizes the classical crossing-sequence method of Rabin (1963) and Hennie (1965)
proving that any deterministic single-tape Turing machine deciding the palindrome language
`IsPalindrome` requires $\Omega(n^2 / \log |Q|)$ steps on inputs of length $n$:

1. `OneTapeTM`: Deterministic single-tape Turing machine over state set `Q` and tape alphabet `Γ`,
   with head movements restricted to `{-1, 0, 1}`.
2. `crossingSeq`: The crossing sequence across the boundary between tape cells `b` and `b + 1`
   during the first `T` steps, recording the state entered on the opposite side at each crossing.
3. `sum_crossingSeq_length_le_time`: The sum of crossing-sequence lengths across any finite set
   of distinct boundaries `S` is at most the total step count `T`.
4. `crossingSeq_cut_and_paste`: The Cut-and-Paste / Splicing Theorem — if two halting computations
   produce identical crossing sequences across boundary `b` and halt with the same output, then
   splicing the left portion of the first input (`0 .. b`) with the right portion of the second
   (`b + 1 ..`) yields a computation that halts with the same output and the same crossing sequence.
5. `palindrome_oneTape_exp_lower_bound`, `palindrome_oneTape_quadratic_lower_bound`,
   `palindrome_oneTape_sq_lower_bound`, and `palindrome_oneTape_no_linear_time`:
   Quantitative Hennie–Rabin lower bounds on the padded palindrome family
   `u ++ replicate m false ++ u.reverse` of length `3 * m`.

Note that the lower bounds require only `[Fintype Q]`, so they hold for arbitrary (even infinite)
tape alphabets `Γ`.

*References:*
- F. C. Hennie. *One-tape, off-line Turing machine computations*.
  Information and Control, 8(6):553–578, 1965.
- Michael O. Rabin. *Real time computation*.
  Israel Journal of Mathematics, 1(4):203–211, 1963.
-/

@[expose] public section

namespace ComplexityTheory

/-! ### 1. Deterministic Single-Tape Turing Machine -/

/-- A deterministic single-tape Turing machine with state space `Q` and tape alphabet `Γ`.
The transition function `δ` either halts with a Boolean output `Sum.inl out` or transitions
to a new state `q'`, writes `a'`, and moves the head by `d ∈ {-1, 0, 1}`. -/
structure OneTapeTM (Q Γ : Type) where
  /-- Initial control state. -/
  q₀ : Q
  /-- Blank tape symbol filling cells outside the input. -/
  blank : Γ
  /-- Input encoding embedding Boolean input bits into the tape alphabet `Γ`. -/
  encode : Bool → Γ
  /-- Deterministic transition function. -/
  δ : Q → Γ → Sum Bool (Q × Γ × ℤ)
  /-- Every head step moves by at most one cell (`-1`, `0`, or `1`). -/
  step_valid : ∀ q a q' a' d, δ q a = Sum.inr (q', a', d) → d = -1 ∨ d = 0 ∨ d = 1

namespace OneTapeTM

/-- A machine configuration: either running at `(state, head, tape)` or halted with `output`. -/
inductive Config (Q Γ : Type) where
  /-- Active execution configuration with control state, integer head position, and tape contents. -/
  | running (state : Q) (head : ℤ) (tape : ℤ → Γ)
  /-- Terminal halted configuration with a Boolean decision output. -/
  | halted (output : Bool)

/-- Initial tape for input `w`: cell `i` holds `M.encode w[i]` for `0 ≤ i < w.length` and
`M.blank` elsewhere. -/
def initTape {Q Γ : Type} (M : OneTapeTM Q Γ) (w : List Bool) (i : ℤ) : Γ :=
  if 0 ≤ i then
    match w[i.toNat]? with
    | some b => M.encode b
    | none => M.blank
  else
    M.blank

/-- Initial configuration on input `w`: initial state `M.q₀`, head at cell `0`, initial tape. -/
def initConfig {Q Γ : Type} (M : OneTapeTM Q Γ) (w : List Bool) : Config Q Γ :=
  .running M.q₀ 0 (M.initTape w)

/-- Single transition step of `M`. Halted configurations remain halted with the same output. -/
def step {Q Γ : Type} (M : OneTapeTM Q Γ) : Config Q Γ → Config Q Γ
  | .halted out => .halted out
  | .running q h tape =>
      match M.δ q (tape h) with
      | .inl out => .halted out
      | .inr (q', a', d) =>
          .running q' (h + d) (fun i => if i = h then a' else tape i)

/-- Execute `M` for `t` steps starting from configuration `c`. -/
def runFrom {Q Γ : Type} (M : OneTapeTM Q Γ) : Config Q Γ → ℕ → Config Q Γ
  | c, 0 => c
  | c, t + 1 => M.runFrom (M.step c) t

/-- Execute `M` for `t` steps on input `w`. -/
def run {Q Γ : Type} (M : OneTapeTM Q Γ) (w : List Bool) (t : ℕ) : Config Q Γ :=
  M.runFrom (M.initConfig w) t

/-- `M` decides language `L` on all inputs of length `n` within `T` steps. -/
def DecidesIn {Q Γ : Type} (M : OneTapeTM Q Γ) (L : List Bool → Prop) (n T : ℕ) : Prop :=
  ∀ w : List Bool, w.length = n →
    ∃ out : Bool, M.run w T = .halted out ∧ (out = true ↔ L w)

@[simp]
lemma runFrom_zero {Q Γ : Type} (M : OneTapeTM Q Γ) (c : Config Q Γ) :
    M.runFrom c 0 = c := rfl

lemma runFrom_succ {Q Γ : Type} (M : OneTapeTM Q Γ) (c : Config Q Γ) (t : ℕ) :
    M.runFrom c (t + 1) = M.runFrom (M.step c) t := rfl

lemma runFrom_add {Q Γ : Type} (M : OneTapeTM Q Γ) (c : Config Q Γ) (s t : ℕ) :
    M.runFrom c (s + t) = M.runFrom (M.runFrom c s) t := by
  induction s generalizing c with
  | zero => simp [runFrom]
  | succ s ih =>
      rw [Nat.succ_add, runFrom_succ, runFrom_succ]
      exact ih (M.step c)

@[simp]
lemma runFrom_halted {Q Γ : Type} (M : OneTapeTM Q Γ) (out : Bool) (t : ℕ) :
    M.runFrom (.halted out) t = .halted out := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [runFrom, step] using ih

lemma runFrom_halted_mono {Q Γ : Type} (M : OneTapeTM Q Γ) {c : Config Q Γ}
    {t₁ t₂ : ℕ} {out : Bool} (hle : t₁ ≤ t₂) (hhalt : M.runFrom c t₁ = .halted out) :
    M.runFrom c t₂ = .halted out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runFrom_add, hhalt, runFrom_halted]

lemma run_halted_unique {Q Γ : Type} (M : OneTapeTM Q Γ) {w : List Bool}
    {t₁ t₂ : ℕ} {out₁ out₂ : Bool}
    (h₁ : M.run w t₁ = .halted out₁) (h₂ : M.run w t₂ = .halted out₂) :
    out₁ = out₂ := by
  have h₁' := M.runFrom_halted_mono (Nat.le_max_left t₁ t₂) h₁
  have h₂' := M.runFrom_halted_mono (Nat.le_max_right t₁ t₂) h₂
  rw [h₁'] at h₂'
  exact Config.halted.inj h₂'

/-! ### 2. Boundary Crossing Sequences -/

/-- If the single step from `c` crosses the boundary between cell `b` and cell `b + 1`,
returns `some q'` where `q'` is the state entered on the opposite side of the boundary;
otherwise returns `none`. -/
def stepCrossing {Q Γ : Type} (M : OneTapeTM Q Γ) (b : ℤ) : Config Q Γ → Option Q
  | .halted _ => none
  | .running q h tape =>
      match M.δ q (tape h) with
      | .inl _ => none
      | .inr (q', _, d) =>
          if (h = b ∧ d = 1) ∨ (h = b + 1 ∧ d = -1) then some q' else none

/-- The crossing sequence across the boundary between cells `b` and `b + 1` during `T` steps
starting from configuration `c`. -/
def crossingSeqFrom {Q Γ : Type} (M : OneTapeTM Q Γ) (b : ℤ) : Config Q Γ → ℕ → List Q
  | _, 0 => []
  | c, t + 1 =>
      match M.stepCrossing b c with
      | some q' => q' :: M.crossingSeqFrom b (M.step c) t
      | none => M.crossingSeqFrom b (M.step c) t

@[simp]
lemma crossingSeqFrom_zero {Q Γ : Type} (M : OneTapeTM Q Γ) (b : ℤ) (c : Config Q Γ) :
    M.crossingSeqFrom b c 0 = [] := rfl

lemma crossingSeqFrom_add {Q Γ : Type} (M : OneTapeTM Q Γ) (b : ℤ) (c : Config Q Γ) (s t : ℕ) :
    M.crossingSeqFrom b c (s + t) =
      M.crossingSeqFrom b c s ++ M.crossingSeqFrom b (M.runFrom c s) t := by
  induction s generalizing c with
  | zero => simp [crossingSeqFrom, runFrom]
  | succ s ih =>
      rw [Nat.succ_add, runFrom_succ]
      simp only [crossingSeqFrom]
      cases M.stepCrossing b c with
      | none => exact ih (M.step c)
      | some q' =>
          simp only [List.cons_append]
          exact congrArg (q' :: ·) (ih (M.step c))

@[simp]
lemma crossingSeqFrom_halted {Q Γ : Type} (M : OneTapeTM Q Γ) (b : ℤ) (out : Bool) (t : ℕ) :
    M.crossingSeqFrom b (.halted out) t = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [crossingSeqFrom, stepCrossing, step] using ih

end OneTapeTM

/-- The crossing sequence of `M` on input `w` across the boundary between cells `b` and `b + 1`
during the first `T` steps. -/
def crossingSeq {Q Γ : Type} (M : OneTapeTM Q Γ) (w : List Bool) (b : ℤ) (T : ℕ) : List Q :=
  M.crossingSeqFrom b (M.initConfig w) T

/-! ### 3. Crossing-Sequence Sum Bound -/

private lemma stepCrossing_unique_boundary {Q Γ : Type} (M : OneTapeTM Q Γ)
    (c : OneTapeTM.Config Q Γ) {b₁ b₂ : ℤ}
    (h₁ : (M.stepCrossing b₁ c).isSome) (h₂ : (M.stepCrossing b₂ c).isSome) :
    b₁ = b₂ := by
  cases c with
  | halted out => simp [OneTapeTM.stepCrossing] at h₁
  | running q h tape =>
      simp only [OneTapeTM.stepCrossing] at h₁ h₂
      cases hδ : M.δ q (tape h) with
      | inl out => simp [hδ] at h₁
      | inr val =>
          rcases val with ⟨q', a', d⟩
          simp only [hδ] at h₁ h₂
          have h1' : (h = b₁ ∧ d = 1) ∨ (h = b₁ + 1 ∧ d = -1) := by
            by_contra hc
            simp [hc] at h₁
          have h2' : (h = b₂ ∧ d = 1) ∨ (h = b₂ + 1 ∧ d = -1) := by
            by_contra hc
            simp [hc] at h₂
          omega

private lemma sum_stepCrossing_le_one {Q Γ : Type} (M : OneTapeTM Q Γ)
    (c : OneTapeTM.Config Q Γ) (S : Finset ℤ) :
    ∑ b ∈ S, (if (M.stepCrossing b c).isSome then 1 else 0) ≤ 1 := by
  by_cases hex : ∃ b₀ ∈ S, (M.stepCrossing b₀ c).isSome
  · rcases hex with ⟨b₀, hb₀S, hb₀⟩
    have hsum :
        ∑ b ∈ S, (if (M.stepCrossing b c).isSome then 1 else 0) =
          if (M.stepCrossing b₀ c).isSome then 1 else 0 := by
      refine Finset.sum_eq_single b₀ ?_ ?_
      · intro b hbS hbne
        have hnot : ¬ (M.stepCrossing b c).isSome := by
          intro hsome
          exact hbne (stepCrossing_unique_boundary M c hsome hb₀)
        simp [hnot]
      · intro hnot; exact absurd hb₀S hnot
    rw [hsum, if_pos hb₀]
  · push Not at hex
    have hzero : ∑ b ∈ S, (if (M.stepCrossing b c).isSome then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro b hbS
      have hnot := hex b hbS
      simp [hnot]
    omega

private lemma sum_crossingSeqFrom_length_le {Q Γ : Type} (M : OneTapeTM Q Γ)
    (c : OneTapeTM.Config Q Γ) (S : Finset ℤ) (T : ℕ) :
    ∑ b ∈ S, (M.crossingSeqFrom b c T).length ≤ T := by
  induction T generalizing c with
  | zero => simp [OneTapeTM.crossingSeqFrom]
  | succ T ih =>
      have hstep :
          ∑ b ∈ S, (M.crossingSeqFrom b c (T + 1)).length =
            (∑ b ∈ S, (if (M.stepCrossing b c).isSome then 1 else 0)) +
              ∑ b ∈ S, (M.crossingSeqFrom b (M.step c) T).length := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro b _
        simp only [OneTapeTM.crossingSeqFrom]
        cases M.stepCrossing b c with
        | none => simp
        | some q' => simp [Nat.add_comm]
      rw [hstep]
      have h1 := sum_stepCrossing_le_one M c S
      have h2 := ih (M.step c)
      omega

/-- **Crossing-Sequence Sum Identity**: Each step crosses at most one boundary, so the sum of
crossing-sequence lengths over any finite set `S` of distinct boundaries is at most `T`. -/
theorem sum_crossingSeq_length_le_time {Q Γ : Type} (M : OneTapeTM Q Γ)
    (w : List Bool) (S : Finset ℤ) (T : ℕ) :
    ∑ b ∈ S, (crossingSeq M w b T).length ≤ T :=
  sum_crossingSeqFrom_length_le M (M.initConfig w) S T

/-! ### 4. Cut-and-Paste / Splicing Theorem -/

/-- Side predicate relative to boundary `b`: `false` denotes the left half (`i ≤ b`),
and `true` denotes the right half (`b < i`). -/
private def onSide (b : ℤ) (side : Bool) (i : ℤ) : Prop :=
  if side then b < i else i ≤ b

/-- Head cell immediately after crossing boundary `b` out of side `side`. -/
private def crossHead (b : ℤ) (side : Bool) : ℤ :=
  if side then b else b + 1

private lemma onSide_not_iff (b : ℤ) (side : Bool) (i : ℤ) :
    onSide b (!side) i ↔ ¬ onSide b side i := by
  cases side <;> simp [onSide]

private lemma onSide_crossHead (b : ℤ) (side : Bool) :
    onSide b (!side) (crossHead b side) := by
  cases side <;> simp [onSide, crossHead]

private lemma onSide_step_stay {Q Γ : Type} (M : OneTapeTM Q Γ) {b h d : ℤ} {side : Bool}
    {q q' : Q} {a a' : Γ}
    (hside : onSide b side h)
    (hδ : M.δ q a = Sum.inr (q', a', d))
    (hnc : ¬ ((h = b ∧ d = 1) ∨ (h = b + 1 ∧ d = -1))) :
    onSide b side (h + d) := by
  have hd := M.step_valid q a q' a' d hδ
  cases side <;> simp only [onSide, Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> omega

private lemma crossHead_of_crossing {b h d : ℤ} {side : Bool}
    (hside : onSide b side h)
    (hcross : (h = b ∧ d = 1) ∨ (h = b + 1 ∧ d = -1)) :
    h + d = crossHead b side := by
  cases side <;> simp only [onSide, crossHead, Bool.false_eq_true, ↓reduceIte] at hside ⊢ <;> omega

/-- If a computation starting on side `side` never crosses boundary `b` during `T` steps,
then any configuration with the same `(q, h)` and matching tape on `onSide b side` has the
same empty crossing sequence and halts with the same output (if the first halts). -/
private lemma excursion_empty {Q Γ : Type} (M : OneTapeTM Q Γ) {b : ℤ} {side : Bool}
    {T : ℕ} {q : Q} {h : ℤ} {tape tape' : ℤ → Γ} {out : Bool}
    (hside : onSide b side h)
    (hagree : ∀ i, onSide b side i → tape' i = tape i)
    (hcs : M.crossingSeqFrom b (.running q h tape) T = [])
    (hhalt : M.runFrom (.running q h tape) T = .halted out) :
    M.crossingSeqFrom b (.running q h tape') T = [] ∧
      M.runFrom (.running q h tape') T = .halted out := by
  induction T generalizing q h tape tape' with
  | zero =>
      simp [OneTapeTM.runFrom] at hhalt
  | succ T ih =>
      have hread : tape' h = tape h := hagree h hside
      simp only [OneTapeTM.crossingSeqFrom, OneTapeTM.stepCrossing, OneTapeTM.step] at hcs ⊢
      simp only [OneTapeTM.runFrom, OneTapeTM.step] at hhalt ⊢
      rw [hread]
      cases hδ : M.δ q (tape h) with
      | inl res =>
          simp only [hδ] at hcs hhalt ⊢
          rw [OneTapeTM.runFrom_halted] at hhalt
          exact ⟨OneTapeTM.crossingSeqFrom_halted M b res T, by simpa using hhalt⟩
      | inr val =>
          rcases val with ⟨q₁, a₁, d⟩
          simp only [hδ] at hcs hhalt ⊢
          by_cases hcross : (h = b ∧ d = 1) ∨ (h = b + 1 ∧ d = -1)
          · simp [hcross] at hcs
          · simp only [hcross, ↓reduceIte] at hcs ⊢
            have hside' := onSide_step_stay M hside hδ hcross
            have hagree' : ∀ i, onSide b side i →
                (if i = h then a₁ else tape' i) = (if i = h then a₁ else tape i) := by
              intro i hi
              split_ifs
              · rfl
              · exact hagree i hi
            exact ih hside' hagree' hcs hhalt

/-- If a computation starting on side `side` has nonempty crossing sequence `q_cross :: cs_rest`
during `T` steps, then there is a first crossing step `t < T` after which both the original
configuration and any configuration agreeing on `onSide b side` arrive at `(q_cross, crossHead b side)`,
agreeing on `onSide b side` and leaving the opposite side `¬ onSide b side` untouched. -/
private lemma excursion_cons {Q Γ : Type} (M : OneTapeTM Q Γ) {b : ℤ} {side : Bool}
    {T : ℕ} {q q_cross : Q} {h : ℤ} {tape tape' : ℤ → Γ} {cs_rest : List Q}
    (hside : onSide b side h)
    (hagree : ∀ i, onSide b side i → tape' i = tape i)
    (hcs : M.crossingSeqFrom b (.running q h tape) T = q_cross :: cs_rest) :
    ∃ (t : ℕ) (tape_after tape'_after : ℤ → Γ),
      t < T ∧
      M.runFrom (.running q h tape) (t + 1) = .running q_cross (crossHead b side) tape_after ∧
      M.runFrom (.running q h tape') (t + 1) = .running q_cross (crossHead b side) tape'_after ∧
      M.crossingSeqFrom b (.running q h tape') (t + 1) = [q_cross] ∧
      M.crossingSeqFrom b (.running q_cross (crossHead b side) tape_after) (T - (t + 1)) = cs_rest ∧
      (∀ i, onSide b side i → tape'_after i = tape_after i) ∧
      (∀ i, ¬ onSide b side i → tape_after i = tape i ∧ tape'_after i = tape' i) := by
  induction T generalizing q h tape tape' with
  | zero =>
      simp [OneTapeTM.crossingSeqFrom] at hcs
  | succ T ih =>
      have hread : tape' h = tape h := hagree h hside
      simp only [OneTapeTM.crossingSeqFrom, OneTapeTM.stepCrossing] at hcs
      cases hδ : M.δ q (tape h) with
      | inl res =>
          simp [hδ, OneTapeTM.step] at hcs
      | inr val =>
          rcases val with ⟨q₁, a₁, d⟩
          simp only [hδ, OneTapeTM.step] at hcs
          by_cases hcross : (h = b ∧ d = 1) ∨ (h = b + 1 ∧ d = -1)
          · simp only [hcross, ↓reduceIte, List.cons.injEq] at hcs
            rcases hcs with ⟨rfl, hrest⟩
            have hhead : h + d = crossHead b side := crossHead_of_crossing hside hcross
            refine ⟨0, (fun i => if i = h then a₁ else tape i),
              (fun i => if i = h then a₁ else tape' i), Nat.zero_lt_succ T, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [OneTapeTM.runFrom, OneTapeTM.step, hδ, hhead]
            · simp [OneTapeTM.runFrom, OneTapeTM.step, hread, hδ, hhead]
            · simp [OneTapeTM.crossingSeqFrom, OneTapeTM.stepCrossing, hread, hδ, hcross]
            · simpa [hhead] using hrest
            · intro i hi
              dsimp only
              split_ifs
              · rfl
              · exact hagree i hi
            · intro i hni
              have hne : i ≠ h := fun heq => hni (heq ▸ hside)
              simp [hne]
          · simp only [hcross, ↓reduceIte] at hcs
            have hside₁ := onSide_step_stay M hside hδ hcross
            have hagree₁ : ∀ i, onSide b side i →
                (if i = h then a₁ else tape' i) = (if i = h then a₁ else tape i) := by
              intro i hi
              split_ifs
              · rfl
              · exact hagree i hi
            obtain ⟨t, tape_after, tape'_after, ht, hrun, hrun', hcs', hrest, hact, hpas⟩ :=
              ih hside₁ hagree₁ hcs
            refine ⟨t + 1, tape_after, tape'_after, Nat.succ_lt_succ ht, ?_, ?_, ?_, ?_, hact, ?_⟩
            · simpa [OneTapeTM.runFrom, OneTapeTM.step, hδ] using hrun
            · simpa [OneTapeTM.runFrom, OneTapeTM.step, hread, hδ] using hrun'
            · simp only [OneTapeTM.crossingSeqFrom, OneTapeTM.stepCrossing, OneTapeTM.step,
                hread, hδ, hcross, ↓reduceIte]
              exact hcs'
            · simpa [Nat.succ_sub_succ] using hrest
            · intro i hni
              have hne : i ≠ h := fun heq => hni (heq ▸ hside)
              have ⟨h1, h2⟩ := hpas i hni
              simp only [hne, ↓reduceIte] at h1 h2
              exact ⟨h1, h2⟩

/-- Core symmetric splicing induction over the shared crossing sequence `cs`. -/
private lemma splice_simulation {Q Γ : Type} (M : OneTapeTM Q Γ) {b : ℤ} :
    ∀ (cs : List Q) (side : Bool) (T₁ T₂ : ℕ) (q₁ q₂ : Q) (h₁ h₂ : ℤ)
      (tape₁ tape₂ tape₃ : ℤ → Γ) (out₁ out₂ : Bool),
      onSide b side h₁ →
      onSide b side h₂ →
      (∀ i, onSide b side i → tape₃ i = tape₁ i) →
      (∀ i, ¬ onSide b side i → tape₃ i = tape₂ i) →
      M.crossingSeqFrom b (.running q₁ h₁ tape₁) T₁ = cs →
      M.crossingSeqFrom b (.running q₂ h₂ tape₂) T₂ = cs →
      M.runFrom (.running q₁ h₁ tape₁) T₁ = .halted out₁ →
      M.runFrom (.running q₂ h₂ tape₂) T₂ = .halted out₂ →
      ∃ T₃ ≤ T₁ + T₂,
        M.crossingSeqFrom b (.running q₁ h₁ tape₃) T₃ = cs ∧
        M.runFrom (.running q₁ h₁ tape₃) T₃ =
          .halted (if cs.length % 2 = 0 then out₁ else out₂)
  | [], side, T₁, T₂, q₁, _, h₁, _, tape₁, _, tape₃, out₁, _, hside₁, _, hact, _,
      hcs₁, _, hhalt₁, _ => by
      have ⟨hcs₃, hhalt₃⟩ := excursion_empty M hside₁ hact hcs₁ hhalt₁
      exact ⟨T₁, Nat.le_add_right T₁ T₂, hcs₃, by simpa using hhalt₃⟩
  | q_cross :: cs_rest, side, T₁, T₂, q₁, q₂, h₁, h₂, tape₁, tape₂, tape₃, out₁, out₂,
      hside₁, hside₂, hact, hpas, hcs₁, hcs₂, hhalt₁, hhalt₂ => by
      obtain ⟨t₁, tape₁', tape₃', ht₁, hrun₁, hrun₃, hcs₃_pre, hcs₁_rest, hact', hpas'⟩ :=
        excursion_cons M hside₁ hact hcs₁
      obtain ⟨t₂, tape₂', _, ht₂, hrun₂, _, _, hcs₂_rest, _, hpas₂'⟩ :=
        excursion_cons M hside₂ (fun _ _ => rfl) hcs₂
      have hhalt₁_rest :
          M.runFrom (.running q_cross (crossHead b side) tape₁') (T₁ - (t₁ + 1)) = .halted out₁ := by
        have hdecomp : T₁ = (t₁ + 1) + (T₁ - (t₁ + 1)) := (Nat.add_sub_of_le ht₁).symm
        rw [hdecomp, OneTapeTM.runFrom_add, hrun₁] at hhalt₁
        exact hhalt₁
      have hhalt₂_rest :
          M.runFrom (.running q_cross (crossHead b side) tape₂') (T₂ - (t₂ + 1)) = .halted out₂ := by
        have hdecomp : T₂ = (t₂ + 1) + (T₂ - (t₂ + 1)) := (Nat.add_sub_of_le ht₂).symm
        rw [hdecomp, OneTapeTM.runFrom_add, hrun₂] at hhalt₂
        exact hhalt₂
      have hside_next : onSide b (!side) (crossHead b side) := onSide_crossHead b side
      have hact_next : ∀ i, onSide b (!side) i → tape₃' i = tape₂' i := by
        intro i hi
        have hni : ¬ onSide b side i := (onSide_not_iff b side i).mp hi
        rw [(hpas' i hni).2, hpas i hni, (hpas₂' i hni).1]
      have hpas_next : ∀ i, ¬ onSide b (!side) i → tape₃' i = tape₁' i := by
        intro i hi
        have hsi : onSide b side i := by
          rw [onSide_not_iff] at hi
          exact not_not.mp hi
        exact hact' i hsi
      obtain ⟨T₃', hT₃'_le, hcs₃_rest, hhalt₃_rest⟩ :=
        splice_simulation M cs_rest (!side) (T₂ - (t₂ + 1)) (T₁ - (t₁ + 1))
          q_cross q_cross (crossHead b side) (crossHead b side)
          tape₂' tape₁' tape₃' out₂ out₁
          hside_next hside_next hact_next hpas_next
          hcs₂_rest hcs₁_rest hhalt₂_rest hhalt₁_rest
      refine ⟨(t₁ + 1) + T₃', by omega, ?_, ?_⟩
      · rw [OneTapeTM.crossingSeqFrom_add, hcs₃_pre, hrun₃, hcs₃_rest]
        rfl
      · rw [OneTapeTM.runFrom_add, hrun₃, hhalt₃_rest]
        congr 1
        simp only [List.length_cons]
        by_cases hp : cs_rest.length % 2 = 0
        · have hp' : (cs_rest.length + 1) % 2 ≠ 0 := by omega
          simp [hp, hp']
        · have hp' : (cs_rest.length + 1) % 2 = 0 := by omega
          simp [hp, hp']

/-- Tape-level Cut-and-Paste / Splicing Theorem across any boundary `b ≥ 0`. -/
theorem crossingSeq_cut_and_paste_tape {Q Γ : Type} (M : OneTapeTM Q Γ)
    {b : ℤ} (hb : 0 ≤ b) {tape₁ tape₂ tape₃ : ℤ → Γ} {T₁ T₂ : ℕ} {out₁ out₂ : Bool}
    (hleft : ∀ i, i ≤ b → tape₃ i = tape₁ i)
    (hright : ∀ i, b < i → tape₃ i = tape₂ i)
    (hcs : M.crossingSeqFrom b (.running M.q₀ 0 tape₁) T₁ =
           M.crossingSeqFrom b (.running M.q₀ 0 tape₂) T₂)
    (hhalt₁ : M.runFrom (.running M.q₀ 0 tape₁) T₁ = .halted out₁)
    (hhalt₂ : M.runFrom (.running M.q₀ 0 tape₂) T₂ = .halted out₂) :
    ∃ T₃ ≤ T₁ + T₂,
      M.crossingSeqFrom b (.running M.q₀ 0 tape₃) T₃ =
        M.crossingSeqFrom b (.running M.q₀ 0 tape₁) T₁ ∧
      M.runFrom (.running M.q₀ 0 tape₃) T₃ =
        .halted (if (M.crossingSeqFrom b (.running M.q₀ 0 tape₁) T₁).length % 2 = 0
                 then out₁ else out₂) := by
  have hside0 : onSide b false 0 := by simpa [onSide] using hb
  have hact : ∀ i, onSide b false i → tape₃ i = tape₁ i := by
    intro i hi; exact hleft i (by simpa [onSide] using hi)
  have hpas : ∀ i, ¬ onSide b false i → tape₃ i = tape₂ i := by
    intro i hi; exact hright i (by simpa [onSide, not_le] using hi)
  exact splice_simulation M (M.crossingSeqFrom b (.running M.q₀ 0 tape₁) T₁) false T₁ T₂
    M.q₀ M.q₀ 0 0 tape₁ tape₂ tape₃ out₁ out₂
    hside0 hside0 hact hpas rfl hcs.symm hhalt₁ hhalt₂

/-- Splice the prefix of `w₁` covering tape cells `0 .. b` with the suffix of `w₂`
covering tape cells `b + 1 ..`. -/
def splice (b : ℕ) (w₁ w₂ : List Bool) : List Bool :=
  w₁.take (b + 1) ++ w₂.drop (b + 1)

lemma initTape_splice_left {Q Γ : Type} (M : OneTapeTM Q Γ) {b : ℕ} {w₁ w₂ : List Bool}
    (hb : b + 1 ≤ w₁.length) {i : ℤ} (hi : i ≤ (b : ℤ)) :
    M.initTape (splice b w₁ w₂) i = M.initTape w₁ i := by
  simp only [OneTapeTM.initTape]
  split_ifs with h0
  · have hlt : i.toNat < b + 1 := by omega
    have hlen : (w₁.take (b + 1)).length = b + 1 := by
      rw [List.length_take]; exact Nat.min_eq_left hb
    simp only [splice]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rfl

lemma initTape_splice_right {Q Γ : Type} (M : OneTapeTM Q Γ) {b : ℕ} {w₁ w₂ : List Bool}
    (hb : b + 1 ≤ w₁.length) {i : ℤ} (hi : (b : ℤ) < i) :
    M.initTape (splice b w₁ w₂) i = M.initTape w₂ i := by
  have h0 : 0 ≤ i := by omega
  have hge : b + 1 ≤ i.toNat := by omega
  have hlen : (w₁.take (b + 1)).length = b + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left hb
  simp only [OneTapeTM.initTape, h0, ↓reduceIte, splice]
  rw [List.getElem?_append_right (by omega), hlen, List.getElem?_drop, Nat.add_sub_of_le hge]

/-- **Cut-and-Paste / Splicing Theorem**: If `w₁` and `w₂` halt with the same output `out`
and have identical crossing sequences across boundary `b` (with `b + 1 ≤ w₁.length`), then
the spliced word `splice b w₁ w₂` also halts (in at most `T₁ + T₂` steps) with the same
output `out` and the same crossing sequence across `b`. -/
theorem crossingSeq_cut_and_paste {Q Γ : Type} (M : OneTapeTM Q Γ)
    {b : ℕ} {w₁ w₂ : List Bool} {T₁ T₂ : ℕ} {out : Bool}
    (hb : b + 1 ≤ w₁.length)
    (hcs : crossingSeq M w₁ (b : ℤ) T₁ = crossingSeq M w₂ (b : ℤ) T₂)
    (hhalt₁ : M.run w₁ T₁ = .halted out)
    (hhalt₂ : M.run w₂ T₂ = .halted out) :
    ∃ T₃ ≤ T₁ + T₂,
      crossingSeq M (splice b w₁ w₂) (b : ℤ) T₃ = crossingSeq M w₁ (b : ℤ) T₁ ∧
      M.run (splice b w₁ w₂) T₃ = .halted out := by
  have h := crossingSeq_cut_and_paste_tape M (b := (b : ℤ)) (Int.natCast_nonneg b)
    (fun i hi => initTape_splice_left M hb hi)
    (fun i hi => initTape_splice_right M hb hi)
    hcs hhalt₁ hhalt₂
  rcases h with ⟨T₃, hT₃, hcs₃, hhalt₃⟩
  refine ⟨T₃, hT₃, hcs₃, ?_⟩
  simp only [ite_self] at hhalt₃
  exact hhalt₃

/-! ### 5. Padded Palindromes and the Hennie–Rabin $\Omega(n^2)$ Lower Bound -/

/-- A Boolean word `w` is a palindrome iff it equals its reversal. -/
def IsPalindrome (w : List Bool) : Prop :=
  w = w.reverse

/-- The padded palindrome `u ++ replicate m false ++ u.reverse` of length `3 * m`. -/
def paddedPalindrome (m : ℕ) (u : Fin m → Bool) : List Bool :=
  List.ofFn u ++ List.replicate m false ++ (List.ofFn u).reverse

lemma paddedPalindrome_length (m : ℕ) (u : Fin m → Bool) :
    (paddedPalindrome m u).length = 3 * m := by
  simp [paddedPalindrome]
  omega

lemma paddedPalindrome_isPalindrome (m : ℕ) (u : Fin m → Bool) :
    IsPalindrome (paddedPalindrome m u) := by
  simp [IsPalindrome, paddedPalindrome, List.append_assoc]

lemma splice_paddedPalindrome {m b : ℕ} (u₁ u₂ : Fin m → Bool)
    (hlo : m ≤ b) (hhi : b < 2 * m) :
    splice b (paddedPalindrome m u₁) (paddedPalindrome m u₂) =
      List.ofFn u₁ ++ List.replicate m false ++ (List.ofFn u₂).reverse := by
  have h1 : (paddedPalindrome m u₁).take (b + 1) =
      List.ofFn u₁ ++ List.replicate (b + 1 - m) false := by
    simp only [paddedPalindrome, List.append_assoc]
    rw [List.take_append, List.length_ofFn,
      List.take_of_length_le (by rw [List.length_ofFn]; omega)]
    congr 1
    rw [List.take_append, List.length_replicate, List.take_replicate]
    have hle : b + 1 - m ≤ m := by omega
    have hsub : b + 1 - m - m = 0 := by omega
    simp [Nat.min_eq_left hle, hsub]
  have h2 : (paddedPalindrome m u₂).drop (b + 1) =
      List.replicate (2 * m - (b + 1)) false ++ (List.ofFn u₂).reverse := by
    simp only [paddedPalindrome]
    rw [List.drop_append]
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
    have hsub : b + 1 - (m + m) = 0 := by omega
    rw [hsub, List.drop_zero]
    congr 1
    rw [List.drop_append, List.length_ofFn,
      List.drop_of_length_le (by rw [List.length_ofFn]; omega),
      List.nil_append, List.drop_replicate]
    congr 1
    omega
  simp only [splice, h1, h2, List.append_assoc]
  congr 1
  rw [← List.append_assoc, ← List.replicate_add]
  congr 2
  omega

lemma splice_paddedPalindrome_not_palindrome {m b : ℕ} {u₁ u₂ : Fin m → Bool}
    (hne : u₁ ≠ u₂) (hlo : m ≤ b) (hhi : b < 2 * m) :
    ¬ IsPalindrome (splice b (paddedPalindrome m u₁) (paddedPalindrome m u₂)) := by
  rw [splice_paddedPalindrome u₁ u₂ hlo hhi]
  intro hpal
  unfold IsPalindrome at hpal
  have hrev :
      (List.ofFn u₁ ++ List.replicate m false ++ (List.ofFn u₂).reverse).reverse =
        List.ofFn u₂ ++ List.replicate m false ++ (List.ofFn u₁).reverse := by
    simp [List.append_assoc]
  rw [hrev] at hpal
  have htake := congrArg (List.take m) hpal
  simp only [List.append_assoc, List.take_left' (List.length_ofFn (f := u₁)),
    List.take_left' (List.length_ofFn (f := u₂))] at htake
  exact hne (List.ofFn_injective htake)

/-- Elementary geometric sum bound: `∑ k ∈ range (L + 1), q ^ k ≤ (q + 1) ^ L` for all `q, L : ℕ`. -/
private lemma sum_pow_le_succ_pow (q L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), q ^ k ≤ (q + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero]
      have hfactor : ∑ k ∈ Finset.range (L + 1), q ^ (k + 1) =
          q * ∑ k ∈ Finset.range (L + 1), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [pow_succ']
      rw [hfactor]
      have h1 : 1 ≤ (q + 1) ^ L := Nat.one_le_pow L (q + 1) (Nat.succ_pos q)
      have hmul : q * ∑ k ∈ Finset.range (L + 1), q ^ k ≤ q * (q + 1) ^ L :=
        Nat.mul_le_mul_left q ih
      calc
        q * ∑ k ∈ Finset.range (L + 1), q ^ k + 1
            ≤ q * (q + 1) ^ L + (q + 1) ^ L := by omega
        _ = (q + 1) * (q + 1) ^ L := by ring
        _ = (q + 1) ^ (L + 1) := by rw [pow_succ']

/-- Tighter geometric sum bound for `q ≥ 2`: `∑ k ∈ range (L + 1), q ^ k ≤ q ^ (L + 1)`. -/
private lemma sum_pow_le_pow_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), q ^ k ≤ q ^ (L + 1) := by
  induction L with
  | zero => simp; omega
  | succ L ih =>
      rw [Finset.sum_range_succ]
      have hpow : q ^ (L + 1) + q ^ (L + 1) = 2 * q ^ (L + 1) := by ring
      calc
        (∑ k ∈ Finset.range (L + 1), q ^ k) + q ^ (L + 1)
            ≤ q ^ (L + 1) + q ^ (L + 1) := Nat.add_le_add_right ih _
        _ = 2 * q ^ (L + 1) := hpow
        _ ≤ q * q ^ (L + 1) := Nat.mul_le_mul_right _ hq
        _ = q ^ (L + 2) := by ring

/-- For every `m : ℕ`, `m ≤ 2 ^ (m / 2 + 1)`. -/
private lemma le_two_pow_half_add_one (m : ℕ) : m ≤ 2 ^ (m / 2 + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      match m with
      | 0 => decide
      | 1 => decide
      | n + 2 =>
          have hsub : n ≤ 2 ^ (n / 2 + 1) := ih n (by omega)
          have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          have h1 : 1 ≤ 2 ^ (n / 2 + 1) := Nat.one_le_pow _ 2 (by decide)
          omega

/-- Embed a list of length at most `L_max` into `Σ k : Fin (L_max + 1), Fin k.val → Q`. -/
private def listToSigma {Q : Type} {L_max : ℕ} (L : List Q) (hL : L.length ≤ L_max) :
    Σ k : Fin (L_max + 1), (Fin k.val → Q) :=
  ⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun i => L[i.val]'i.isLt⟩

/-- Left inverse of `listToSigma`, converting a sigma-encoded list back to `List Q`. -/
private def sigmaToList {Q : Type} {L_max : ℕ} :
    (Σ k : Fin (L_max + 1), (Fin k.val → Q)) → List Q
  | ⟨_, f⟩ => List.ofFn f

private lemma sigmaToList_listToSigma {Q : Type} {L_max : ℕ} (L : List Q) (hL : L.length ≤ L_max) :
    sigmaToList (listToSigma L hL) = L := by
  simp [sigmaToList, listToSigma]

private lemma card_sigma_lists (Q : Type) [Fintype Q] (L_max : ℕ) :
    Fintype.card (Σ k : Fin (L_max + 1), (Fin k.val → Q)) =
      ∑ k ∈ Finset.range (L_max + 1), (Fintype.card Q) ^ k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => (Fintype.card Q) ^ k) (L_max + 1)

/-- For every `u : Fin m → Bool` (with `1 ≤ m`), there is a middle boundary `j : Fin m`
(representing `b = m + j`) whose crossing sequence has length at most `T_max / m`. -/
private lemma exists_short_middle_boundary {Q Γ : Type} (M : OneTapeTM Q Γ)
    {m T_max : ℕ} (hm : 1 ≤ m) (u : Fin m → Bool) :
    ∃ j : Fin m,
      (crossingSeq M (paddedPalindrome m u) ((m + j.val : ℕ) : ℤ) T_max).length ≤ T_max / m := by
  let f : Fin m → ℕ :=
    fun j => (crossingSeq M (paddedPalindrome m u) ((m + j.val : ℕ) : ℤ) T_max).length
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀min⟩ := Finset.exists_min_image Finset.univ f hne
  refine ⟨j₀, ?_⟩
  let emb : Fin m ↪ ℤ :=
    ⟨fun j => ((m + j.val : ℕ) : ℤ), by
      intro a b hab
      have hnat : m + a.val = m + b.val := Int.ofNat.inj hab
      exact Fin.ext (by omega)⟩
  have hsum_le : ∑ j : Fin m, f j ≤ T_max := by
    have hmap : ∑ j : Fin m, f j =
        ∑ b ∈ Finset.univ.map emb, (crossingSeq M (paddedPalindrome m u) b T_max).length := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact sum_crossingSeq_length_le_time M (paddedPalindrome m u) (Finset.univ.map emb) T_max
  have hmul_le : m * f j₀ ≤ ∑ j : Fin m, f j := by
    calc
      m * f j₀ = ∑ _j : Fin m, f j₀ := by simp
      _ ≤ ∑ j : Fin m, f j := Finset.sum_le_sum (fun j _ => hj₀min j (Finset.mem_univ j))
  exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact le_trans hmul_le hsum_le)

/-- **Exact Crossing-Sequence Counting Bound for Palindromes**:
Any deterministic single-tape Turing machine deciding `IsPalindrome` on length-`3 * m` inputs
within `T_max` steps satisfies `2 ^ m ≤ m * ∑ k ∈ range (T_max / m + 1), |Q| ^ k`. -/
theorem palindrome_oneTape_sum_lower_bound {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ} (hm : 1 ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    2 ^ m ≤ m * ∑ k ∈ Finset.range (T_max / m + 1), (Fintype.card Q) ^ k := by
  let chooseJ : (Fin m → Bool) → Fin m :=
    fun u => Classical.choose (exists_short_middle_boundary M (T_max := T_max) hm u)
  have hchooseJ : ∀ u,
      (crossingSeq M (paddedPalindrome m u) ((m + (chooseJ u).val : ℕ) : ℤ) T_max).length ≤
        T_max / m :=
    fun u => Classical.choose_spec (exists_short_middle_boundary M (T_max := T_max) hm u)
  let Φ : (Fin m → Bool) → Fin m × (Σ k : Fin (T_max / m + 1), (Fin k.val → Q)) :=
    fun u =>
      (chooseJ u,
        listToSigma
          (crossingSeq M (paddedPalindrome m u) ((m + (chooseJ u).val : ℕ) : ℤ) T_max)
          (hchooseJ u))
  have hΦ_inj : Function.Injective Φ := by
    intro u₁ u₂ heq
    by_contra hne
    have hj : chooseJ u₁ = chooseJ u₂ := congrArg Prod.fst heq
    have hsig :
        listToSigma
            (crossingSeq M (paddedPalindrome m u₁) ((m + (chooseJ u₁).val : ℕ) : ℤ) T_max)
            (hchooseJ u₁) =
          listToSigma
            (crossingSeq M (paddedPalindrome m u₂) ((m + (chooseJ u₂).val : ℕ) : ℤ) T_max)
            (hchooseJ u₂) := congrArg Prod.snd heq
    have hcs_eq := congrArg sigmaToList hsig
    rw [sigmaToList_listToSigma, sigmaToList_listToSigma] at hcs_eq
    set b := m + (chooseJ u₁).val
    have hb_eq : m + (chooseJ u₂).val = b := by rw [← hj]
    rw [hb_eq] at hcs_eq
    have hlo : m ≤ b := Nat.le_add_right m _
    have hhi : b < 2 * m := by
      have := (chooseJ u₁).isLt
      omega
    obtain ⟨out₁, hrun₁, hout₁⟩ := hdec (paddedPalindrome m u₁) (paddedPalindrome_length m u₁)
    obtain ⟨out₂, hrun₂, hout₂⟩ := hdec (paddedPalindrome m u₂) (paddedPalindrome_length m u₂)
    have htrue₁ : out₁ = true := hout₁.mpr (paddedPalindrome_isPalindrome m u₁)
    have htrue₂ : out₂ = true := hout₂.mpr (paddedPalindrome_isPalindrome m u₂)
    rw [htrue₁] at hrun₁
    rw [htrue₂] at hrun₂
    have hb_len : b + 1 ≤ (paddedPalindrome m u₁).length := by
      rw [paddedPalindrome_length]; omega
    obtain ⟨T₃, _, _, hrun₃⟩ :=
      crossingSeq_cut_and_paste M hb_len hcs_eq hrun₁ hrun₂
    have hlen₃ : (splice b (paddedPalindrome m u₁) (paddedPalindrome m u₂)).length = 3 * m := by
      rw [splice_paddedPalindrome u₁ u₂ hlo hhi]
      simp
      omega
    obtain ⟨out₃, hrun₃_dec, hout₃⟩ :=
      hdec (splice b (paddedPalindrome m u₁) (paddedPalindrome m u₂)) hlen₃
    have hfalse₃ : out₃ = false := by
      cases out₃
      · rfl
      · exact absurd (hout₃.mp rfl) (splice_paddedPalindrome_not_palindrome hne hlo hhi)
    rw [hfalse₃] at hrun₃_dec
    have hcontra := M.run_halted_unique hrun₃ hrun₃_dec
    exact Bool.noConfusion hcontra
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, card_sigma_lists] at hcard
  exact hcard

/-- **Exponential Crossing-Sequence Lower Bound**:
For every `m ≥ 1`, `2 ^ m ≤ m * (|Q| + 1) ^ (T_max / m)`. -/
theorem palindrome_oneTape_exp_lower_bound {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ} (hm : 1 ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    2 ^ m ≤ m * (Fintype.card Q + 1) ^ (T_max / m) :=
  le_trans (palindrome_oneTape_sum_lower_bound M hm hdec)
    (Nat.mul_le_mul_left m (sum_pow_le_succ_pow (Fintype.card Q) (T_max / m)))

/-- **Exponential Crossing-Sequence Lower Bound (`|Q| ≥ 2`)**:
For `|Q| ≥ 2` and `m ≥ 1`, `2 ^ m ≤ m * |Q| ^ (T_max / m + 1)`. -/
theorem palindrome_oneTape_exp_lower_bound_card {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) (hQ : 2 ≤ Fintype.card Q) {m T_max : ℕ} (hm : 1 ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    2 ^ m ≤ m * (Fintype.card Q) ^ (T_max / m + 1) :=
  le_trans (palindrome_oneTape_sum_lower_bound M hm hdec)
    (Nat.mul_le_mul_left m (sum_pow_le_pow_succ hQ (T_max / m)))

/-- **Hennie–Rabin $\Omega(n^2)$ Lower Bound for Palindromes**:
For any deterministic single-tape Turing machine `M` with finite state set `Q` deciding
`IsPalindrome` on all inputs of length `3 * m` in at most `T_max` steps,
`m * (m - 2) ≤ 2 * (Nat.log 2 (|Q| + 1) + 1) * T_max`. -/
theorem palindrome_oneTape_quadratic_lower_bound {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ}
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    m * (m - 2) ≤ 2 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max := by
  by_cases hm : m < 3
  · have hsub : m - 2 = 0 := by omega
    simp [hsub]
  · push Not at hm
    have hm1 : 1 ≤ m := by omega
    have hexp := palindrome_oneTape_exp_lower_bound M hm1 hdec
    have hm_pow : m ≤ 2 ^ (m / 2 + 1) := le_two_pow_half_add_one m
    have hsplit : 2 ^ m = 2 ^ (m / 2 + 1) * 2 ^ (m - (m / 2 + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hstep1 :
        2 ^ (m / 2 + 1) * 2 ^ (m - (m / 2 + 1)) ≤
          2 ^ (m / 2 + 1) * (Fintype.card Q + 1) ^ (T_max / m) := by
      calc
        2 ^ (m / 2 + 1) * 2 ^ (m - (m / 2 + 1)) = 2 ^ m := hsplit.symm
        _ ≤ m * (Fintype.card Q + 1) ^ (T_max / m) := hexp
        _ ≤ 2 ^ (m / 2 + 1) * (Fintype.card Q + 1) ^ (T_max / m) :=
          Nat.mul_le_mul_right _ hm_pow
    have hstep2 : 2 ^ (m - (m / 2 + 1)) ≤ (Fintype.card Q + 1) ^ (T_max / m) :=
      Nat.le_of_mul_le_mul_left hstep1 (Nat.pos_of_ne_zero (by positivity))
    have hq_pow : Fintype.card Q + 1 ≤ 2 ^ (Nat.log 2 (Fintype.card Q + 1) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card Q + 1))
    have hstep3 :
        2 ^ (m - (m / 2 + 1)) ≤ 2 ^ ((Nat.log 2 (Fintype.card Q + 1) + 1) * (T_max / m)) := by
      calc
        2 ^ (m - (m / 2 + 1)) ≤ (Fintype.card Q + 1) ^ (T_max / m) := hstep2
        _ ≤ (2 ^ (Nat.log 2 (Fintype.card Q + 1) + 1)) ^ (T_max / m) :=
          Nat.pow_le_pow_left hq_pow (T_max / m)
        _ = 2 ^ ((Nat.log 2 (Fintype.card Q + 1) + 1) * (T_max / m)) := by rw [← pow_mul]
    have hlog : m - (m / 2 + 1) ≤ (Nat.log 2 (Fintype.card Q + 1) + 1) * (T_max / m) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hstep3
    have hhalf : m - 2 ≤ 2 * (m - (m / 2 + 1)) := by omega
    have hdiv : m * (T_max / m) ≤ T_max := Nat.mul_div_le T_max m
    calc
      m * (m - 2) ≤ m * (2 * (m - (m / 2 + 1))) := Nat.mul_le_mul_left m hhalf
      _ ≤ m * (2 * ((Nat.log 2 (Fintype.card Q + 1) + 1) * (T_max / m))) :=
        Nat.mul_le_mul_left m (Nat.mul_le_mul_left 2 hlog)
      _ = 2 * (Nat.log 2 (Fintype.card Q + 1) + 1) * (m * (T_max / m)) := by ring
      _ ≤ 2 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max :=
        Nat.mul_le_mul_left _ hdiv

/-- Clean explicit `m ^ 2` form of the Hennie–Rabin lower bound for all `m ≥ 4`:
`m ^ 2 ≤ 4 * (Nat.log 2 (|Q| + 1) + 1) * T_max`. -/
theorem palindrome_oneTape_sq_lower_bound {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) {m T_max : ℕ} (hm : 4 ≤ m)
    (hdec : M.DecidesIn IsPalindrome (3 * m) T_max) :
    m ^ 2 ≤ 4 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max := by
  have h := palindrome_oneTape_quadratic_lower_bound M hdec
  have hm2 : m ≤ 2 * (m - 2) := by omega
  calc
    m ^ 2 = m * m := by ring
    _ ≤ m * (2 * (m - 2)) := Nat.mul_le_mul_left m hm2
    _ = 2 * (m * (m - 2)) := by ring
    _ ≤ 2 * (2 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max) := Nat.mul_le_mul_left 2 h
    _ = 4 * (Nat.log 2 (Fintype.card Q + 1) + 1) * T_max := by ring

/-- **Rabin–Hennie Corollary**: No deterministic single-tape Turing machine can decide
`IsPalindrome` in linear time `O(n)`. -/
theorem palindrome_oneTape_no_linear_time {Q Γ : Type} [Fintype Q]
    (M : OneTapeTM Q Γ) :
    ¬ ∃ C : ℕ, ∀ n : ℕ, M.DecidesIn IsPalindrome n (C * n + C) := by
  rintro ⟨C, hC⟩
  set K := Nat.log 2 (Fintype.card Q + 1) + 1
  set m := 16 * K * C + 4
  have hm : 4 ≤ m := by omega
  have hsq := palindrome_oneTape_sq_lower_bound M hm (hC (3 * m))
  have hbound : 4 * K * (C * (3 * m) + C) < m ^ 2 := by
    have h1 : C * (3 * m) + C ≤ 4 * C * m := by
      have : 1 ≤ m := by omega
      nlinarith
    have h2 : 4 * K * (C * (3 * m) + C) ≤ 16 * K * C * m := by
      calc
        4 * K * (C * (3 * m) + C) ≤ 4 * K * (4 * C * m) := Nat.mul_le_mul_left _ h1
        _ = 16 * K * C * m := by ring
    have h3 : 16 * K * C * m < m ^ 2 := by
      have : 16 * K * C < m := by omega
      have hpos : 0 < m := by omega
      calc
        16 * K * C * m < m * m := Nat.mul_lt_mul_of_pos_right this hpos
        _ = m ^ 2 := by ring
    exact lt_of_le_of_lt h2 h3
  exact not_lt_of_ge hsq hbound

end ComplexityTheory
