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

public import FormalConjecturesForMathlib.Computability.Circuit

/-!
# Karchmer–Wigderson Games and Exact Circuit-Depth Duality

This file formalizes the Karchmer–Wigderson (1988) duality between Boolean formula/circuit
depth and deterministic two-party communication complexity for both **general** and
**monotone** Boolean functions, and bridges it directly onto straight-line `CircuitGate`
circuits from `Circuit.lean`:

1. **General KW Duality (`karchmer_wigderson_iff`):** For every `n : ℕ`, every Boolean
   function `f : (Fin n → Bool) → Bool`, and every depth bound `d : ℕ`, `f` is computed by a
   De Morgan formula of depth `≤ d` if and only if the Karchmer–Wigderson search relation
   `KW(f)` (given `x` with `f x = true` and `y` with `f y = false`, find `i : Fin n` with
   `x i ≠ y i`) is solved by a deterministic communication protocol of depth `≤ d`.
2. **Monotone KW Duality (`monotone_karchmer_wigderson_iff`):** `f` is computed by a monotone
   (`and`/`or`/`const`/`var`) formula of depth `≤ d` if and only if the monotone KW relation
   `KW⁺(f)` (find `i : Fin n` with `x i = true ∧ y i = false`) is solved by a protocol of
   depth `≤ d`.
3. **Straight-Line `CircuitGate` Bridge (`circuit_kw_duality_iff`):** Every `DeMorganFormula n`
   compiles to a `List CircuitGate` of the same De Morgan depth, and every straight-line
   `CircuitGate` circuit of De Morgan depth `≤ d` unfolds into a `DeMorganFormula n` of depth
   `≤ d` (pushing negations to leaves via De Morgan's laws with zero depth overhead). Hence
   straight-line `CircuitGate` De Morgan depth equals KW communication complexity verbatim.

*References:*
- Mauricio Karchmer and Avi Wigderson. *Monotone circuits for connectivity require
  super-logarithmic depth*. SIAM Journal on Discrete Mathematics, 3(2):255–265, 1990
  (STOC 1988).
- Stasys Jukna. *Boolean Function Complexity: Advances and Frontiers*. Springer, 2012,
  Chapter 5.
-/

@[expose] public section

namespace ComplexityTheory

section Formulas

/-- A De Morgan Boolean formula on `n` variables (negations at leaves only). -/
inductive DeMorganFormula (n : ℕ) where
  | const (b : Bool) : DeMorganFormula n
  | var (i : Fin n) : DeMorganFormula n
  | notVar (i : Fin n) : DeMorganFormula n
  | and (φ ψ : DeMorganFormula n) : DeMorganFormula n
  | or (φ ψ : DeMorganFormula n) : DeMorganFormula n

/-- Evaluate a `DeMorganFormula` on an input assignment `x : Fin n → Bool`. -/
def DeMorganFormula.eval {n : ℕ} : DeMorganFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .notVar i, x => !(x i)
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

/-- Depth of a `DeMorganFormula` (leaves have depth `0`; `and`/`or` add `1`). -/
def DeMorganFormula.depth {n : ℕ} : DeMorganFormula n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .notVar _ => 0
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1

/-- Push a negation down to the leaves via De Morgan's laws with zero depth increase. -/
def DeMorganFormula.neg {n : ℕ} : DeMorganFormula n → DeMorganFormula n
  | .const b => .const (!b)
  | .var i => .notVar i
  | .notVar i => .var i
  | .and φ ψ => .or φ.neg ψ.neg
  | .or φ ψ => .and φ.neg ψ.neg

lemma DeMorganFormula.eval_neg {n : ℕ} (φ : DeMorganFormula n) (x : Fin n → Bool) :
    φ.neg.eval x = !(φ.eval x) := by
  induction φ with
  | const b => rfl
  | var i => rfl
  | notVar i => simp [neg, eval]
  | and φ ψ ihφ ihψ => simp [neg, eval, ihφ, ihψ, Bool.not_and]
  | or φ ψ ihφ ihψ => simp [neg, eval, ihφ, ihψ, Bool.not_or]

lemma DeMorganFormula.depth_neg {n : ℕ} (φ : DeMorganFormula n) : φ.neg.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | notVar _ => rfl
  | and φ ψ ihφ ihψ => simp [neg, depth, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [neg, depth, ihφ, ihψ]

/-- A monotone Boolean formula on `n` variables (no negations). -/
inductive MonotoneFormula (n : ℕ) where
  | const (b : Bool) : MonotoneFormula n
  | var (i : Fin n) : MonotoneFormula n
  | and (φ ψ : MonotoneFormula n) : MonotoneFormula n
  | or (φ ψ : MonotoneFormula n) : MonotoneFormula n

/-- Evaluate a `MonotoneFormula` on an input assignment `x : Fin n → Bool`. -/
def MonotoneFormula.eval {n : ℕ} : MonotoneFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

/-- Depth of a `MonotoneFormula` (leaves have depth `0`; `and`/`or` add `1`). -/
def MonotoneFormula.depth {n : ℕ} : MonotoneFormula n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1

end Formulas

section Protocols

/-- A deterministic two-party communication protocol tree for the Karchmer–Wigderson game
on `n`-bit inputs. Each internal node has either Alice (holding `x`) or Bob (holding `y`)
send one bit; leaves output `Option (Fin n)` (`none` suffices only when the game is vacuous,
covering constant functions and `n = 0` uniformly). -/
inductive KWProtocol (n : ℕ) where
  | leaf (out : Option (Fin n)) : KWProtocol n
  | alice (msg : (Fin n → Bool) → Bool) (onFalse onTrue : KWProtocol n) : KWProtocol n
  | bob (msg : (Fin n → Bool) → Bool) (onFalse onTrue : KWProtocol n) : KWProtocol n

/-- Evaluate a `KWProtocol` on Alice's input `x` and Bob's input `y`. -/
def KWProtocol.eval {n : ℕ} : KWProtocol n → (Fin n → Bool) → (Fin n → Bool) → Option (Fin n)
  | .leaf out, _, _ => out
  | .alice msg l r, x, y => if msg x then r.eval x y else l.eval x y
  | .bob msg l r, x, y => if msg y then r.eval x y else l.eval x y

/-- Worst-case communication depth (number of bits sent) of a `KWProtocol`. -/
def KWProtocol.depth {n : ℕ} : KWProtocol n → ℕ
  | .leaf _ => 0
  | .alice _ l r => max l.depth r.depth + 1
  | .bob _ l r => max l.depth r.depth + 1

/-- `P` solves the general Karchmer–Wigderson game on rectangular promise `(A, B)`:
for every `x ∈ A` and `y ∈ B`, `P` outputs a coordinate `i` where `x i ≠ y i`. -/
def KWProtocol.SolvesRect {n : ℕ} (P : KWProtocol n)
    (A B : (Fin n → Bool) → Prop) : Prop :=
  ∀ x y, A x → B y → ∃ i : Fin n, P.eval x y = some i ∧ x i ≠ y i

/-- `P` solves the general Karchmer–Wigderson game for `f`:
for every `x` with `f x = true` and `y` with `f y = false`, `P` finds `i` with `x i ≠ y i`. -/
def KWProtocol.Solves {n : ℕ} (P : KWProtocol n) (f : (Fin n → Bool) → Bool) : Prop :=
  P.SolvesRect (fun x => f x = true) (fun y => f y = false)

/-- `P` solves the monotone Karchmer–Wigderson game on rectangular promise `(A, B)`:
for every `x ∈ A` and `y ∈ B`, `P` outputs `i` with `x i = true ∧ y i = false`. -/
def KWProtocol.SolvesMonotoneRect {n : ℕ} (P : KWProtocol n)
    (A B : (Fin n → Bool) → Prop) : Prop :=
  ∀ x y, A x → B y → ∃ i : Fin n, P.eval x y = some i ∧ x i = true ∧ y i = false

/-- `P` solves the monotone Karchmer–Wigderson game for `f`. -/
def KWProtocol.SolvesMonotone {n : ℕ} (P : KWProtocol n) (f : (Fin n → Bool) → Bool) : Prop :=
  P.SolvesMonotoneRect (fun x => f x = true) (fun y => f y = false)

end Protocols

section GeneralDuality

/-- Forward direction: compile any `DeMorganFormula n` into a `KWProtocol n` of the exact
same depth solving `KW(φ.eval)`.
- At an `or` gate `φ ∨ ψ`, Alice sends `φ.eval x` (choosing a true branch).
- At an `and` gate `φ ∧ ψ`, Bob sends `φ.eval y` (choosing a false branch). -/
def DeMorganFormula.toKWProtocol {n : ℕ} : DeMorganFormula n → KWProtocol n
  | .const _ => .leaf none
  | .var i => .leaf (some i)
  | .notVar i => .leaf (some i)
  | .or φ ψ => .alice φ.eval ψ.toKWProtocol φ.toKWProtocol
  | .and φ ψ => .bob φ.eval φ.toKWProtocol ψ.toKWProtocol

lemma DeMorganFormula.depth_toKWProtocol {n : ℕ} (φ : DeMorganFormula n) :
    φ.toKWProtocol.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | notVar _ => rfl
  | and φ ψ ihφ ihψ => simp [toKWProtocol, KWProtocol.depth, depth, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [toKWProtocol, KWProtocol.depth, depth, ihφ, ihψ, max_comm]

theorem DeMorganFormula.toKWProtocol_solves {n : ℕ} (φ : DeMorganFormula n) :
    φ.toKWProtocol.Solves φ.eval := by
  induction φ with
  | const b =>
    intro x y hx hy
    simp [eval] at hx hy
    cases b <;> simp at hx hy
  | var i =>
    intro x y hx hy
    exact ⟨i, rfl, by simp [eval] at hx hy; simp [hx, hy]⟩
  | notVar i =>
    intro x y hx hy
    exact ⟨i, rfl, by simp [eval] at hx hy; simp [hx, hy]⟩
  | or φ ψ ihφ ihψ =>
    intro x y hx hy
    simp only [eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
    simp only [toKWProtocol, KWProtocol.eval]
    by_cases hφ : φ.eval x = true
    · simp only [hφ]
      exact ihφ x y hφ hy.1
    · simp only [hφ]
      have hψ : ψ.eval x = true := hx.resolve_left hφ
      exact ihψ x y hψ hy.2
  | and φ ψ ihφ ihψ =>
    intro x y hx hy
    simp only [eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [toKWProtocol, KWProtocol.eval]
    by_cases hφ : φ.eval y = true
    · simp only [hφ]
      have hψ : ψ.eval y = false := hy.resolve_left (by simp [hφ])
      exact ihψ x y hx.2 hψ
    · simp only [hφ]
      have hφf : φ.eval y = false := Bool.eq_false_iff.mpr hφ
      exact ihφ x y hx.1 hφf

/-- Reverse direction (rectangular induction): any `KWProtocol n` solving the general KW game
on `(A, B)` yields a `DeMorganFormula n` of depth `≤ P.depth` that evaluates to `true` on `A`
and `false` on `B`. -/
theorem exists_deMorganFormula_of_solvesRect {n : ℕ} (P : KWProtocol n)
    {A B : (Fin n → Bool) → Prop} (hP : P.SolvesRect A B) :
    ∃ φ : DeMorganFormula n,
      φ.depth ≤ P.depth ∧ (∀ x, A x → φ.eval x = true) ∧ (∀ y, B y → φ.eval y = false) := by
  induction P generalizing A B with
  | leaf out =>
    by_cases hA : ∃ x, A x
    · by_cases hB : ∃ y, B y
      · obtain ⟨x₀, hx₀⟩ := hA
        obtain ⟨y₀, hy₀⟩ := hB
        obtain ⟨i, hout, hxy⟩ := hP x₀ y₀ hx₀ hy₀
        cases hxi : x₀ i
        · refine ⟨.notVar i, le_refl 0, fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨j, hj, hne⟩ := hP x y₀ hx hy₀
            have hji : j = i := Option.some.inj (hj.symm.trans hout)
            rw [hji] at hne
            have hyi : y₀ i = true := by
              cases hy0 : y₀ i
              · exact absurd (hxi.trans hy0.symm) hxy
              · rfl
            cases hxv : x i
            · simp [DeMorganFormula.eval, hxv]
            · exact absurd (hxv.trans hyi.symm) hne
          · obtain ⟨j, hj, hne⟩ := hP x₀ y hx₀ hy
            have hji : j = i := Option.some.inj (hj.symm.trans hout)
            rw [hji] at hne
            cases hyv : y i
            · exact absurd (hxi.trans hyv.symm) hne
            · simp [DeMorganFormula.eval, hyv]
        · refine ⟨.var i, le_refl 0, fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨j, hj, hne⟩ := hP x y₀ hx hy₀
            have hji : j = i := Option.some.inj (hj.symm.trans hout)
            rw [hji] at hne
            have hyi : y₀ i = false := by
              cases hy0 : y₀ i
              · rfl
              · exact absurd (hxi.trans hy0.symm) hxy
            cases hxv : x i
            · exact absurd (hxv.trans hyi.symm) hne
            · simp [DeMorganFormula.eval, hxv]
          · obtain ⟨j, hj, hne⟩ := hP x₀ y hx₀ hy
            have hji : j = i := Option.some.inj (hj.symm.trans hout)
            rw [hji] at hne
            cases hyv : y i
            · simp [DeMorganFormula.eval, hyv]
            · exact absurd (hxi.trans hyv.symm) hne
      · refine ⟨.const true, le_refl 0, fun _ _ => rfl, fun y hy => absurd ⟨y, hy⟩ hB⟩
    · refine ⟨.const false, le_refl 0, fun x hx => absurd ⟨x, hx⟩ hA, fun _ _ => rfl⟩
  | alice msg l r ihl ihr =>
    have hl : l.SolvesRect (fun x => A x ∧ msg x = false) B := by
      intro x y hx hy
      have h := hP x y hx.1 hy
      simpa [KWProtocol.eval, hx.2] using h
    have hr : r.SolvesRect (fun x => A x ∧ msg x = true) B := by
      intro x y hx hy
      have h := hP x y hx.1 hy
      simpa [KWProtocol.eval, hx.2] using h
    obtain ⟨φl, hdl, hAl, hBl⟩ := ihl hl
    obtain ⟨φr, hdr, hAr, hBr⟩ := ihr hr
    refine ⟨.or φl φr, ?_, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [DeMorganFormula.depth, KWProtocol.depth]
      omega
    · cases hm : msg x
      · simp [DeMorganFormula.eval, hAl x ⟨hx, hm⟩]
      · simp [DeMorganFormula.eval, hAr x ⟨hx, hm⟩]
    · simp [DeMorganFormula.eval, hBl y hy, hBr y hy]
  | bob msg l r ihl ihr =>
    have hl : l.SolvesRect A (fun y => B y ∧ msg y = false) := by
      intro x y hx hy
      have h := hP x y hx hy.1
      simpa [KWProtocol.eval, hy.2] using h
    have hr : r.SolvesRect A (fun y => B y ∧ msg y = true) := by
      intro x y hx hy
      have h := hP x y hx hy.1
      simpa [KWProtocol.eval, hy.2] using h
    obtain ⟨φl, hdl, hAl, hBl⟩ := ihl hl
    obtain ⟨φr, hdr, hAr, hBr⟩ := ihr hr
    refine ⟨.and φl φr, ?_, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [DeMorganFormula.depth, KWProtocol.depth]
      omega
    · simp [DeMorganFormula.eval, hAl x hx, hAr x hx]
    · cases hm : msg y
      · simp [DeMorganFormula.eval, hBl y ⟨hy, hm⟩]
      · simp [DeMorganFormula.eval, hBr y ⟨hy, hm⟩]

/-- **Karchmer–Wigderson Theorem (1988) — General Exact Depth Duality:**
For every `n : ℕ`, Boolean function `f : (Fin n → Bool) → Bool`, and `d : ℕ`,
`f` has a De Morgan formula of depth `≤ d` if and only if the Karchmer–Wigderson game `KW(f)`
has a deterministic communication protocol of depth `≤ d`. -/
theorem karchmer_wigderson_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    (∃ φ : DeMorganFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x) ↔
      (∃ P : KWProtocol n, P.depth ≤ d ∧ P.Solves f) := by
  constructor
  · rintro ⟨φ, hd, hφ⟩
    refine ⟨φ.toKWProtocol, φ.depth_toKWProtocol.le.trans hd, ?_⟩
    intro x y hx hy
    exact φ.toKWProtocol_solves x y (by dsimp only; rw [hφ]; exact hx)
      (by dsimp only; rw [hφ]; exact hy)
  · rintro ⟨P, hd, hP⟩
    obtain ⟨φ, hφd, hT, hF⟩ := exists_deMorganFormula_of_solvesRect P hP
    refine ⟨φ, hφd.trans hd, fun x => ?_⟩
    cases hfx : f x
    · exact hF x hfx
    · exact hT x hfx

end GeneralDuality

section MonotoneDuality

/-- Forward direction for monotone formulas: compile any `MonotoneFormula n` into a
`KWProtocol n` of the exact same depth solving `KW⁺(φ.eval)`. -/
def MonotoneFormula.toKWProtocol {n : ℕ} : MonotoneFormula n → KWProtocol n
  | .const _ => .leaf none
  | .var i => .leaf (some i)
  | .or φ ψ => .alice φ.eval ψ.toKWProtocol φ.toKWProtocol
  | .and φ ψ => .bob φ.eval φ.toKWProtocol ψ.toKWProtocol

lemma MonotoneFormula.depth_toKWProtocol {n : ℕ} (φ : MonotoneFormula n) :
    φ.toKWProtocol.depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and φ ψ ihφ ihψ => simp [toKWProtocol, KWProtocol.depth, depth, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [toKWProtocol, KWProtocol.depth, depth, ihφ, ihψ, max_comm]

theorem MonotoneFormula.toKWProtocol_solvesMonotone {n : ℕ} (φ : MonotoneFormula n) :
    φ.toKWProtocol.SolvesMonotone φ.eval := by
  induction φ with
  | const b =>
    intro x y hx hy
    simp [eval] at hx hy
    cases b <;> simp at hx hy
  | var i =>
    intro x y hx hy
    exact ⟨i, rfl, hx, hy⟩
  | or φ ψ ihφ ihψ =>
    intro x y hx hy
    simp only [eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
    simp only [toKWProtocol, KWProtocol.eval]
    by_cases hφ : φ.eval x = true
    · simp only [hφ]
      exact ihφ x y hφ hy.1
    · simp only [hφ]
      have hψ : ψ.eval x = true := hx.resolve_left hφ
      exact ihψ x y hψ hy.2
  | and φ ψ ihφ ihψ =>
    intro x y hx hy
    simp only [eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [toKWProtocol, KWProtocol.eval]
    by_cases hφ : φ.eval y = true
    · simp only [hφ]
      have hψ : ψ.eval y = false := hy.resolve_left (by simp [hφ])
      exact ihψ x y hx.2 hψ
    · simp only [hφ]
      have hφf : φ.eval y = false := Bool.eq_false_iff.mpr hφ
      exact ihφ x y hx.1 hφf

/-- Reverse direction for monotone KW games on rectangular promises. -/
theorem exists_monotoneFormula_of_solvesMonotoneRect {n : ℕ} (P : KWProtocol n)
    {A B : (Fin n → Bool) → Prop} (hP : P.SolvesMonotoneRect A B) :
    ∃ φ : MonotoneFormula n,
      φ.depth ≤ P.depth ∧ (∀ x, A x → φ.eval x = true) ∧ (∀ y, B y → φ.eval y = false) := by
  induction P generalizing A B with
  | leaf out =>
    by_cases hA : ∃ x, A x
    · by_cases hB : ∃ y, B y
      · obtain ⟨x₀, hx₀⟩ := hA
        obtain ⟨y₀, hy₀⟩ := hB
        obtain ⟨i, hout, _, _⟩ := hP x₀ y₀ hx₀ hy₀
        refine ⟨.var i, le_refl 0, fun x hx => ?_, fun y hy => ?_⟩
        · obtain ⟨j, hj, hxi, _⟩ := hP x y₀ hx hy₀
          have hji : j = i := Option.some.inj (hj.symm.trans hout)
          rw [hji] at hxi
          exact hxi
        · obtain ⟨j, hj, _, hyi⟩ := hP x₀ y hx₀ hy
          have hji : j = i := Option.some.inj (hj.symm.trans hout)
          rw [hji] at hyi
          exact hyi
      · refine ⟨.const true, le_refl 0, fun _ _ => rfl, fun y hy => absurd ⟨y, hy⟩ hB⟩
    · refine ⟨.const false, le_refl 0, fun x hx => absurd ⟨x, hx⟩ hA, fun _ _ => rfl⟩
  | alice msg l r ihl ihr =>
    have hl : l.SolvesMonotoneRect (fun x => A x ∧ msg x = false) B := by
      intro x y hx hy
      have h := hP x y hx.1 hy
      simpa [KWProtocol.eval, hx.2] using h
    have hr : r.SolvesMonotoneRect (fun x => A x ∧ msg x = true) B := by
      intro x y hx hy
      have h := hP x y hx.1 hy
      simpa [KWProtocol.eval, hx.2] using h
    obtain ⟨φl, hdl, hAl, hBl⟩ := ihl hl
    obtain ⟨φr, hdr, hAr, hBr⟩ := ihr hr
    refine ⟨.or φl φr, ?_, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [MonotoneFormula.depth, KWProtocol.depth]
      omega
    · cases hm : msg x
      · simp [MonotoneFormula.eval, hAl x ⟨hx, hm⟩]
      · simp [MonotoneFormula.eval, hAr x ⟨hx, hm⟩]
    · simp [MonotoneFormula.eval, hBl y hy, hBr y hy]
  | bob msg l r ihl ihr =>
    have hl : l.SolvesMonotoneRect A (fun y => B y ∧ msg y = false) := by
      intro x y hx hy
      have h := hP x y hx hy.1
      simpa [KWProtocol.eval, hy.2] using h
    have hr : r.SolvesMonotoneRect A (fun y => B y ∧ msg y = true) := by
      intro x y hx hy
      have h := hP x y hx hy.1
      simpa [KWProtocol.eval, hy.2] using h
    obtain ⟨φl, hdl, hAl, hBl⟩ := ihl hl
    obtain ⟨φr, hdr, hAr, hBr⟩ := ihr hr
    refine ⟨.and φl φr, ?_, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [MonotoneFormula.depth, KWProtocol.depth]
      omega
    · simp [MonotoneFormula.eval, hAl x hx, hAr x hx]
    · cases hm : msg y
      · simp [MonotoneFormula.eval, hBl y ⟨hy, hm⟩]
      · simp [MonotoneFormula.eval, hBr y ⟨hy, hm⟩]

/-- **Monotone Karchmer–Wigderson Theorem (1988):**
For every `n : ℕ`, Boolean function `f : (Fin n → Bool) → Bool`, and `d : ℕ`,
`f` has a monotone formula of depth `≤ d` if and only if the monotone KW relation `KW⁺(f)`
has a deterministic communication protocol of depth `≤ d`. -/
theorem monotone_karchmer_wigderson_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    (∃ φ : MonotoneFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x) ↔
      (∃ P : KWProtocol n, P.depth ≤ d ∧ P.SolvesMonotone f) := by
  constructor
  · rintro ⟨φ, hd, hφ⟩
    refine ⟨φ.toKWProtocol, φ.depth_toKWProtocol.le.trans hd, ?_⟩
    intro x y hx hy
    exact φ.toKWProtocol_solvesMonotone x y (by dsimp only; rw [hφ]; exact hx)
      (by dsimp only; rw [hφ]; exact hy)
  · rintro ⟨P, hd, hP⟩
    obtain ⟨φ, hφd, hT, hF⟩ := exists_monotoneFormula_of_solvesMonotoneRect P hP
    refine ⟨φ, hφd.trans hd, fun x => ?_⟩
    cases hfx : f x
    · exact hF x hfx
    · exact hT x hfx

end MonotoneDuality

section CircuitBridge

/-- De Morgan depth of wire `i` in a straight-line `CircuitGate` list `gs`:
constants and inputs have depth `0`, `.not` preserves depth (free negation via De Morgan's
laws), and `.and`/`.or` add `1` to the maximum depth of their valid predecessors. -/
def deMorganDepthAt (gs : List CircuitGate) (i : ℕ) : ℕ :=
  match gs[i]? with
  | none => 0
  | some (.const _) => 0
  | some (.input _) => 0
  | some (.not a) => if a < i then deMorganDepthAt gs a else 0
  | some (.and a b) =>
      max (if a < i then deMorganDepthAt gs a else 0)
          (if b < i then deMorganDepthAt gs b else 0) + 1
  | some (.or a b) =>
      max (if a < i then deMorganDepthAt gs a else 0)
          (if b < i then deMorganDepthAt gs b else 0) + 1
termination_by i

/-- Unfold wire `i` of a straight-line `CircuitGate` list `gs` into an equivalent
`DeMorganFormula n` of exact depth `≤ deMorganDepthAt gs i`. -/
def circuitToDeMorganFormula {n : ℕ} (gs : List CircuitGate) (i : ℕ) : DeMorganFormula n :=
  match gs[i]? with
  | none => .const false
  | some (.const b) => .const b
  | some (.input k) => if h : k < n then .var ⟨k, h⟩ else .const false
  | some (.not a) =>
      if a < i then (circuitToDeMorganFormula gs a).neg else .const true
  | some (.and a b) =>
      .and (if a < i then circuitToDeMorganFormula gs a else .const false)
           (if b < i then circuitToDeMorganFormula gs b else .const false)
  | some (.or a b) =>
      .or (if a < i then circuitToDeMorganFormula gs a else .const false)
          (if b < i then circuitToDeMorganFormula gs b else .const false)
termination_by i

private lemma circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
    simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma circuitValuesAux_prefix {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) (k : ℕ) (hk : k < acc.length) :
    (circuitValuesAux inp acc gs).getD k false = acc.getD k false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [circuitValuesAux]
    have hk' : k < (acc ++ [circuitEvalOne inp acc g]).length := by
      rw [List.length_append]; omega
    rw [ih _ hk']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => simp [circuitValuesAux, ih]

private lemma circuitEvalAt_eq_evalOne {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (i : ℕ) (g : CircuitGate) (hgi : gs[i]? = some g) :
    circuitEvalAt inp gs i =
      circuitEvalOne inp (circuitValues inp (gs.take i)) g := by
  have hi : i < gs.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hgi
    cases hgi
  have hsplit : gs = gs.take i ++ g :: gs.drop (i + 1) := by
    have hdrop : gs.drop i = g :: gs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      have hget : gs[i] = g := by
        rw [List.getElem?_eq_getElem hi] at hgi
        exact Option.some.inj hgi
      rw [hget]
    calc gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      _ = gs.take i ++ g :: gs.drop (i + 1) := by rw [hdrop]
  unfold circuitEvalAt circuitValues
  conv_lhs => rw [hsplit, circuitValuesAux_append]
  simp only [circuitValuesAux]
  set pref := circuitValuesAux inp [] (gs.take i)
  have hlen : pref.length = i := by
    simp [pref, circuitValuesAux_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlt : i < (pref ++ [circuitEvalOne inp pref g]).length := by
    rw [List.length_append, hlen]; simp
  rw [circuitValuesAux_prefix inp (pref ++ [circuitEvalOne inp pref g]) (gs.drop (i + 1)) i hlt]
  simp [List.getD_eq_getElem?_getD, hlen]

private lemma circuitEvalAt_take_eq {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (a i : ℕ) (hai : a < i) (hi : i ≤ gs.length) :
    (circuitValues inp (gs.take i)).getD a false = circuitEvalAt inp gs a := by
  have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
  unfold circuitEvalAt circuitValues
  conv_rhs => rw [hsplit, circuitValuesAux_append]
  have hlen : (circuitValuesAux inp [] (gs.take i)).length = i := by
    simp [circuitValuesAux_length, List.length_take, Nat.min_eq_left hi]
  exact (circuitValuesAux_prefix inp (circuitValuesAux inp [] (gs.take i)) (gs.drop i) a
    (by omega)).symm

private lemma circuitEvalAt_take_of_ge {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (a i : ℕ) (hai : ¬ a < i) (hi : i ≤ gs.length) :
    (circuitValues inp (gs.take i)).getD a false = false := by
  have hlen : (circuitValues inp (gs.take i)).length = i := by
    simp [circuitValues, circuitValuesAux_length, List.length_take, Nat.min_eq_left hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (circuitValues inp (gs.take i)).length ≤ a by omega)]

lemma circuitToDeMorganFormula_depth_le {n : ℕ} (gs : List CircuitGate) (i : ℕ) :
    (circuitToDeMorganFormula (n := n) gs i).depth ≤ deMorganDepthAt gs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold circuitToDeMorganFormula deMorganDepthAt
    cases h : gs[i]? with
    | none => simp [DeMorganFormula.depth]
    | some g =>
      cases g with
      | const b => simp [DeMorganFormula.depth]
      | input k =>
        by_cases hk : k < n <;> simp [hk, DeMorganFormula.depth]
      | not a =>
        by_cases ha : a < i
        · simp only [ha, ↓reduceIte, DeMorganFormula.depth_neg]
          exact ih a ha
        · simp [ha, DeMorganFormula.depth]
      | and a b =>
        simp only [DeMorganFormula.depth]
        have ha : (if a < i then circuitToDeMorganFormula (n := n) gs a else .const false).depth ≤
            if a < i then deMorganDepthAt gs a else 0 := by
          split
          · rename_i hlt; exact ih a hlt
          · simp [DeMorganFormula.depth]
        have hb : (if b < i then circuitToDeMorganFormula (n := n) gs b else .const false).depth ≤
            if b < i then deMorganDepthAt gs b else 0 := by
          split
          · rename_i hlt; exact ih b hlt
          · simp [DeMorganFormula.depth]
        omega
      | or a b =>
        simp only [DeMorganFormula.depth]
        have ha : (if a < i then circuitToDeMorganFormula (n := n) gs a else .const false).depth ≤
            if a < i then deMorganDepthAt gs a else 0 := by
          split
          · rename_i hlt; exact ih a hlt
          · simp [DeMorganFormula.depth]
        have hb : (if b < i then circuitToDeMorganFormula (n := n) gs b else .const false).depth ≤
            if b < i then deMorganDepthAt gs b else 0 := by
          split
          · rename_i hlt; exact ih b hlt
          · simp [DeMorganFormula.depth]
        omega

lemma circuitToDeMorganFormula_eval {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (i : ℕ) :
    (circuitToDeMorganFormula gs i).eval inp = circuitEvalAt inp gs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold circuitToDeMorganFormula
    cases h : gs[i]? with
    | none =>
      have hge : gs.length ≤ i := by
        by_contra hlt
        rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt)] at h
        cases h
      have hlen : (circuitValues inp gs).length = gs.length := by
        simp [circuitValues, circuitValuesAux_length]
      simp [DeMorganFormula.eval, circuitEvalAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show (circuitValues inp gs).length ≤ i by omega)]
    | some g =>
      have hi : i < gs.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
        cases h
      rw [circuitEvalAt_eq_evalOne inp gs i g h]
      cases g with
      | const b => rfl
      | input k =>
        simp only [circuitEvalOne]
        split <;> rfl
      | not a =>
        simp only [circuitEvalOne]
        by_cases ha : a < i
        · simp only [ha, ↓reduceIte, DeMorganFormula.eval_neg, ih a ha,
            circuitEvalAt_take_eq inp gs a i ha (Nat.le_of_lt hi)]
        · simp only [ha, ↓reduceIte, DeMorganFormula.eval,
            circuitEvalAt_take_of_ge inp gs a i ha (Nat.le_of_lt hi), Bool.not_false]
      | and a b =>
        simp only [circuitEvalOne, DeMorganFormula.eval]
        have ha :
            (if a < i then circuitToDeMorganFormula gs a else .const false).eval inp =
              (circuitValues inp (gs.take i)).getD a false := by
          by_cases hlt : a < i
          · simp only [hlt, ↓reduceIte, ih a hlt,
              circuitEvalAt_take_eq inp gs a i hlt (Nat.le_of_lt hi)]
          · simp only [hlt, ↓reduceIte, DeMorganFormula.eval,
              circuitEvalAt_take_of_ge inp gs a i hlt (Nat.le_of_lt hi)]
        have hb :
            (if b < i then circuitToDeMorganFormula gs b else .const false).eval inp =
              (circuitValues inp (gs.take i)).getD b false := by
          by_cases hlt : b < i
          · simp only [hlt, ↓reduceIte, ih b hlt,
              circuitEvalAt_take_eq inp gs b i hlt (Nat.le_of_lt hi)]
          · simp only [hlt, ↓reduceIte, DeMorganFormula.eval,
              circuitEvalAt_take_of_ge inp gs b i hlt (Nat.le_of_lt hi)]
        rw [ha, hb]
      | or a b =>
        simp only [circuitEvalOne, DeMorganFormula.eval]
        have ha :
            (if a < i then circuitToDeMorganFormula gs a else .const false).eval inp =
              (circuitValues inp (gs.take i)).getD a false := by
          by_cases hlt : a < i
          · simp only [hlt, ↓reduceIte, ih a hlt,
              circuitEvalAt_take_eq inp gs a i hlt (Nat.le_of_lt hi)]
          · simp only [hlt, ↓reduceIte, DeMorganFormula.eval,
              circuitEvalAt_take_of_ge inp gs a i hlt (Nat.le_of_lt hi)]
        have hb :
            (if b < i then circuitToDeMorganFormula gs b else .const false).eval inp =
              (circuitValues inp (gs.take i)).getD b false := by
          by_cases hlt : b < i
          · simp only [hlt, ↓reduceIte, ih b hlt,
              circuitEvalAt_take_eq inp gs b i hlt (Nat.le_of_lt hi)]
          · simp only [hlt, ↓reduceIte, DeMorganFormula.eval,
              circuitEvalAt_take_of_ge inp gs b i hlt (Nat.le_of_lt hi)]
        rw [ha, hb]

/-- Append a `DeMorganFormula n` onto an existing straight-line gate list `pref`, returning
the extended gate list and the index of its output wire. -/
def compileDeMorganAux {n : ℕ} :
    DeMorganFormula n → List CircuitGate → List CircuitGate × ℕ
  | .const b, pref => (pref ++ [.const b], pref.length)
  | .var i, pref => (pref ++ [.input i.val], pref.length)
  | .notVar i, pref => (pref ++ [.input i.val, .not pref.length], pref.length + 1)
  | .and φ ψ, pref =>
      let (gs₁, o₁) := compileDeMorganAux φ pref
      let (gs₂, o₂) := compileDeMorganAux ψ gs₁
      (gs₂ ++ [.and o₁ o₂], gs₂.length)
  | .or φ ψ, pref =>
      let (gs₁, o₁) := compileDeMorganAux φ pref
      let (gs₂, o₂) := compileDeMorganAux ψ gs₁
      (gs₂ ++ [.or o₁ o₂], gs₂.length)

private lemma deMorganDepthAt_append_left (gs₁ gs₂ : List CircuitGate) (i : ℕ)
    (hi : i < gs₁.length) :
    deMorganDepthAt (gs₁ ++ gs₂) i = deMorganDepthAt gs₁ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold deMorganDepthAt
    rw [List.getElem?_append_left hi]
    cases h : gs₁[i]? with
    | none => rfl
    | some g =>
      cases g with
      | const _ => rfl
      | input _ => rfl
      | not a =>
        by_cases ha : a < i
        · simp only [ha, ↓reduceIte, ih a ha (lt_trans ha hi)]
        · simp only [ha, ↓reduceIte]
      | and a b =>
        have ha : (if a < i then deMorganDepthAt (gs₁ ++ gs₂) a else 0) =
            if a < i then deMorganDepthAt gs₁ a else 0 := by
          by_cases hlt : a < i
          · simp only [hlt, ↓reduceIte, ih a hlt (lt_trans hlt hi)]
          · simp only [hlt, ↓reduceIte]
        have hb : (if b < i then deMorganDepthAt (gs₁ ++ gs₂) b else 0) =
            if b < i then deMorganDepthAt gs₁ b else 0 := by
          by_cases hlt : b < i
          · simp only [hlt, ↓reduceIte, ih b hlt (lt_trans hlt hi)]
          · simp only [hlt, ↓reduceIte]
        dsimp only
        rw [ha, hb]
      | or a b =>
        have ha : (if a < i then deMorganDepthAt (gs₁ ++ gs₂) a else 0) =
            if a < i then deMorganDepthAt gs₁ a else 0 := by
          by_cases hlt : a < i
          · simp only [hlt, ↓reduceIte, ih a hlt (lt_trans hlt hi)]
          · simp only [hlt, ↓reduceIte]
        have hb : (if b < i then deMorganDepthAt (gs₁ ++ gs₂) b else 0) =
            if b < i then deMorganDepthAt gs₁ b else 0 := by
          by_cases hlt : b < i
          · simp only [hlt, ↓reduceIte, ih b hlt (lt_trans hlt hi)]
          · simp only [hlt, ↓reduceIte]
        dsimp only
        rw [ha, hb]

private lemma circuitEvalAt_append_left {n : ℕ} (inp : Fin n → Bool)
    (gs₁ gs₂ : List CircuitGate) (i : ℕ) (hi : i < gs₁.length) :
    circuitEvalAt inp (gs₁ ++ gs₂) i = circuitEvalAt inp gs₁ i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  have hlen : (circuitValuesAux inp [] gs₁).length = gs₁.length := by
    simp [circuitValuesAux_length]
  rw [circuitValuesAux_prefix inp _ _ i (by omega)]

private lemma compileDeMorganAux_spec {n : ℕ} (φ : DeMorganFormula n) (pref : List CircuitGate) :
    let res := compileDeMorganAux φ pref
    (∃ suf, res.1 = pref ++ suf) ∧
    res.2 < res.1.length ∧
    deMorganDepthAt res.1 res.2 = φ.depth ∧
    ∀ inp : Fin n → Bool, circuitEvalAt inp res.1 res.2 = φ.eval inp := by
  induction φ generalizing pref with
  | const b =>
    refine ⟨⟨[.const b], rfl⟩, by simp [compileDeMorganAux], ?_, fun inp => ?_⟩
    · simp only [compileDeMorganAux, DeMorganFormula.depth]
      unfold deMorganDepthAt
      simp
    · simp only [compileDeMorganAux, DeMorganFormula.eval]
      have hgi : (pref ++ [.const b])[pref.length]? = some (.const b) := by simp
      rw [circuitEvalAt_eq_evalOne inp _ _ _ hgi]
      rfl
  | var i =>
    refine ⟨⟨[.input i.val], rfl⟩, by simp [compileDeMorganAux], ?_, fun inp => ?_⟩
    · simp only [compileDeMorganAux, DeMorganFormula.depth]
      unfold deMorganDepthAt
      simp
    · simp only [compileDeMorganAux, DeMorganFormula.eval]
      have hgi : (pref ++ [.input i.val])[pref.length]? = some (.input i.val) := by simp
      rw [circuitEvalAt_eq_evalOne inp _ _ _ hgi]
      simp [circuitEvalOne, i.isLt]
  | notVar i =>
    refine ⟨⟨[.input i.val, .not pref.length], rfl⟩, by simp [compileDeMorganAux], ?_, fun inp => ?_⟩
    · simp only [compileDeMorganAux, DeMorganFormula.depth]
      unfold deMorganDepthAt
      have h1 : (pref ++ [.input i.val, .not pref.length])[pref.length + 1]? =
          some (.not pref.length) := by simp
      rw [h1]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      unfold deMorganDepthAt
      have h0 : (pref ++ [.input i.val, .not pref.length])[pref.length]? =
          some (.input i.val) := by simp
      rw [h0]
    · simp only [compileDeMorganAux, DeMorganFormula.eval]
      set gs := pref ++ [.input i.val, .not pref.length]
      have h1 : gs[pref.length + 1]? = some (.not pref.length) := by simp [gs]
      have h0 : gs[pref.length]? = some (.input i.val) := by simp [gs]
      rw [circuitEvalAt_eq_evalOne inp gs (pref.length + 1) (.not pref.length) h1]
      simp only [circuitEvalOne]
      have htake : (circuitValues inp (gs.take (pref.length + 1))).getD pref.length false =
          circuitEvalAt inp gs pref.length :=
        circuitEvalAt_take_eq inp gs pref.length (pref.length + 1) (Nat.lt_succ_self _)
          (by simp [gs])
      rw [htake, circuitEvalAt_eq_evalOne inp gs pref.length (.input i.val) h0]
      simp [circuitEvalOne, i.isLt]
  | and φ ψ ihφ ihψ =>
    simp only [compileDeMorganAux]
    obtain ⟨⟨suf₁, hsuf₁⟩, ho₁, hd₁, hev₁⟩ := ihφ pref
    set gs₁ := (compileDeMorganAux φ pref).1
    set o₁ := (compileDeMorganAux φ pref).2
    obtain ⟨⟨suf₂, hsuf₂⟩, ho₂, hd₂, hev₂⟩ := ihψ gs₁
    set gs₂ := (compileDeMorganAux ψ gs₁).1
    set o₂ := (compileDeMorganAux ψ gs₁).2
    have ho₁_lt₂ : o₁ < gs₂.length := by
      rw [hsuf₂, List.length_append]; omega
    refine ⟨⟨suf₁ ++ suf₂ ++ [.and o₁ o₂], by rw [hsuf₂, hsuf₁]; simp [List.append_assoc]⟩,
      by simp, ?_, fun inp => ?_⟩
    · simp only [DeMorganFormula.depth]
      unfold deMorganDepthAt
      have hgi : (gs₂ ++ [.and o₁ o₂])[gs₂.length]? = some (.and o₁ o₂) := by simp
      rw [hgi]
      simp only [ho₁_lt₂, ho₂, ↓reduceIte]
      rw [deMorganDepthAt_append_left gs₂ [.and o₁ o₂] o₁ ho₁_lt₂,
          deMorganDepthAt_append_left gs₂ [.and o₁ o₂] o₂ ho₂,
          hsuf₂, deMorganDepthAt_append_left gs₁ suf₂ o₁ ho₁, hd₁, ← hsuf₂, hd₂]
    · simp only [DeMorganFormula.eval]
      set gs := gs₂ ++ [.and o₁ o₂]
      have hgi : gs[gs₂.length]? = some (.and o₁ o₂) := by simp [gs]
      rw [circuitEvalAt_eq_evalOne inp gs gs₂.length (.and o₁ o₂) hgi]
      simp only [circuitEvalOne]
      have htake1 : (circuitValues inp (gs.take gs₂.length)).getD o₁ false =
          circuitEvalAt inp gs₂ o₁ := by
        rw [circuitEvalAt_take_eq inp gs o₁ gs₂.length ho₁_lt₂ (by simp [gs]),
            circuitEvalAt_append_left inp gs₂ [.and o₁ o₂] o₁ ho₁_lt₂]
      have htake2 : (circuitValues inp (gs.take gs₂.length)).getD o₂ false =
          circuitEvalAt inp gs₂ o₂ := by
        rw [circuitEvalAt_take_eq inp gs o₂ gs₂.length ho₂ (by simp [gs]),
            circuitEvalAt_append_left inp gs₂ [.and o₁ o₂] o₂ ho₂]
      rw [htake1, htake2, hsuf₂, circuitEvalAt_append_left inp gs₁ suf₂ o₁ ho₁,
          hev₁ inp, ← hsuf₂, hev₂ inp]
  | or φ ψ ihφ ihψ =>
    simp only [compileDeMorganAux]
    obtain ⟨⟨suf₁, hsuf₁⟩, ho₁, hd₁, hev₁⟩ := ihφ pref
    set gs₁ := (compileDeMorganAux φ pref).1
    set o₁ := (compileDeMorganAux φ pref).2
    obtain ⟨⟨suf₂, hsuf₂⟩, ho₂, hd₂, hev₂⟩ := ihψ gs₁
    set gs₂ := (compileDeMorganAux ψ gs₁).1
    set o₂ := (compileDeMorganAux ψ gs₁).2
    have ho₁_lt₂ : o₁ < gs₂.length := by
      rw [hsuf₂, List.length_append]; omega
    refine ⟨⟨suf₁ ++ suf₂ ++ [.or o₁ o₂], by rw [hsuf₂, hsuf₁]; simp [List.append_assoc]⟩,
      by simp, ?_, fun inp => ?_⟩
    · simp only [DeMorganFormula.depth]
      unfold deMorganDepthAt
      have hgi : (gs₂ ++ [.or o₁ o₂])[gs₂.length]? = some (.or o₁ o₂) := by simp
      rw [hgi]
      simp only [ho₁_lt₂, ho₂, ↓reduceIte]
      rw [deMorganDepthAt_append_left gs₂ [.or o₁ o₂] o₁ ho₁_lt₂,
          deMorganDepthAt_append_left gs₂ [.or o₁ o₂] o₂ ho₂,
          hsuf₂, deMorganDepthAt_append_left gs₁ suf₂ o₁ ho₁, hd₁, ← hsuf₂, hd₂]
    · simp only [DeMorganFormula.eval]
      set gs := gs₂ ++ [.or o₁ o₂]
      have hgi : gs[gs₂.length]? = some (.or o₁ o₂) := by simp [gs]
      rw [circuitEvalAt_eq_evalOne inp gs gs₂.length (.or o₁ o₂) hgi]
      simp only [circuitEvalOne]
      have htake1 : (circuitValues inp (gs.take gs₂.length)).getD o₁ false =
          circuitEvalAt inp gs₂ o₁ := by
        rw [circuitEvalAt_take_eq inp gs o₁ gs₂.length ho₁_lt₂ (by simp [gs]),
            circuitEvalAt_append_left inp gs₂ [.or o₁ o₂] o₁ ho₁_lt₂]
      have htake2 : (circuitValues inp (gs.take gs₂.length)).getD o₂ false =
          circuitEvalAt inp gs₂ o₂ := by
        rw [circuitEvalAt_take_eq inp gs o₂ gs₂.length ho₂ (by simp [gs]),
            circuitEvalAt_append_left inp gs₂ [.or o₁ o₂] o₂ ho₂]
      rw [htake1, htake2, hsuf₂, circuitEvalAt_append_left inp gs₁ suf₂ o₁ ho₁,
          hev₁ inp, ← hsuf₂, hev₂ inp]

/-- **Exact Straight-Line `CircuitGate` ↔ Karchmer–Wigderson Duality:**
For every `n : ℕ`, `f : (Fin n → Bool) → Bool`, and `d : ℕ`, `f` is computed by a straight-line
`CircuitGate` circuit of De Morgan depth `≤ d` if and only if the Karchmer–Wigderson search
game `KW(f)` is solved by a deterministic communication protocol of depth `≤ d`. -/
theorem circuit_kw_duality_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) :
    (∃ (gs : List CircuitGate) (out : ℕ),
      out < gs.length ∧ deMorganDepthAt gs out ≤ d ∧
      ∀ inp : Fin n → Bool, circuitEvalAt inp gs out = f inp) ↔
      (∃ P : KWProtocol n, P.depth ≤ d ∧ P.Solves f) := by
  rw [← karchmer_wigderson_iff f d]
  constructor
  · rintro ⟨gs, out, _, hdep, heval⟩
    refine ⟨circuitToDeMorganFormula gs out,
      (circuitToDeMorganFormula_depth_le gs out).trans hdep, fun inp => ?_⟩
    rw [circuitToDeMorganFormula_eval, heval]
  · rintro ⟨φ, hdep, heval⟩
    obtain ⟨_, hout, hd, hceval⟩ := compileDeMorganAux_spec φ []
    refine ⟨(compileDeMorganAux φ []).1, (compileDeMorganAux φ []).2,
      hout, hd.le.trans hdep, fun inp => ?_⟩
    rw [hceval, heval]

end CircuitBridge

end ComplexityTheory
