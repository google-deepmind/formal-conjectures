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
public import FormalConjecturesForMathlib.Computability.CircuitLowerBound
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Range Avoidance (`AVOID`) and Korten's GGM-Tree Reduction

This file formalizes the Range Avoidance problem (`AVOID`) for multi-output straight-line
Boolean circuits built over `ComplexityTheory.CircuitGate`, connects it directly to the
normalized truth-table generator `ComplexityTheory.evalNormCircuit` from
`CircuitLowerBound.lean`, and proves Korten's (FOCS 2021) / Jeřábek's (2004) GGM-tree
reduction showing that any sufficiently hard Boolean truth table constructively yields an
`AVOID` witness given a preimage oracle (`CircuitInverter`).

## Main definitions

* `ComplexityTheory.MultiCircuit`: multi-output straight-line Boolean circuit over `CircuitGate`.
* `ComplexityTheory.Avoids`: `y` is outside the range of `C.eval`.
* `ComplexityTheory.HasCircuitComplexityGt`: a Boolean function requires `> s` straight-line gates.
* `ComplexityTheory.ggmTreeEval`: depth-`d` Goldreich–Goldwasser–Micali binary stretching tree.
* `ComplexityTheory.CircuitInverter`: abstract preimage oracle for a multi-output circuit.
* `ComplexityTheory.kortenTreeInvert`: bottom-up GGM tree inversion search (at most `2 ^ d - 1`
  oracle calls).

## Main theorems

* `ComplexityTheory.exists_avoids_of_lt`: Dual Pigeonhole / `AVOID` totality (`n < m`).
* `ComplexityTheory.hard_boolFun_of_not_mem_range_tt`: any missed output of a surjection onto
  normalized size-`s` circuits yields a hard Boolean function (`HasCircuitComplexityGt`).
* `ComplexityTheory.kortenTreeInvert_avoids_of_not_mem_range`: any leaf array outside the GGM
  tree range is constructively converted into an `Avoids C` witness.
* `ComplexityTheory.ggmTreeEval_small_circuit`: every GGM tree output has a small straight-line
  `CircuitGate` circuit computing its flattened truth table.
* `ComplexityTheory.avoid_of_hard_truth_table`: Korten's reduction from `AVOID` to hard truth
  tables (combining `ggmTreeEval_small_circuit` with `kortenTreeInvert_avoids_of_not_mem_range`).
-/

@[expose] public section

namespace ComplexityTheory

/-! ### Milestone 1: Multi-output circuits, `AVOID` totality, and truth-table generator bridge -/

/-- A multi-output straight-line Boolean circuit with `n` inputs and `m` outputs. -/
structure MultiCircuit (n m : ℕ) where
  gates : List CircuitGate
  outs : Fin m → ℕ
  outs_lt : ∀ j : Fin m, outs j < gates.length

/-- Evaluate a multi-output straight-line circuit on an `n`-bit input. -/
def MultiCircuit.eval {n m : ℕ} (C : MultiCircuit n m) (inp : Fin n → Bool) : Fin m → Bool :=
  fun j => circuitEvalAt inp C.gates (C.outs j)

/-- `y` is a valid Range Avoidance (`AVOID`) witness for `C` (outside the range of `C.eval`). -/
def Avoids {n m : ℕ} (C : MultiCircuit n m) (y : Fin m → Bool) : Prop :=
  ∀ x : Fin n → Bool, C.eval x ≠ y

/-- **Dual Pigeonhole / `AVOID` Totality:** every stretching circuit (`n < m`) misses at least
one output bitstring. -/
theorem exists_avoids_of_lt {n m : ℕ} (h : n < m) (C : MultiCircuit n m) :
    ∃ y : Fin m → Bool, Avoids C y := by
  have hcard : Fintype.card (Fin n → Bool) < Fintype.card (Fin m → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) h
  have hnotSurj : ¬Function.Surjective C.eval := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective _ hsurj
    omega
  rw [Function.Surjective] at hnotSurj
  push Not at hnotSurj
  exact hnotSurj

/-- A Boolean function on `n` bits has straight-line circuit complexity strictly greater than `s`. -/
def HasCircuitComplexityGt {n : ℕ} (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ (gs : List CircuitGate) (out : ℕ),
    out < gs.length → gs.length ≤ s →
    ∃ inp : Fin n → Bool, circuitEvalAt inp gs out ≠ f inp

/-- Any map surjecting onto all normalized size-`s` circuits (the truth-table generator)
produces a hard Boolean function (`HasCircuitComplexityGt f s`) from any missed output. -/
theorem hard_boolFun_of_not_mem_range_tt {n s k : ℕ}
    (decode : (Fin k → Bool) → (Fin s → NormGate n s) × Fin s)
    (hsurj : Function.Surjective decode)
    (f : (Fin n → Bool) → Bool)
    (havoid : ∀ u : Fin k → Bool, evalNormCircuit (decode u) ≠ f) :
    HasCircuitComplexityGt f s := by
  intro gs out hout hlen
  obtain ⟨c, hc⟩ := exists_normCircuit_eq (n := n) (s := s) gs out hout hlen
  obtain ⟨u, hu⟩ := hsurj c
  by_contra h
  push Not at h
  apply havoid u
  funext inp
  rw [hu, hc inp, h inp]

/-! ### Milestone 2: Korten–Jeřábek GGM-tree inversion reduction -/

/-- Split a `2 * n`-bit vector into its left and right `n`-bit halves. -/
def splitHalf {n : ℕ} (v : Fin (2 * n) → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun i => v ⟨i.val, by omega⟩, fun i => v ⟨n + i.val, by omega⟩)

/-- Concatenate two `n`-bit vectors into a `2 * n`-bit vector. -/
def joinHalf {n : ℕ} (u v : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => if h : i.val < n then u ⟨i.val, h⟩ else v ⟨i.val - n, by omega⟩

theorem splitHalf_joinHalf {n : ℕ} (u v : Fin n → Bool) :
    splitHalf (joinHalf u v) = (u, v) := by
  ext i
  · simp [splitHalf, joinHalf]
  · simp [splitHalf, joinHalf]

theorem joinHalf_splitHalf {n : ℕ} (v : Fin (2 * n) → Bool) :
    joinHalf (splitHalf v).1 (splitHalf v).2 = v := by
  funext i
  unfold joinHalf splitHalf
  dsimp only
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Full binary GGM tree of depth `d` generated by a length-doubling circuit
`C : {0,1}^n → {0,1}^{2n}`. Leaves are indexed by root-to-leaf paths `Fin d → Bool`. -/
def ggmTreeEval {n : ℕ} (C : MultiCircuit n (2 * n)) :
    (d : ℕ) → (Fin n → Bool) → ((Fin d → Bool) → Fin n → Bool)
  | 0, x, _ => x
  | d + 1, x, path =>
      let halves := splitHalf (C.eval x)
      if path 0 then ggmTreeEval C d halves.2 (fun i => path i.succ)
      else ggmTreeEval C d halves.1 (fun i => path i.succ)

/-- Abstract preimage oracle modeling the `NP` oracle in Korten's `P^NP` reduction. -/
structure CircuitInverter {n m : ℕ} (C : MultiCircuit n m) where
  invert : (Fin m → Bool) → Option (Fin n → Bool)
  spec_some : ∀ y x, invert y = some x → C.eval x = y
  spec_none : ∀ y, invert y = none → Avoids C y

/-- Bottom-up GGM tree inversion search: given a leaf array `leaves`, either finds a root
seed `Sum.inl x` generating `leaves`, or finds an explicit `AVOID` witness `Sum.inr y`
in at most `2 ^ d - 1` oracle queries. -/
def kortenTreeInvert {n : ℕ} (C : MultiCircuit n (2 * n)) (inv : CircuitInverter C) :
    (d : ℕ) → ((Fin d → Bool) → Fin n → Bool) → (Fin n → Bool) ⊕ (Fin (2 * n) → Bool)
  | 0, leaves => Sum.inl (leaves Fin.elim0)
  | d + 1, leaves =>
      match kortenTreeInvert C inv d (fun p => leaves (Fin.cons false p)) with
      | Sum.inr y => Sum.inr y
      | Sum.inl uL =>
          match kortenTreeInvert C inv d (fun p => leaves (Fin.cons true p)) with
          | Sum.inr y => Sum.inr y
          | Sum.inl uR =>
              let target := joinHalf uL uR
              match inv.invert target with
              | some root => Sum.inl root
              | none => Sum.inr target

theorem kortenTreeInvert_spec_inl {n d : ℕ} (C : MultiCircuit n (2 * n))
    (inv : CircuitInverter C) (leaves : (Fin d → Bool) → Fin n → Bool) (x : Fin n → Bool)
    (h : kortenTreeInvert C inv d leaves = Sum.inl x) :
    ggmTreeEval C d x = leaves := by
  induction d generalizing x with
  | zero =>
    simp only [kortenTreeInvert, Sum.inl.injEq] at h
    funext p
    have hp : p = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hp
    simpa [ggmTreeEval] using h.symm
  | succ d ih =>
    simp only [kortenTreeInvert] at h
    cases hL : kortenTreeInvert C inv d (fun p => leaves (Fin.cons false p)) with
    | inr y => simp [hL] at h
    | inl uL =>
      simp only [hL] at h
      cases hR : kortenTreeInvert C inv d (fun p => leaves (Fin.cons true p)) with
      | inr y => simp [hR] at h
      | inl uR =>
        simp only [hR] at h
        cases hinv : inv.invert (joinHalf uL uR) with
        | none => simp [hinv] at h
        | some root =>
          simp only [hinv, Sum.inl.injEq] at h
          subst h
          have heval : C.eval root = joinHalf uL uR := inv.spec_some _ _ hinv
          have hsplit : splitHalf (C.eval root) = (uL, uR) := by
            rw [heval, splitHalf_joinHalf]
          have hgenL : ggmTreeEval C d uL = fun p => leaves (Fin.cons false p) := ih _ _ hL
          have hgenR : ggmTreeEval C d uR = fun p => leaves (Fin.cons true p) := ih _ _ hR
          funext path
          simp only [ggmTreeEval, hsplit]
          have hcons : Fin.cons (path 0) (fun i : Fin d => path i.succ) = path := by
            funext i
            exact Fin.cases rfl (fun _ => rfl) i
          cases hp0 : path 0
          · simp only [Bool.false_eq_true, ↓reduceIte, hgenL]
            rw [← hp0, hcons]
          · simp only [↓reduceIte, hgenR]
            rw [← hp0, hcons]

theorem kortenTreeInvert_spec_inr {n d : ℕ} (C : MultiCircuit n (2 * n))
    (inv : CircuitInverter C) (leaves : (Fin d → Bool) → Fin n → Bool) (y : Fin (2 * n) → Bool)
    (h : kortenTreeInvert C inv d leaves = Sum.inr y) :
    Avoids C y := by
  induction d generalizing y with
  | zero =>
    simp [kortenTreeInvert] at h
  | succ d ih =>
    simp only [kortenTreeInvert] at h
    cases hL : kortenTreeInvert C inv d (fun p => leaves (Fin.cons false p)) with
    | inr yL =>
      simp only [hL, Sum.inr.injEq] at h
      subst h
      exact ih _ _ hL
    | inl uL =>
      simp only [hL] at h
      cases hR : kortenTreeInvert C inv d (fun p => leaves (Fin.cons true p)) with
      | inr yR =>
        simp only [hR, Sum.inr.injEq] at h
        subst h
        exact ih _ _ hR
      | inl uR =>
        simp only [hR] at h
        cases hinv : inv.invert (joinHalf uL uR) with
        | some root => simp [hinv] at h
        | none =>
          simp only [hinv, Sum.inr.injEq] at h
          subst h
          exact inv.spec_none _ hinv

/-- **Core GGM Inversion Theorem (Korten FOCS 2021):**
Every leaf assignment outside the range of `ggmTreeEval C d` is constructively converted
into an `Avoids C` witness by `kortenTreeInvert`. -/
theorem kortenTreeInvert_avoids_of_not_mem_range {n d : ℕ}
    (C : MultiCircuit n (2 * n)) (inv : CircuitInverter C)
    (leaves : (Fin d → Bool) → Fin n → Bool)
    (hmiss : ∀ x : Fin n → Bool, ggmTreeEval C d x ≠ leaves) :
    ∃ y : Fin (2 * n) → Bool,
      kortenTreeInvert C inv d leaves = Sum.inr y ∧ Avoids C y := by
  cases hres : kortenTreeInvert C inv d leaves with
  | inl x =>
    exact absurd (kortenTreeInvert_spec_inl C inv leaves x hres) (hmiss x)
  | inr y =>
    exact ⟨y, rfl, kortenTreeInvert_spec_inr C inv leaves y hres⟩

/-! ### Bit-vector indexing bijection (`Fin r → Bool` ↔ `Fin (2 ^ r)`) -/

/-- Interpret an `r`-bit vector as an index in `Fin (2 ^ r)` (MSB at index `0`). -/
def finOfBits : ∀ {r : ℕ}, (Fin r → Bool) → Fin (2 ^ r)
  | 0, _ => ⟨0, by decide⟩
  | r + 1, bits =>
      let tail := finOfBits (fun i : Fin r => bits i.succ)
      if bits 0 then ⟨2 ^ r + tail.val, by rw [Nat.pow_succ']; omega⟩
      else ⟨tail.val, by rw [Nat.pow_succ']; omega⟩

/-- Extract the `r`-bit binary representation of an index in `Fin (2 ^ r)` (MSB at index `0`). -/
def bitsOfFin : ∀ {r : ℕ}, Fin (2 ^ r) → (Fin r → Bool)
  | 0, _ => Fin.elim0
  | r + 1, idx =>
      if h : idx.val < 2 ^ r then
        Fin.cons false (bitsOfFin ⟨idx.val, h⟩)
      else
        Fin.cons true (bitsOfFin ⟨idx.val - 2 ^ r, by rw [Nat.pow_succ'] at idx; omega⟩)

theorem finOfBits_bitsOfFin : ∀ {r : ℕ} (idx : Fin (2 ^ r)), finOfBits (bitsOfFin idx) = idx
  | 0, idx => Fin.ext (by omega)
  | r + 1, idx => by
    unfold bitsOfFin
    split_ifs with h
    · have ih := finOfBits_bitsOfFin (r := r) ⟨idx.val, h⟩
      apply Fin.ext
      simp only [finOfBits, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Fin.val ih
    · have hlt : idx.val - 2 ^ r < 2 ^ r := by rw [Nat.pow_succ'] at idx; omega
      have ih := finOfBits_bitsOfFin (r := r) ⟨idx.val - 2 ^ r, hlt⟩
      apply Fin.ext
      simp only [finOfBits, Fin.cons_zero, Fin.cons_succ, ↓reduceIte]
      have hv : (finOfBits fun i : Fin r => bitsOfFin ⟨idx.val - 2 ^ r, hlt⟩ i).val =
          idx.val - 2 ^ r := congrArg Fin.val ih
      omega

theorem bitsOfFin_finOfBits : ∀ {r : ℕ} (bits : Fin r → Bool), bitsOfFin (finOfBits bits) = bits
  | 0, bits => funext fun i => Fin.elim0 i
  | r + 1, bits => by
    have ih := bitsOfFin_finOfBits (r := r) (fun i : Fin r => bits i.succ)
    unfold finOfBits
    cases hb0 : bits 0
    · simp only [Bool.false_eq_true, ↓reduceIte, bitsOfFin, Fin.is_lt, ↓reduceDIte]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hb0]
      · intro j
        simpa [Fin.eta] using congrFun ih j
    · simp only [↓reduceIte, bitsOfFin]
      have hnot : ¬(2 ^ r + (finOfBits fun i : Fin r => bits i.succ).val < 2 ^ r) := by omega
      simp only [hnot, ↓reduceDIte]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hb0]
      · intro j
        have heq :
            (⟨2 ^ r + (finOfBits fun i : Fin r => bits i.succ).val - 2 ^ r, by omega⟩ :
              Fin (2 ^ r)) = finOfBits (fun i : Fin r => bits i.succ) := by
          apply Fin.ext
          dsimp only
          omega
        simpa [heq] using congrFun ih j

/-! ### Straight-line `CircuitGate` composition and multiplexer gadgets -/

private theorem circuitValuesAux_length_ra {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih =>
    simp [circuitValuesAux, ih]
    omega

private theorem circuitValuesAux_append_ra {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem circuitValuesAux_getD_lt_ra {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) {i : ℕ} (hi : i < acc.length) :
    (circuitValuesAux inp acc gs).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hi' : i < (acc ++ [circuitEvalOne inp acc g]).length := by
      simp
      omega
    rw [circuitValuesAux, ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem circuitEvalAt_append_left {n : ℕ} (inp : Fin n → Bool)
    (gs extra : List CircuitGate) {i : ℕ} (hi : i < gs.length) :
    circuitEvalAt inp (gs ++ extra) i = circuitEvalAt inp gs i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append_ra]
  apply circuitValuesAux_getD_lt_ra
  rw [circuitValuesAux_length_ra]
  simpa using hi

/-- Adapt a `CircuitGate` from a subcircuit on `k` inputs to execute after `baseLen` earlier gates,
reading input `i < k` from existing wire `inWires ⟨i, _⟩` via the identity gate `.or w w`. -/
def adaptGate {k : ℕ} (baseLen : ℕ) (inWires : Fin k → ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => if h : i < k then .or (inWires ⟨i, h⟩) (inWires ⟨i, h⟩) else .const false
  | .not a => .not (a + baseLen)
  | .and a b => .and (a + baseLen) (b + baseLen)
  | .or a b => .or (a + baseLen) (b + baseLen)

private theorem circuitValuesAux_adapt {n k : ℕ} (inp : Fin n → Bool)
    (inWires : Fin k → ℕ) (base acc : List Bool) (gs : List CircuitGate)
    (hw : ∀ j : Fin k, inWires j < base.length) :
    let v : Fin k → Bool := fun j => base.getD (inWires j) false
    circuitValuesAux inp (base ++ acc) (gs.map (adaptGate base.length inWires)) =
      base ++ circuitValuesAux v acc gs := by
  intro v
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hgate :
        circuitEvalOne inp (base ++ acc) (adaptGate base.length inWires g) =
          circuitEvalOne v acc g := by
      have hget : ∀ a : ℕ, (base ++ acc).getD (a + base.length) false = acc.getD a false := by
        intro a
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      cases g with
      | const b => rfl
      | input i =>
        dsimp only [adaptGate]
        split_ifs with hi
        · have hw' : inWires ⟨i, hi⟩ < base.length := hw ⟨i, hi⟩
          simp only [circuitEvalOne, hi, ↓reduceDIte, v, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hw', Bool.or_self]
        · simp [circuitEvalOne, hi]
      | not a => simp only [adaptGate, circuitEvalOne, hget]
      | and a b => simp only [adaptGate, circuitEvalOne, hget]
      | or a b => simp only [adaptGate, circuitEvalOne, hget]
    simp only [List.map_cons, circuitValuesAux, hgate, List.append_assoc]
    exact ih (acc ++ [circuitEvalOne v acc g])

/-- Append a copy of `C : MultiCircuit k m` wired to `inWires` at the end of `gs`. -/
def appendMultiCircuit {k m : ℕ} (gs : List CircuitGate) (inWires : Fin k → ℕ)
    (C : MultiCircuit k m) : List CircuitGate × (Fin m → ℕ) :=
  (gs ++ C.gates.map (adaptGate gs.length inWires), fun j => C.outs j + gs.length)

private theorem appendMultiCircuit_spec {n k m : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (inWires : Fin k → ℕ) (C : MultiCircuit k m)
    (hw : ∀ j : Fin k, inWires j < gs.length) :
    let res := appendMultiCircuit gs inWires C
    res.1.length = gs.length + C.gates.length ∧
    (∀ j : Fin m, res.2 j < res.1.length) ∧
    (∀ j : Fin m, circuitEvalAt inp res.1 (res.2 j) =
      C.eval (fun i => circuitEvalAt inp gs (inWires i)) j) := by
  refine ⟨by simp [appendMultiCircuit], fun j => ?_, fun j => ?_⟩
  · have hlt := C.outs_lt j
    simp only [appendMultiCircuit, List.length_append, List.length_map]
    omega
  · unfold circuitEvalAt circuitValues MultiCircuit.eval appendMultiCircuit
    dsimp only
    rw [circuitValuesAux_append_ra]
    set base := circuitValuesAux inp [] gs
    have hbase_len : base.length = gs.length := by
      simpa using circuitValuesAux_length_ra inp [] gs
    have hw_base : ∀ i : Fin k, inWires i < base.length := fun i => by have := hw i; omega
    have hadapt :
        circuitValuesAux inp base (C.gates.map (adaptGate base.length inWires)) =
          base ++ circuitValuesAux (fun i => base.getD (inWires i) false) [] C.gates := by
      simpa using circuitValuesAux_adapt inp inWires base [] C.gates hw_base
    rw [← hbase_len, hadapt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    rfl

/-- Append a 4-gate 1-bit multiplexer computing `if sel then wR else wL` at wire `gs.length + 3`. -/
def appendMuxBit (gs : List CircuitGate) (sel wL wR : ℕ) : List CircuitGate × ℕ :=
  let b := gs.length
  (gs ++ [.not sel, .and b wL, .and sel wR, .or (b + 1) (b + 2)], b + 3)

private theorem appendMuxBit_spec {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) (sel wL wR : ℕ)
    (hsel : sel < gs.length) (hwL : wL < gs.length) (hwR : wR < gs.length) :
    let res := appendMuxBit gs sel wL wR
    res.1.length = gs.length + 4 ∧
    res.2 < res.1.length ∧
    (∀ i < gs.length, circuitEvalAt inp res.1 i = circuitEvalAt inp gs i) ∧
    circuitEvalAt inp res.1 res.2 =
      if circuitEvalAt inp gs sel then circuitEvalAt inp gs wR else circuitEvalAt inp gs wL := by
  refine ⟨by simp [appendMuxBit], by simp [appendMuxBit],
    fun i hi => circuitEvalAt_append_left inp gs _ hi, ?_⟩
  unfold appendMuxBit circuitEvalAt circuitValues
  dsimp only
  rw [circuitValuesAux_append_ra]
  set base := circuitValuesAux inp [] gs
  have hlen : base.length = gs.length := by
    simpa using circuitValuesAux_length_ra inp [] gs
  simp only [circuitValuesAux]
  set s := base.getD sel false
  set l := base.getD wL false
  set r := base.getD wR false
  have h1 : (base ++ [!s]).getD gs.length false = !s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  have h2 : (base ++ [!s]).getD wL false = l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
  have h3 : (base ++ [!s] ++ [!s && l]).getD sel false = s := by
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
  have h4 : (base ++ [!s] ++ [!s && l]).getD wR false = r := by
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
  have h5 : (base ++ [!s] ++ [!s && l] ++ [s && r]).getD (gs.length + 1) false = (!s && l) := by
    rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen]
    simp
  have h6 : (base ++ [!s] ++ [!s && l] ++ [s && r]).getD (gs.length + 2) false = (s && r) := by
    rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen]
    simp
  have hg1 : circuitEvalOne inp base (.not sel) = !s := rfl
  have hg2 : circuitEvalOne inp (base ++ [!s]) (.and gs.length wL) = (!s && l) := by
    simp only [circuitEvalOne, h1, h2]
  have hg3 : circuitEvalOne inp (base ++ [!s] ++ [!s && l]) (.and sel wR) = (s && r) := by
    simp only [circuitEvalOne, h3, h4]
  have hg4 : circuitEvalOne inp (base ++ [!s] ++ [!s && l] ++ [s && r])
      (.or (gs.length + 1) (gs.length + 2)) = ((!s && l) || (s && r)) := by
    simp only [circuitEvalOne, h5, h6]
  rw [hg1, hg2, hg3, hg4]
  have hfin :
      (base ++ [!s] ++ [!s && l] ++ [s && r] ++ [(!s && l) || (s && r)]).getD (gs.length + 3)
        false = ((!s && l) || (s && r)) := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen]
    simp
  rw [hfin]
  cases s <;> cases l <;> cases r <;> rfl

/-- Append `k` 1-bit multiplexers selecting elementwise between `wL` and `wR` using `sel`. -/
def appendMuxVec : ∀ (k : ℕ), List CircuitGate → ℕ → (Fin k → ℕ) → (Fin k → ℕ) →
    List CircuitGate × (Fin k → ℕ)
  | 0, gs, _, _, _ => (gs, Fin.elim0)
  | k + 1, gs, sel, wL, wR =>
      let (gs1, wRest) := appendMuxVec k gs sel (fun i => wL i.castSucc) (fun i => wR i.castSucc)
      let (gs2, wLast) := appendMuxBit gs1 sel (wL (Fin.last k)) (wR (Fin.last k))
      (gs2, Fin.snoc wRest wLast)

private theorem appendMuxVec_spec {n : ℕ} (inp : Fin n → Bool) :
    ∀ (k : ℕ) (gs : List CircuitGate) (sel : ℕ) (wL wR : Fin k → ℕ),
      sel < gs.length → (∀ j, wL j < gs.length) → (∀ j, wR j < gs.length) →
      let res := appendMuxVec k gs sel wL wR
      res.1.length = gs.length + 4 * k ∧
      (∀ j : Fin k, res.2 j < res.1.length) ∧
      (∀ i < gs.length, circuitEvalAt inp res.1 i = circuitEvalAt inp gs i) ∧
      (∀ j : Fin k, circuitEvalAt inp res.1 (res.2 j) =
        if circuitEvalAt inp gs sel then circuitEvalAt inp gs (wR j)
        else circuitEvalAt inp gs (wL j))
  | 0, gs, _, _, _, _, _, _ =>
    ⟨by simp [appendMuxVec], fun j => Fin.elim0 j, fun _ _ => rfl, fun j => Fin.elim0 j⟩
  | k + 1, gs, sel, wL, wR, hsel, hwL, hwR => by
    let res1 := appendMuxVec k gs sel (fun i => wL i.castSucc) (fun i => wR i.castSucc)
    have ih := appendMuxVec_spec inp k gs sel (fun i => wL i.castSucc) (fun i => wR i.castSucc)
      hsel (fun i => hwL i.castSucc) (fun i => hwR i.castSucc)
    obtain ⟨hlen1, hw1, hpres1, heval1⟩ := ih
    have hlen1' : res1.1.length = gs.length + 4 * k := hlen1
    have hsel1 : sel < res1.1.length := by omega
    have hwL1 : wL (Fin.last k) < res1.1.length := by have := hwL (Fin.last k); omega
    have hwR1 : wR (Fin.last k) < res1.1.length := by have := hwR (Fin.last k); omega
    let res2 := appendMuxBit res1.1 sel (wL (Fin.last k)) (wR (Fin.last k))
    have hbit := appendMuxBit_spec inp res1.1 sel (wL (Fin.last k)) (wR (Fin.last k))
      hsel1 hwL1 hwR1
    obtain ⟨hlen2, hw2, hpres2, heval2⟩ := hbit
    have hlen2' : res2.1.length = res1.1.length + 4 := hlen2
    refine ⟨?_, ?_, ?_, ?_⟩
    · change res2.1.length = gs.length + 4 * (k + 1)
      omega
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [appendMuxVec, Fin.snoc_last] using hw2
      · intro i
        simp only [appendMuxVec, Fin.snoc_castSucc]
        have hi1 : res1.2 i < res1.1.length := hw1 i
        change res1.2 i < res2.1.length
        omega
    · intro i hi
      change circuitEvalAt inp res2.1 i = circuitEvalAt inp gs i
      rw [hpres2 i (by omega), hpres1 i hi]
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [appendMuxVec, Fin.snoc_last]
        rw [heval2, hpres1 sel hsel, hpres1 (wL (Fin.last k)) (hwL (Fin.last k)),
          hpres1 (wR (Fin.last k)) (hwR (Fin.last k))]
      · intro i
        simp only [appendMuxVec, Fin.snoc_castSucc]
        rw [hpres2 (res1.2 i) (hw1 i), heval1 i]

/-! ### Circuit construction for GGM path traversal and leaf bit selection -/

/-- Append `d` sequential GGM evaluation steps reading path bits from input wires `off, ..., off+d-1`. -/
def appendGGMSteps {k : ℕ} (C : MultiCircuit k (2 * k)) :
    (off d : ℕ) → List CircuitGate → (Fin k → ℕ) → List CircuitGate × (Fin k → ℕ)
  | _, 0, gs, stateWires => (gs, stateWires)
  | off, d + 1, gs, stateWires =>
      let selWire := gs.length
      let gs1 := gs ++ [.input off]
      let (gs2, outWires) := appendMultiCircuit gs1 stateWires C
      let wL : Fin k → ℕ := fun i => outWires ⟨i.val, by omega⟩
      let wR : Fin k → ℕ := fun i => outWires ⟨k + i.val, by omega⟩
      let (gs3, nextWires) := appendMuxVec k gs2 selWire wL wR
      appendGGMSteps C (off + 1) d gs3 nextWires

private theorem appendGGMSteps_spec {n k : ℕ} (inp : Fin n → Bool)
    (C : MultiCircuit k (2 * k)) :
    ∀ (off d : ℕ) (gs : List CircuitGate) (stateWires : Fin k → ℕ)
      (hoff : off + d ≤ n),
      (∀ j : Fin k, stateWires j < gs.length) →
      let res := appendGGMSteps C off d gs stateWires
      res.1.length = gs.length + d * (1 + C.gates.length + 4 * k) ∧
      (∀ j : Fin k, res.2 j < res.1.length) ∧
      (∀ j : Fin k, circuitEvalAt inp res.1 (res.2 j) =
        ggmTreeEval C d (fun i => circuitEvalAt inp gs (stateWires i))
          (fun p => inp ⟨off + p.val, by omega⟩) j)
  | _, 0, gs, stateWires, _, hw =>
    ⟨by simp [appendGGMSteps], hw, fun _ => rfl⟩
  | off, d + 1, gs, stateWires, hoff, hw => by
    let selWire := gs.length
    let gs1 := gs ++ [.input off]
    have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
    have hsel_lt : selWire < gs1.length := by omega
    have hsel_eval : circuitEvalAt inp gs1 selWire = inp ⟨off, by omega⟩ := by
      unfold circuitEvalAt circuitValues
      rw [circuitValuesAux_append_ra, circuitValuesAux, circuitValuesAux]
      set base := circuitValuesAux inp [] gs
      have hbl : base.length = gs.length := by simpa using circuitValuesAux_length_ra inp [] gs
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbl, Nat.sub_self]
      have hlt : off < n := by omega
      simp [circuitEvalOne, hlt]
    have hw1 : ∀ j : Fin k, stateWires j < gs1.length := fun j => by have := hw j; omega
    let res2 := appendMultiCircuit gs1 stateWires C
    have hmc := appendMultiCircuit_spec inp gs1 stateWires C hw1
    obtain ⟨hlen2, hw2, heval2⟩ := hmc
    have hlen2' : res2.1.length = gs1.length + C.gates.length := hlen2
    have hsel2 : selWire < res2.1.length := by omega
    have hsel2_eval : circuitEvalAt inp res2.1 selWire = inp ⟨off, by omega⟩ := by
      have := circuitEvalAt_append_left inp gs1 (C.gates.map (adaptGate gs1.length stateWires)) hsel_lt
      simpa [res2, appendMultiCircuit, hsel_eval] using this
    let wL : Fin k → ℕ := fun i => res2.2 ⟨i.val, by omega⟩
    let wR : Fin k → ℕ := fun i => res2.2 ⟨k + i.val, by omega⟩
    have hwL2 : ∀ i : Fin k, wL i < res2.1.length := fun i => hw2 ⟨i.val, by omega⟩
    have hwR2 : ∀ i : Fin k, wR i < res2.1.length := fun i => hw2 ⟨k + i.val, by omega⟩
    let res3 := appendMuxVec k res2.1 selWire wL wR
    have hmux := appendMuxVec_spec inp k res2.1 selWire wL wR hsel2 hwL2 hwR2
    obtain ⟨hlen3, hw3, _, heval3⟩ := hmux
    have ih := appendGGMSteps_spec inp C (off + 1) d res3.1 res3.2 (by omega) hw3
    obtain ⟨hlen_f, hw_f, heval_f⟩ := ih
    refine ⟨?_, hw_f, ?_⟩
    · simp only [appendGGMSteps]
      rw [hlen_f, hlen3, hlen2, hgs1_len, Nat.add_mul, Nat.one_mul]
      omega
    · intro j
      simp only [appendGGMSteps]
      rw [heval_f j]
      have hnext :
          (fun i => circuitEvalAt inp res3.1 (res3.2 i)) =
            let halves := splitHalf (C.eval (fun i => circuitEvalAt inp gs (stateWires i)))
            if inp ⟨off, by omega⟩ then halves.2 else halves.1 := by
        funext i
        rw [heval3 i, hsel2_eval]
        have hst :
            (fun m => circuitEvalAt inp gs1 (stateWires m)) =
              (fun m => circuitEvalAt inp gs (stateWires m)) := by
          funext m
          exact circuitEvalAt_append_left inp gs [.input off] (hw m)
        have hL_eq : circuitEvalAt inp res2.1 (wL i) =
            (splitHalf (C.eval (fun m => circuitEvalAt inp gs (stateWires m)))).1 i := by
          simpa [wL, splitHalf, hst] using heval2 ⟨i.val, by omega⟩
        have hR_eq : circuitEvalAt inp res2.1 (wR i) =
            (splitHalf (C.eval (fun m => circuitEvalAt inp gs (stateWires m)))).2 i := by
          simpa [wR, splitHalf, hst] using heval2 ⟨k + i.val, by omega⟩
        cases hbit : inp ⟨off, by omega⟩ <;> simp [hL_eq, hR_eq]
      rw [hnext]
      simp only [ggmTreeEval]
      have hpath0 : (⟨off + (0 : Fin (d + 1)).val, by omega⟩ : Fin n) = ⟨off, by omega⟩ :=
        Fin.ext (by simp)
      have hpathS :
          (fun p : Fin d => inp ⟨off + 1 + p.val, by omega⟩) =
            (fun p : Fin d => inp ⟨off + p.succ.val, by omega⟩) := by
        funext p
        congr 1
        apply Fin.ext
        dsimp only [Fin.val_succ]
        omega
      rw [hpath0, hpathS]
      cases inp ⟨off, by omega⟩ <;> rfl

/-- Append a binary multiplexer tree selecting wire `wires (finOfBits idx)` using `r` input bits
at positions `off, ..., off + r - 1`. -/
def appendSelectTree : ∀ (r : ℕ), ℕ → List CircuitGate → (Fin (2 ^ r) → ℕ) →
    List CircuitGate × ℕ
  | 0, _, gs, wires => (gs, wires ⟨0, by decide⟩)
  | r + 1, off, gs, wires =>
      let selWire := gs.length
      let gs1 := gs ++ [.input off]
      let wL : Fin (2 ^ r) → ℕ := fun i => wires ⟨i.val, by rw [Nat.pow_succ']; omega⟩
      let wR : Fin (2 ^ r) → ℕ := fun i => wires ⟨2 ^ r + i.val, by rw [Nat.pow_succ']; omega⟩
      let (gs2, midWires) := appendMuxVec (2 ^ r) gs1 selWire wL wR
      appendSelectTree r (off + 1) gs2 midWires

private theorem appendSelectTree_spec {n : ℕ} (inp : Fin n → Bool) :
    ∀ (r off : ℕ) (gs : List CircuitGate) (wires : Fin (2 ^ r) → ℕ)
      (hoff : off + r ≤ n),
      (∀ j : Fin (2 ^ r), wires j < gs.length) →
      let res := appendSelectTree r off gs wires
      res.1.length ≤ gs.length + 5 * 2 ^ r ∧
      res.2 < res.1.length ∧
      circuitEvalAt inp res.1 res.2 =
        circuitEvalAt inp gs (wires (finOfBits (fun i : Fin r => inp ⟨off + i.val, by omega⟩)))
  | 0, _, gs, wires, _, hw =>
    ⟨by simp [appendSelectTree], hw ⟨0, by decide⟩, rfl⟩
  | r + 1, off, gs, wires, hoff, hw => by
    let selWire := gs.length
    let gs1 := gs ++ [.input off]
    have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
    have hsel_lt : selWire < gs1.length := by omega
    have hsel_eval : circuitEvalAt inp gs1 selWire = inp ⟨off, by omega⟩ := by
      unfold circuitEvalAt circuitValues
      rw [circuitValuesAux_append_ra, circuitValuesAux, circuitValuesAux]
      set base := circuitValuesAux inp [] gs
      have hbl : base.length = gs.length := by simpa using circuitValuesAux_length_ra inp [] gs
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbl, Nat.sub_self]
      have hlt : off < n := by omega
      simp [circuitEvalOne, hlt]
    let wL : Fin (2 ^ r) → ℕ := fun i => wires ⟨i.val, by rw [Nat.pow_succ']; omega⟩
    let wR : Fin (2 ^ r) → ℕ := fun i => wires ⟨2 ^ r + i.val, by rw [Nat.pow_succ']; omega⟩
    have hwL1 : ∀ i : Fin (2 ^ r), wL i < gs1.length := fun i => by
      have := hw ⟨i.val, by rw [Nat.pow_succ']; omega⟩; dsimp only [wL]; omega
    have hwR1 : ∀ i : Fin (2 ^ r), wR i < gs1.length := fun i => by
      have := hw ⟨2 ^ r + i.val, by rw [Nat.pow_succ']; omega⟩; dsimp only [wR]; omega
    let res2 := appendMuxVec (2 ^ r) gs1 selWire wL wR
    have hmux := appendMuxVec_spec inp (2 ^ r) gs1 selWire wL wR hsel_lt hwL1 hwR1
    obtain ⟨hlen2, hw2, _, heval2⟩ := hmux
    have hlen2' : res2.1.length = gs1.length + 4 * 2 ^ r := hlen2
    have ih := appendSelectTree_spec inp r (off + 1) res2.1 res2.2 (by omega) hw2
    obtain ⟨hlen_f, hw_f, heval_f⟩ := ih
    refine ⟨?_, hw_f, ?_⟩
    · change (appendSelectTree r (off + 1) res2.1 res2.2).1.length ≤ gs.length + 5 * 2 ^ (r + 1)
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      have hsucc : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ']
      omega
    · simp only [appendSelectTree]
      rw [heval_f, heval2, hsel_eval]
      have hidxS :
          (fun i : Fin r => inp ⟨off + 1 + i.val, by omega⟩) =
            (fun i : Fin r => inp ⟨off + i.succ.val, by omega⟩) := by
        funext i
        congr 1
        apply Fin.ext
        dsimp only [Fin.val_succ]
        omega
      have hidx0 : (⟨off + (0 : Fin (r + 1)).val, by omega⟩ : Fin n) = ⟨off, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidxS]
      have hL_pres : ∀ i : Fin (2 ^ r), circuitEvalAt inp gs1 (wL i) = circuitEvalAt inp gs (wL i) :=
        fun i => circuitEvalAt_append_left inp gs [.input off] (hw ⟨i.val, by rw [Nat.pow_succ']; omega⟩)
      have hR_pres : ∀ i : Fin (2 ^ r), circuitEvalAt inp gs1 (wR i) = circuitEvalAt inp gs (wR i) :=
        fun i => circuitEvalAt_append_left inp gs [.input off] (hw ⟨2 ^ r + i.val, by rw [Nat.pow_succ']; omega⟩)
      simp only [finOfBits, hidx0]
      cases inp ⟨off, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hL_pres]
        rfl
      · simp only [↓reduceIte, hR_pres]
        rfl

private theorem circuitValues_constList {n k : ℕ} (inp : Fin n → Bool) (x : Fin k → Bool) :
    ∀ j : Fin k, circuitEvalAt inp (List.ofFn fun i : Fin k => CircuitGate.const (x i)) j.val = x j := by
  have haux : ∀ (acc : List Bool) (bs : List Bool),
      circuitValuesAux inp acc (bs.map CircuitGate.const) = acc ++ bs := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp [circuitValuesAux]
    | cons b rest ih =>
      simp only [List.map_cons, circuitValuesAux, circuitEvalOne, ih, List.append_assoc,
        List.cons_append, List.nil_append]
  intro j
  unfold circuitEvalAt circuitValues
  have hmap : (List.ofFn fun i : Fin k => CircuitGate.const (x i)) =
      (List.ofFn x).map CircuitGate.const := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, haux [] (List.ofFn x), List.nil_append]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- **Circuit-Complexity Upper Bound on GGM Leaves:**
Every output of `ggmTreeEval C d` (with `n = 2 ^ r`) has a straight-line `CircuitGate` circuit
of size at most `(d + 1) * (C.gates.length + 10 * 2 ^ r) + 4 * 2 ^ r` computing
`(path, idx) ↦ ggmTreeEval C d x path (finOfBits idx)`. -/
theorem ggmTreeEval_small_circuit {r d : ℕ}
    (C : MultiCircuit (2 ^ r) (2 * 2 ^ r)) (x : Fin (2 ^ r) → Bool) :
    ∃ (gs : List CircuitGate) (out : ℕ),
      out < gs.length ∧
      gs.length ≤ (d + 1) * (C.gates.length + 10 * 2 ^ r) + 4 * 2 ^ r ∧
      ∀ (path : Fin d → Bool) (idx : Fin r → Bool),
        circuitEvalAt (Fin.append path idx) gs out =
          ggmTreeEval C d x path (finOfBits idx) := by
  let gs0 : List CircuitGate := List.ofFn fun i : Fin (2 ^ r) => CircuitGate.const (x i)
  have hlen0 : gs0.length = 2 ^ r := by simp [gs0]
  let initWires : Fin (2 ^ r) → ℕ := fun i => i.val
  have hw0 : ∀ j : Fin (2 ^ r), initWires j < gs0.length := fun j => by
    simp only [initWires, hlen0]; exact j.isLt
  let resGGM := appendGGMSteps C 0 d gs0 initWires
  have hlenGGM : resGGM.1.length = 2 ^ r + d * (1 + C.gates.length + 4 * 2 ^ r) := by
    have h := (appendGGMSteps_spec (fun _ : Fin (d + r) => false) C 0 d gs0 initWires
      (by omega) hw0).1
    simpa [resGGM, hlen0] using h
  have hwGGM : ∀ j : Fin (2 ^ r), resGGM.2 j < resGGM.1.length :=
    (appendGGMSteps_spec (fun _ : Fin (d + r) => false) C 0 d gs0 initWires (by omega) hw0).2.1
  let resSel := appendSelectTree r d resGGM.1 resGGM.2
  have hsel0 := appendSelectTree_spec (fun _ : Fin (d + r) => false) r d resGGM.1 resGGM.2
    (by omega) hwGGM
  refine ⟨resSel.1, resSel.2, hsel0.2.1, ?_, ?_⟩
  · have h1 : resSel.1.length ≤ resGGM.1.length + 5 * 2 ^ r := hsel0.1
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    have hbound :
        2 ^ r + d * (1 + C.gates.length + 4 * 2 ^ r) + 5 * 2 ^ r ≤
          (d + 1) * (C.gates.length + 10 * 2 ^ r) + 4 * 2 ^ r := by
      have hmul1 : d * (1 + C.gates.length + 4 * 2 ^ r) ≤ d * (C.gates.length + 10 * 2 ^ r) :=
        Nat.mul_le_mul_left d (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  · intro path idx
    let inp : Fin (d + r) → Bool := Fin.append path idx
    have hggm := (appendGGMSteps_spec inp C 0 d gs0 initWires (by omega) hw0).2.2
    have hsel := (appendSelectTree_spec inp r d resGGM.1 resGGM.2 (by omega) hwGGM).2.2
    rw [hsel, hggm]
    have hinit : (fun i : Fin (2 ^ r) => circuitEvalAt inp gs0 (initWires i)) = x := by
      funext i
      exact circuitValues_constList inp x i
    have hpath : (fun p : Fin d => inp ⟨0 + p.val, by omega⟩) = path := by
      funext p
      simp only [inp, zero_add]
      exact Fin.append_left path idx p
    have hidx : (fun i : Fin r => inp ⟨d + i.val, by omega⟩) = idx := by
      funext i
      simp only [inp]
      exact Fin.append_right path idx i
    rw [hinit, hpath, hidx]

/-- **Korten's Reduction (FOCS 2021) — `AVOID` Reduces to Hard Truth Tables:**
Given any length-doubling circuit `C : {0,1}^{2^r} → {0,1}^{2·2^r}`, a preimage oracle
`CircuitInverter C`, and any Boolean function `f` on `d + r` bits whose straight-line circuit
complexity exceeds `(d + 1) * (C.gates.length + 10 * 2 ^ r) + 4 * 2 ^ r` (such as a witness
of Shannon's `exists_hard_boolFun_of_card_lt`), `kortenTreeInvert` constructively produces
a string `y` satisfying `Avoids C y`. -/
theorem avoid_of_hard_truth_table {r d : ℕ}
    (C : MultiCircuit (2 ^ r) (2 * 2 ^ r)) (inv : CircuitInverter C)
    (f : (Fin (d + r) → Bool) → Bool)
    (hhard : HasCircuitComplexityGt f ((d + 1) * (C.gates.length + 10 * 2 ^ r) + 4 * 2 ^ r)) :
    ∃ y : Fin (2 * 2 ^ r) → Bool, Avoids C y := by
  let leaves : (Fin d → Bool) → Fin (2 ^ r) → Bool :=
    fun path j => f (Fin.append path (bitsOfFin j))
  have hmiss : ∀ x : Fin (2 ^ r) → Bool, ggmTreeEval C d x ≠ leaves := by
    intro x hxeq
    obtain ⟨gs, out, hout, hlen, heval⟩ := ggmTreeEval_small_circuit C x
    obtain ⟨w, hw⟩ := hhard gs out hout hlen
    apply hw
    let path : Fin d → Bool := fun i => w ⟨i.val, by omega⟩
    let idx : Fin r → Bool := fun j => w ⟨d + j.val, by omega⟩
    have hw_eq : Fin.append path idx = w := by
      funext k
      by_cases hk : k.val < d
      · have hk' : k = Fin.castAdd r ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk', Fin.append_left]
        rfl
      · have hk' : k = Fin.natAdd d ⟨k.val - d, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk', Fin.append_right]
        rfl
    rw [← hw_eq, heval path idx, hxeq]
    simp [leaves, bitsOfFin_finOfBits]
  obtain ⟨y, _, havoid⟩ := kortenTreeInvert_avoids_of_not_mem_range C inv leaves hmiss
  exact ⟨y, havoid⟩

end ComplexityTheory
