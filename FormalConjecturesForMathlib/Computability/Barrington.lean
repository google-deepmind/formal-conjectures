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
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Barrington's Theorem over $S_5$

This file formalizes Barrington's theorem (1989) for straight-line Boolean circuits
(`ComplexityTheory.CircuitGate`): every Boolean function computed by a circuit of
`AND`/`OR`-depth `d` is `σ`-computed (for any 5-cycle `σ ∈ Equiv.Perm (Fin 5)`) by a
width-5 permutation branching program of length at most `4 ^ d`. As a corollary,
$\mathrm{NC}^1 \subseteq \mathrm{BWBP}_5$ (`InNC1_subset_InBWBP5`).

We also include a short algebraic contrast at the end of the file: the monoid
`OrderPreservingMap w` of monotone self-maps on `Fin w` has trivial unit group
(`OrderPreservingMap.eq_one_of_isUnit`), so it is aperiodic (zero non-trivial group
content), explaining why non-solvable groups such as $S_5$ are essential for
Barrington's commutator recursion.

## Main definitions

* `ComplexityTheory.PermBP`: width-`k` permutation branching programs.
* `ComplexityTheory.gateDepthAt`: binary-gate (`and`/`or`) depth of a wire in a
  `List CircuitGate`.
* `ComplexityTheory.InNC1`: non-uniform $\mathrm{NC}^1$ (polynomial-size, $O(\log n)$-depth
  straight-line circuits).
* `ComplexityTheory.InBWBP5`: polynomial-length width-5 permutation branching programs.
* `ComplexityTheory.OrderPreservingMap`: monoid of order-preserving self-maps on `Fin w`.

## Main theorems

* `ComplexityTheory.exists_fiveCycle_commutator`: every 5-cycle in `Equiv.Perm (Fin 5)`
  is the commutator of two 5-cycles.
* `ComplexityTheory.barrington_circuit_simulation`: depth-`d` straight-line circuits
  compile to width-5 permutation branching programs of length at most `4 ^ d`.
* `ComplexityTheory.InNC1_subset_InBWBP5`: `InNC1 ⊆ InBWBP5`.
* `ComplexityTheory.OrderPreservingMap.eq_one_of_isUnit`: every unit of
  `OrderPreservingMap w` is `1`.
-/

@[expose] public section

namespace ComplexityTheory

/-! ### Width-`k` permutation branching programs -/

/-- One instruction of a width-`k` permutation branching program. -/
structure PermBPInstr (k : ℕ) where
  var : ℕ
  onFalse : Equiv.Perm (Fin k)
  onTrue : Equiv.Perm (Fin k)

/-- A width-`k` permutation branching program is a list of instructions. -/
abbrev PermBP (k : ℕ) := List (PermBPInstr k)

/-- Evaluate a single instruction against input `inp` (out-of-range wires read `false`,
matching `ComplexityTheory.circuitEvalOne`). -/
def PermBPInstr.eval {k n : ℕ} (inp : Fin n → Bool) (inst : PermBPInstr k) :
    Equiv.Perm (Fin k) :=
  if h : inst.var < n then
    if inp ⟨inst.var, h⟩ then inst.onTrue else inst.onFalse
  else
    inst.onFalse

/-- Yield of a permutation branching program, multiplying instruction permutations in order. -/
def PermBP.eval {k n : ℕ} (inp : Fin n → Bool) (P : PermBP k) : Equiv.Perm (Fin k) :=
  (P.map (PermBPInstr.eval inp)).prod

/-- `P` `σ`-computes `f` if it yields `σ` when `f inp = true` and `1` when `f inp = false`. -/
def PermBP.Computes {k n : ℕ} (P : PermBP k) (σ : Equiv.Perm (Fin k))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ inp, P.eval inp = if f inp then σ else 1

@[simp]
theorem PermBP.eval_nil {k n : ℕ} (inp : Fin n → Bool) :
    PermBP.eval inp ([] : PermBP k) = 1 := rfl

@[simp]
theorem PermBP.eval_cons {k n : ℕ} (inp : Fin n → Bool) (inst : PermBPInstr k) (P : PermBP k) :
    PermBP.eval inp (inst :: P) = inst.eval inp * P.eval inp := by
  simp [PermBP.eval]

@[simp]
theorem PermBP.eval_append {k n : ℕ} (inp : Fin n → Bool) (P Q : PermBP k) :
    PermBP.eval inp (P ++ Q) = P.eval inp * Q.eval inp := by
  simp [PermBP.eval]

/-- Invert a permutation branching program by reversing instructions and inverting permutations. -/
def PermBP.inv {k : ℕ} (P : PermBP k) : PermBP k :=
  P.reverse.map (fun inst => ⟨inst.var, inst.onFalse⁻¹, inst.onTrue⁻¹⟩)

@[simp]
theorem PermBP.length_inv {k : ℕ} (P : PermBP k) : P.inv.length = P.length := by
  simp [PermBP.inv]

theorem PermBPInstr.eval_inv {k n : ℕ} (inp : Fin n → Bool) (inst : PermBPInstr k) :
    PermBPInstr.eval inp ⟨inst.var, inst.onFalse⁻¹, inst.onTrue⁻¹⟩ = (inst.eval inp)⁻¹ := by
  unfold PermBPInstr.eval
  split_ifs <;> rfl

theorem PermBP.eval_inv {k n : ℕ} (inp : Fin n → Bool) (P : PermBP k) :
    P.inv.eval inp = (P.eval inp)⁻¹ := by
  induction P with
  | nil => simp [PermBP.inv]
  | cons inst rest ih =>
    simp [PermBP.inv, PermBP.eval_append, PermBP.eval_cons, PermBPInstr.eval_inv,
      mul_inv_rev, ← ih]

/-- Multiply the last instruction of a nonempty program on the right by `τ` (zero length overhead). -/
def PermBP.mulRight {k : ℕ} : PermBP k → Equiv.Perm (Fin k) → PermBP k
  | [], _ => []
  | [inst], τ => [⟨inst.var, inst.onFalse * τ, inst.onTrue * τ⟩]
  | inst :: x :: xs, τ => inst :: PermBP.mulRight (x :: xs) τ

@[simp]
theorem PermBP.length_mulRight {k : ℕ} (P : PermBP k) (τ : Equiv.Perm (Fin k)) :
    (P.mulRight τ).length = P.length := by
  induction P with
  | nil => rfl
  | cons inst rest ih =>
    cases rest with
    | nil => rfl
    | cons x xs =>
      simpa [PermBP.mulRight] using ih

theorem PermBPInstr.eval_mulRight {k n : ℕ} (inp : Fin n → Bool)
    (inst : PermBPInstr k) (τ : Equiv.Perm (Fin k)) :
    PermBPInstr.eval inp ⟨inst.var, inst.onFalse * τ, inst.onTrue * τ⟩ =
      inst.eval inp * τ := by
  unfold PermBPInstr.eval
  split_ifs <;> rfl

theorem PermBP.eval_mulRight {k n : ℕ} (inp : Fin n → Bool)
    (P : PermBP k) (hP : P ≠ []) (τ : Equiv.Perm (Fin k)) :
    (P.mulRight τ).eval inp = P.eval inp * τ := by
  induction P with
  | nil => exact absurd rfl hP
  | cons inst rest ih =>
    cases rest with
    | nil =>
      simp [PermBP.mulRight, PermBP.eval, PermBPInstr.eval_mulRight]
    | cons x xs =>
      simp [PermBP.mulRight, PermBP.eval_cons, ih (List.cons_ne_nil x xs), mul_assoc]

/-- Length-1 constant program. -/
def PermBP.const {k : ℕ} (b : Bool) (σ : Equiv.Perm (Fin k)) : PermBP k :=
  [⟨0, if b then σ else 1, if b then σ else 1⟩]

theorem PermBP.computes_const {k n : ℕ} (b : Bool) (σ : Equiv.Perm (Fin k)) :
    (PermBP.const b σ).Computes σ (fun _ : Fin n → Bool => b) := by
  intro inp
  simp [PermBP.const, PermBP.eval, PermBPInstr.eval]

/-- Length-1 single-variable program. -/
def PermBP.input {k : ℕ} (i : ℕ) (σ : Equiv.Perm (Fin k)) : PermBP k :=
  [⟨i, 1, σ⟩]

theorem PermBP.computes_input {k n : ℕ} (i : ℕ) (σ : Equiv.Perm (Fin k)) :
    (PermBP.input i σ).Computes σ
      (fun inp : Fin n → Bool => if h : i < n then inp ⟨i, h⟩ else false) := by
  intro inp
  by_cases h : i < n
  · simp [PermBP.input, PermBP.eval, PermBPInstr.eval, h]
  · simp [PermBP.input, PermBP.eval, PermBPInstr.eval, h]

/-- Zero-overhead negation: from a nonempty `σ⁻¹`-program for `f`, obtain a `σ`-program for `!f`. -/
theorem PermBP.computes_not {k n : ℕ} {P : PermBP k} {σ : Equiv.Perm (Fin k)}
    {f : (Fin n → Bool) → Bool} (hP : P ≠ []) (hcomp : P.Computes σ⁻¹ f) :
    (P.mulRight σ).Computes σ (fun inp => !(f inp)) := by
  intro inp
  dsimp only
  rw [PermBP.eval_mulRight inp P hP σ, hcomp inp]
  by_cases hf : f inp = true <;> simp [hf]

/-- Commutator conjunction: given `α * β * α⁻¹ * β⁻¹ = σ`, `P ++ Q ++ P.inv ++ Q.inv`
`σ`-computes `f && g`. -/
theorem PermBP.computes_and {k n : ℕ} {P Q : PermBP k} {α β σ : Equiv.Perm (Fin k)}
    {f g : (Fin n → Bool) → Bool}
    (hcomm : α * β * α⁻¹ * β⁻¹ = σ)
    (hP : P.Computes α f) (hQ : Q.Computes β g) :
    (P ++ Q ++ P.inv ++ Q.inv).Computes σ (fun inp => f inp && g inp) := by
  intro inp
  dsimp only
  simp only [PermBP.eval_append, PermBP.eval_inv, hP inp, hQ inp]
  by_cases hf : f inp = true <;> by_cases hg : g inp = true <;> simp [hf, hg, hcomm]

/-! ### Explicit 5-cycle commutator in $S_5$ -/

private def fiveCycleA : Equiv.Perm (Fin 5) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm

private def fiveCycleB : Equiv.Perm (Fin 5) :=
  ([0, 1, 3, 4, 2] : List (Fin 5)).formPerm

private def fiveCycleC : Equiv.Perm (Fin 5) :=
  ([0, 4, 1, 3, 2] : List (Fin 5)).formPerm

private theorem fiveCycle_comm_eq :
    fiveCycleA * fiveCycleB * fiveCycleA⁻¹ * fiveCycleB⁻¹ = fiveCycleC := by
  decide

private theorem fiveCycleA_cycleType : fiveCycleA.cycleType = {5} := by
  have hnd : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup := by decide
  have hlen : 2 ≤ ([0, 1, 2, 3, 4] : List (Fin 5)).length := by decide
  exact List.cycleType_formPerm hnd hlen

private theorem fiveCycleB_cycleType : fiveCycleB.cycleType = {5} := by
  have hnd : ([0, 1, 3, 4, 2] : List (Fin 5)).Nodup := by decide
  have hlen : 2 ≤ ([0, 1, 3, 4, 2] : List (Fin 5)).length := by decide
  exact List.cycleType_formPerm hnd hlen

private theorem fiveCycleC_cycleType : fiveCycleC.cycleType = {5} := by
  have hnd : ([0, 4, 1, 3, 2] : List (Fin 5)).Nodup := by decide
  have hlen : 2 ≤ ([0, 4, 1, 3, 2] : List (Fin 5)).length := by decide
  exact List.cycleType_formPerm hnd hlen

/-- Every 5-cycle in `Equiv.Perm (Fin 5)` is the commutator of two 5-cycles. -/
theorem exists_fiveCycle_commutator (σ : Equiv.Perm (Fin 5)) (hσ : σ.cycleType = {5}) :
    ∃ α β : Equiv.Perm (Fin 5),
      α.cycleType = {5} ∧ β.cycleType = {5} ∧ α * β * α⁻¹ * β⁻¹ = σ := by
  have hconj : IsConj fiveCycleC σ :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (fiveCycleC_cycleType.trans hσ.symm)
  rw [isConj_iff] at hconj
  obtain ⟨g, hg⟩ := hconj
  refine ⟨g * fiveCycleA * g⁻¹, g * fiveCycleB * g⁻¹, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.cycleType_conj, fiveCycleA_cycleType]
  · rw [Equiv.Perm.cycleType_conj, fiveCycleB_cycleType]
  · have hmul :
        (g * fiveCycleA * g⁻¹) * (g * fiveCycleB * g⁻¹) *
        (g * fiveCycleA * g⁻¹)⁻¹ * (g * fiveCycleB * g⁻¹)⁻¹ =
          g * (fiveCycleA * fiveCycleB * fiveCycleA⁻¹ * fiveCycleB⁻¹) * g⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    rw [hmul, fiveCycle_comm_eq, hg]

/-! ### Straight-line circuit evaluation and binary-gate depth -/

private theorem circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih =>
    simp [circuitValuesAux, ih]
    omega

private theorem circuitValuesAux_getD_lt {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) {i : ℕ} (hi : i < acc.length) :
    (circuitValuesAux inp acc gs).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih =>
    have hi' : i < (acc ++ [circuitEvalOne inp acc g]).length := by
      simp
      omega
    rw [circuitValuesAux, ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih =>
    simp [circuitValuesAux, ih]

private theorem circuitEvalAt_ge {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) {i : ℕ} (hi : gs.length ≤ i) :
    circuitEvalAt inp gs i = false := by
  unfold circuitEvalAt circuitValues
  have hlen : (circuitValuesAux inp [] gs).length = gs.length := by
    simpa using circuitValuesAux_length inp [] gs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private theorem circuitEvalAt_lt {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) {i : ℕ} (hi : i < gs.length) :
    circuitEvalAt inp gs i =
      circuitEvalOne inp (circuitValues inp (gs.take i)) gs[i] := by
  have hsplit : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]
    exact (List.take_append_drop i gs).symm
  unfold circuitEvalAt circuitValues
  conv_lhs => rw [hsplit]
  rw [circuitValuesAux_append, circuitValuesAux]
  set acc := circuitValuesAux inp [] (gs.take i)
  have hacc_len : acc.length = i := by
    have h1 := circuitValuesAux_length inp [] (gs.take i)
    have h2 : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    simp only [List.length_nil, zero_add, h2] at h1
    exact h1
  have hi' : i < (acc ++ [circuitEvalOne inp acc gs[i]]).length := by
    simp [hacc_len]
  rw [circuitValuesAux_getD_lt inp _ _ hi']
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacc_len, Nat.sub_self]
  rfl

private theorem circuitValues_take_getD {n : ℕ} (inp : Fin n → Bool)
    (gs : List CircuitGate) {i a : ℕ} (hi : i < gs.length) :
    (circuitValues inp (gs.take i)).getD a false =
      if a < i then circuitEvalAt inp gs a else false := by
  have hlen : (circuitValuesAux inp [] (gs.take i)).length = i := by
    have h1 := circuitValuesAux_length inp [] (gs.take i)
    have h2 : (gs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    simp only [List.length_nil, zero_add, h2] at h1
    exact h1
  split_ifs with ha
  · have hsplit : gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
    unfold circuitEvalAt circuitValues
    conv_rhs => rw [hsplit]
    rw [circuitValuesAux_append]
    exact (circuitValuesAux_getD_lt inp _ _ (by omega)).symm
  · unfold circuitValues
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- Binary-gate (`and`/`or`) depth of wire `i` in `gs` (out-of-range or backward-invalid
references evaluate to `false` at depth `0`). -/
def gateDepthAt (gs : List CircuitGate) (i : ℕ) : ℕ :=
  if hi : i < gs.length then
    match gs[i] with
    | .const _ => 0
    | .input _ => 0
    | .not a => if a < i then gateDepthAt gs a else 0
    | .and a b =>
        max (if a < i then gateDepthAt gs a else 0)
            (if b < i then gateDepthAt gs b else 0) + 1
    | .or a b =>
        max (if a < i then gateDepthAt gs a else 0)
            (if b < i then gateDepthAt gs b else 0) + 1
  else
    0

/-! ### Barrington's Theorem -/

/--
**Barrington's Theorem (1989)** for straight-line Boolean circuits:
every wire `i` of a `CircuitGate` list `gs` is `σ`-computed (for any 5-cycle `σ` in $S_5$)
by a nonempty width-5 permutation branching program of length at most `4 ^ gateDepthAt gs i`.
-/
theorem barrington_circuit_simulation {n : ℕ} (gs : List CircuitGate) (i : ℕ)
    (σ : Equiv.Perm (Fin 5)) (hσ : σ.cycleType = {5}) :
    ∃ P : PermBP 5,
      1 ≤ P.length ∧
      P.length ≤ 4 ^ gateDepthAt gs i ∧
      P.Computes σ (fun inp : Fin n → Bool => circuitEvalAt inp gs i) := by
  induction i using Nat.strong_induction_on generalizing σ with
  | h i ih =>
    by_cases hi : i < gs.length
    · have hdepth_eq : gateDepthAt gs i =
          match gs[i] with
          | .const _ => 0
          | .input _ => 0
          | .not a => if a < i then gateDepthAt gs a else 0
          | .and a b =>
              max (if a < i then gateDepthAt gs a else 0)
                  (if b < i then gateDepthAt gs b else 0) + 1
          | .or a b =>
              max (if a < i then gateDepthAt gs a else 0)
                  (if b < i then gateDepthAt gs b else 0) + 1 := by
        rw [gateDepthAt, dif_pos hi]
      cases hgi : gs[i] with
      | const b =>
        refine ⟨PermBP.const b σ, by simp [PermBP.const], by simp [PermBP.const, hdepth_eq, hgi], ?_⟩
        intro inp
        simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne]
        exact PermBP.computes_const b σ inp
      | input j =>
        refine ⟨PermBP.input j σ, by simp [PermBP.input], by simp [PermBP.input, hdepth_eq, hgi], ?_⟩
        intro inp
        simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne]
        exact PermBP.computes_input j σ inp
      | not a =>
        rw [hdepth_eq, hgi]
        by_cases ha : a < i
        · have hσ_inv : (σ⁻¹).cycleType = {5} := by
            rw [Equiv.Perm.cycleType_inv, hσ]
          obtain ⟨Pa, hPa_pos, hPa_len, hPa_comp⟩ := ih a ha σ⁻¹ hσ_inv
          have hPa_ne : Pa ≠ [] := List.ne_nil_of_length_pos (by omega)
          refine ⟨Pa.mulRight σ, by simpa using hPa_pos, by simpa [ha] using hPa_len, ?_⟩
          intro inp
          simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne,
            circuitValues_take_getD inp gs hi, if_pos ha]
          exact PermBP.computes_not hPa_ne hPa_comp inp
        · refine ⟨PermBP.const true σ, by simp [PermBP.const], by simp [PermBP.const, ha], ?_⟩
          intro inp
          simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne,
            circuitValues_take_getD inp gs hi, if_neg ha]
          simpa using PermBP.computes_const true σ inp
      | and a b =>
        rw [hdepth_eq, hgi]
        obtain ⟨α, β, hα, hβ, hcomm⟩ := exists_fiveCycle_commutator σ hσ
        have hA : ∃ Pa : PermBP 5,
            1 ≤ Pa.length ∧
            Pa.length ≤ 4 ^ (if a < i then gateDepthAt gs a else 0) ∧
            Pa.Computes α (fun inp : Fin n → Bool =>
              if a < i then circuitEvalAt inp gs a else false) := by
          by_cases ha : a < i
          · obtain ⟨Pa, h1, h2, h3⟩ := ih a ha α hα
            exact ⟨Pa, h1, by simpa [ha] using h2, by simpa [ha] using h3⟩
          · exact ⟨PermBP.const false α, by simp [PermBP.const], by simp [PermBP.const, ha],
              by simpa [ha] using PermBP.computes_const (n := n) false α⟩
        have hB : ∃ Pb : PermBP 5,
            1 ≤ Pb.length ∧
            Pb.length ≤ 4 ^ (if b < i then gateDepthAt gs b else 0) ∧
            Pb.Computes β (fun inp : Fin n → Bool =>
              if b < i then circuitEvalAt inp gs b else false) := by
          by_cases hb : b < i
          · obtain ⟨Pb, h1, h2, h3⟩ := ih b hb β hβ
            exact ⟨Pb, h1, by simpa [hb] using h2, by simpa [hb] using h3⟩
          · exact ⟨PermBP.const false β, by simp [PermBP.const], by simp [PermBP.const, hb],
              by simpa [hb] using PermBP.computes_const (n := n) false β⟩
        obtain ⟨Pa, hPa_pos, hPa_len, hPa_comp⟩ := hA
        obtain ⟨Pb, hPb_pos, hPb_len, hPb_comp⟩ := hB
        set dA := if a < i then gateDepthAt gs a else 0
        set dB := if b < i then gateDepthAt gs b else 0
        have hlen_bound : (Pa ++ Pb ++ Pa.inv ++ Pb.inv).length ≤ 4 ^ (max dA dB + 1) := by
          have h1 : 4 ^ dA ≤ 4 ^ max dA dB := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have h2 : 4 ^ dB ≤ 4 ^ max dA dB := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          simp only [List.length_append, PermBP.length_inv, Nat.pow_succ]
          omega
        refine ⟨Pa ++ Pb ++ Pa.inv ++ Pb.inv, ?_, hlen_bound, ?_⟩
        · simp only [List.length_append, PermBP.length_inv]
          omega
        · intro inp
          simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne,
            circuitValues_take_getD inp gs hi]
          exact PermBP.computes_and hcomm hPa_comp hPb_comp inp
      | or a b =>
        rw [hdepth_eq, hgi]
        have hσ_inv : (σ⁻¹).cycleType = {5} := by
          rw [Equiv.Perm.cycleType_inv, hσ]
        obtain ⟨α, β, hα, hβ, hcomm⟩ := exists_fiveCycle_commutator σ⁻¹ hσ_inv
        have hα_inv : (α⁻¹).cycleType = {5} := by rw [Equiv.Perm.cycleType_inv, hα]
        have hβ_inv : (β⁻¹).cycleType = {5} := by rw [Equiv.Perm.cycleType_inv, hβ]
        have hA : ∃ Pa : PermBP 5,
            1 ≤ Pa.length ∧
            Pa.length ≤ 4 ^ (if a < i then gateDepthAt gs a else 0) ∧
            Pa.Computes α (fun inp : Fin n → Bool =>
              !(if a < i then circuitEvalAt inp gs a else false)) := by
          by_cases ha : a < i
          · obtain ⟨Pa0, h1, h2, h3⟩ := ih a ha α⁻¹ hα_inv
            have hne : Pa0 ≠ [] := List.ne_nil_of_length_pos (by omega)
            refine ⟨Pa0.mulRight α, by simpa using h1, by simpa [ha] using h2, ?_⟩
            simpa [ha] using PermBP.computes_not hne h3
          · exact ⟨PermBP.const true α, by simp [PermBP.const], by simp [PermBP.const, ha],
              by simpa [ha] using PermBP.computes_const (n := n) true α⟩
        have hB : ∃ Pb : PermBP 5,
            1 ≤ Pb.length ∧
            Pb.length ≤ 4 ^ (if b < i then gateDepthAt gs b else 0) ∧
            Pb.Computes β (fun inp : Fin n → Bool =>
              !(if b < i then circuitEvalAt inp gs b else false)) := by
          by_cases hb : b < i
          · obtain ⟨Pb0, h1, h2, h3⟩ := ih b hb β⁻¹ hβ_inv
            have hne : Pb0 ≠ [] := List.ne_nil_of_length_pos (by omega)
            refine ⟨Pb0.mulRight β, by simpa using h1, by simpa [hb] using h2, ?_⟩
            simpa [hb] using PermBP.computes_not hne h3
          · exact ⟨PermBP.const true β, by simp [PermBP.const], by simp [PermBP.const, hb],
              by simpa [hb] using PermBP.computes_const (n := n) true β⟩
        obtain ⟨Pa, hPa_pos, hPa_len, hPa_comp⟩ := hA
        obtain ⟨Pb, hPb_pos, hPb_len, hPb_comp⟩ := hB
        set Q := Pa ++ Pb ++ Pa.inv ++ Pb.inv
        have hQ_pos : 1 ≤ Q.length := by
          simp only [Q, List.length_append, PermBP.length_inv]
          omega
        have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
        set dA := if a < i then gateDepthAt gs a else 0
        set dB := if b < i then gateDepthAt gs b else 0
        have hlen_bound : (Q.mulRight σ).length ≤ 4 ^ (max dA dB + 1) := by
          have h1 : 4 ^ dA ≤ 4 ^ max dA dB := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have h2 : 4 ^ dB ≤ 4 ^ max dA dB := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          simp only [PermBP.length_mulRight, Q, List.length_append, PermBP.length_inv, Nat.pow_succ]
          omega
        refine ⟨Q.mulRight σ, by simpa using hQ_pos, hlen_bound, ?_⟩
        intro inp
        simp only [circuitEvalAt_lt inp gs hi, hgi, circuitEvalOne,
          circuitValues_take_getD inp gs hi]
        have hQ_comp := PermBP.computes_and hcomm hPa_comp hPb_comp
        have hnot := PermBP.computes_not hQ_ne hQ_comp inp
        simpa [Bool.not_and, Bool.not_not] using hnot
    · refine ⟨PermBP.const false σ, by simp [PermBP.const], ?_, ?_⟩
      · simp [PermBP.const, gateDepthAt, hi]
      · intro inp
        simp only [circuitEvalAt_ge inp gs (Nat.le_of_not_lt hi)]
        exact PermBP.computes_const false σ inp

/-! ### Non-uniform $\mathrm{NC}^1$ and width-5 bounded-width branching programs -/

/-- Languages decided by non-uniform polynomial-size, $O(\log n)$-depth straight-line circuits
(the class $\mathrm{NC}^1$). -/
def InNC1 : DecisionComplexityClass :=
  { L |
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ n : ℕ,
      ∃ gs : List CircuitGate, ∃ out : ℕ,
        out < gs.length ∧
        gs.length ≤ q.eval n ∧
        gateDepthAt gs out ≤ c * Nat.log 2 (n + 2) ∧
        ∀ inp : Fin n → Bool, circuitEvalAt inp gs out = L (List.ofFn inp) }

/-- Languages decided by polynomial-length width-5 permutation branching programs
(with a fixed non-identity accepting permutation `σ`). -/
def InBWBP5 : DecisionComplexityClass :=
  { L |
    ∃ (q : Polynomial ℕ) (σ : Equiv.Perm (Fin 5)), σ ≠ 1 ∧ ∀ n : ℕ,
      ∃ P : PermBP 5,
        P.length ≤ q.eval n ∧
        P.Computes σ (fun inp : Fin n → Bool => L (List.ofFn inp)) }

private theorem fiveCycleA_ne_one : fiveCycleA ≠ 1 := by
  decide

/-- **Barrington's Theorem ($\mathrm{NC}^1 \subseteq \mathrm{BWBP}_5$).** -/
theorem InNC1_subset_InBWBP5 : InNC1 ⊆ InBWBP5 := by
  intro L hL
  rcases hL with ⟨_, c, hcircuit⟩
  refine ⟨(Polynomial.X + Polynomial.C 2) ^ (2 * c), fiveCycleA, fiveCycleA_ne_one, ?_⟩
  intro n
  obtain ⟨gs, out, _, _, hdepth, heval⟩ := hcircuit n
  obtain ⟨P, _, hPlen, hPcomp⟩ := barrington_circuit_simulation (n := n) gs out fiveCycleA
    fiveCycleA_cycleType
  refine ⟨P, ?_, ?_⟩
  · have hpow : 4 ^ gateDepthAt gs out ≤ (n + 2) ^ (2 * c) := by
      have h1 : 4 ^ gateDepthAt gs out ≤ 4 ^ (c * Nat.log 2 (n + 2)) :=
        Nat.pow_le_pow_right (by omega) hdepth
      have h2 : 4 ^ (c * Nat.log 2 (n + 2)) = (2 ^ Nat.log 2 (n + 2)) ^ (2 * c) := by
        calc
          4 ^ (c * Nat.log 2 (n + 2))
              = (2 ^ 2) ^ (c * Nat.log 2 (n + 2)) := by norm_num
          _ = 2 ^ (2 * (c * Nat.log 2 (n + 2))) := (Nat.pow_mul 2 2 _).symm
          _ = 2 ^ (Nat.log 2 (n + 2) * (2 * c)) := by ring_nf
          _ = (2 ^ Nat.log 2 (n + 2)) ^ (2 * c) := Nat.pow_mul 2 _ _
      have h3 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      have h4 : (2 ^ Nat.log 2 (n + 2)) ^ (2 * c) ≤ (n + 2) ^ (2 * c) :=
        Nat.pow_le_pow_left h3 (2 * c)
      omega
    have hpoly : ((Polynomial.X + Polynomial.C 2) ^ (2 * c)).eval n = (n + 2) ^ (2 * c) := by
      simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    omega
  · intro inp
    simp only [hPcomp inp, heval inp]

/-! ### Algebraic contrast: aperiodicity of the order-preserving monoid $O_w$ -/

/-- The finite transformation monoid $O_w$ of order-preserving (nondecreasing) self-maps on `Fin w`. -/
def OrderPreservingMap (w : ℕ) := { f : Fin w → Fin w // Monotone f }

instance (w : ℕ) : Fintype (OrderPreservingMap w) :=
  inferInstanceAs (Fintype { f : Fin w → Fin w // Monotone f })

instance (w : ℕ) : Monoid (OrderPreservingMap w) where
  one := ⟨id, monotone_id⟩
  mul f g := ⟨f.1 ∘ g.1, f.2.comp g.2⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

/-- Every invertible order-preserving self-map of `Fin w` is the identity, so $O_w$ has
trivial unit group (in particular, it contains no non-trivial groups and is aperiodic). -/
theorem OrderPreservingMap.eq_one_of_isUnit {w : ℕ} {f : OrderPreservingMap w}
    (hf : IsUnit f) : f = 1 := by
  rcases hf with ⟨u, rfl⟩
  have hfg : ∀ x : Fin w, u.val.1 (u.inv.1 x) = x := fun x =>
    congrFun (congrArg Subtype.val u.val_inv) x
  have hgf : ∀ x : Fin w, u.inv.1 (u.val.1 x) = x := fun x =>
    congrFun (congrArg Subtype.val u.inv_val) x
  have hstrict : StrictMono u.val.1 := by
    intro a b hab
    refine lt_of_le_of_ne (u.val.2 (le_of_lt hab)) ?_
    intro heq
    have : a = b := by
      calc a = u.inv.1 (u.val.1 a) := (hgf a).symm
        _ = u.inv.1 (u.val.1 b) := by rw [heq]
        _ = b := hgf b
    exact ne_of_lt hab this
  have hstrict_inv : StrictMono u.inv.1 := by
    intro a b hab
    refine lt_of_le_of_ne (u.inv.2 (le_of_lt hab)) ?_
    intro heq
    have : a = b := by
      calc a = u.val.1 (u.inv.1 a) := (hfg a).symm
        _ = u.val.1 (u.inv.1 b) := by rw [heq]
        _ = b := hfg b
    exact ne_of_lt hab this
  have hle_val : ∀ k : ℕ, (hk : k < w) → k ≤ (u.val.1 ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : u.val.1 ⟨k, by omega⟩ < u.val.1 ⟨k + 1, hk⟩ :=
        hstrict (by exact Nat.lt_succ_self k)
      have hprev := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
  have hle_inv : ∀ k : ℕ, (hk : k < w) → k ≤ (u.inv.1 ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : u.inv.1 ⟨k, by omega⟩ < u.inv.1 ⟨k + 1, hk⟩ :=
        hstrict_inv (by exact Nat.lt_succ_self k)
      have hprev := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
  apply Subtype.ext
  funext x
  have h1 : x.val ≤ (u.val.1 x).val := hle_val x.val x.isLt
  have h2 : (u.val.1 x).val ≤ x.val := by
    have hinv := hle_inv (u.val.1 x).val (u.val.1 x).isLt
    rw [Fin.eta, hgf x] at hinv
    exact hinv
  exact Fin.ext (le_antisymm h2 h1)

/-- The 2-state order-preserving monoid $O_2$ has exactly 3 elements (the flip-flop monoid $U_2$:
`const 0`, `id`, `const 1`). -/
theorem OrderPreservingMap.card_two : Fintype.card (OrderPreservingMap 2) = 3 := by
  decide

end ComplexityTheory
