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
public import FormalConjecturesForMathlib.Computability.RangeAvoidance
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local `NC⁰_d` Maps, Siegenthaler's Resilience–Degree Trade-off, and Monotone Permutations

Formalizes Goldreich's `d`-local (`NC⁰_d`) hypergraph-predicate maps, compiles them directly into
`ComplexityTheory.MultiCircuit` from `RangeAvoidance.lean` (bridging local PRG/OWF candidates to
`AVOID`), proves Siegenthaler's Resilience–Degree Trade-off (1984) certifying why Goldreich's
canonical predicate `P₅(x₁..x₅) = x₁ ⊕ x₂ ⊕ x₃ ⊕ (x₄ ∧ x₅)` hits the exact locality-5 optimality
cliff, and proves that every monotone bijection on `{0, 1}ⁿ` is a coordinate permutation
(certifying why One-Way Permutations cannot be monotone, cf. Guo–Malkin–Oliveira–Rosen, TCC 2015).

## Main results

* `ComplexityTheory.LocalMap.exists_multiCircuit`: Every `d`-local map `G : {0, 1}ⁿ → {0, 1}ᵐ`
  compiles to a `MultiCircuit n m` of exact gate count `m * (6 * 2ᵈ - 5)`.
* `ComplexityTheory.LocalMap.exists_avoids_of_lt`: Every stretching `d`-local map (`n < m`)
  admits an `Avoids` witness on its compiled `MultiCircuit` (and directly on `G.eval`).
* `ComplexityTheory.card_true_subcube_of_isResilient`: Any `t`-resilient `d`-ary predicate is
  perfectly balanced on every `(d - t)`-dimensional subcube.
* `ComplexityTheory.siegenthaler_bound`: **Siegenthaler's Theorem (1984)** — every `t`-resilient
  `d`-ary Boolean predicate with `t + 2 ≤ d` has `𝔽₂`-algebraic degree at most `d - t - 1`.
* `ComplexityTheory.locality4_twoResilient_isAffine`: Every 2-resilient 4-ary predicate is affine.
* `ComplexityTheory.goldreichP5_optimal`: Goldreich's `P₅` is 2-resilient and has `𝔽₂`-algebraic
  degree exactly 2, attaining equality in Siegenthaler's bound at `d = 5`.
* `ComplexityTheory.monotone_bijection_is_perm`: Every monotone bijection on `{0, 1}ⁿ` preserves
  Hamming weight and is a coordinate permutation `x ↦ x ∘ π⁻¹`.
-/

@[expose] public section

namespace ComplexityTheory

section LocalMapsAndAvoid

/-- A `d`-local Boolean map (`NC⁰_d` / Goldreich hypergraph-predicate map) from `n` input bits
to `m` output bits: output bit `j` depends only on the `d` input coordinates `nbhd j 0 .. d - 1`
via predicate `pred j`. -/
structure LocalMap (n m d : ℕ) where
  nbhd : Fin m → Fin d → Fin n
  pred : Fin m → (Fin d → Bool) → Bool

/-- Evaluate a `d`-local map on `x : Fin n → Bool`. -/
def LocalMap.eval {n m d : ℕ} (G : LocalMap n m d) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => G.pred j (fun k => x (G.nbhd j k))

/-- Goldreich's uniform-predicate map `f_{G, P}` applying a single `d`-ary predicate `P` to each
hyperedge `nbhd j`. -/
def LocalMap.ofUniformPred {n m d : ℕ}
    (nbhd : Fin m → Fin d → Fin n) (P : (Fin d → Bool) → Bool) : LocalMap n m d :=
  ⟨nbhd, fun _ => P⟩

/-- Goldreich–MST canonical locality-5 predicate
`P₅(x₀, x₁, x₂, x₃, x₄) = x₀ ⊕ x₁ ⊕ x₂ ⊕ (x₃ ∧ x₄)`. -/
def goldreichP5 (v : Fin 5 → Bool) : Bool :=
  xor (xor (v 0) (v 1)) (xor (v 2) (v 3 && v 4))

/-- Shift internal wire references of a gate by `off`, leaving `.const` and `.input` intact. -/
def shiftGateLocal (off : ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => .input i
  | .not a => .not (a + off)
  | .and a b => .and (a + off) (b + off)
  | .or a b => .or (a + off) (b + off)

private lemma circuitValuesAux_length_local {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
      simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private lemma circuitValuesAux_append_local {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs extra : List CircuitGate) :
    circuitValuesAux inp acc (gs ++ extra) =
      circuitValuesAux inp (circuitValuesAux inp acc gs) extra := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih _

private lemma circuitValuesAux_getD_prefix_local {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) (i : ℕ) (hi : i < acc.length) :
    (circuitValuesAux inp acc gs).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [circuitEvalOne inp acc g]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [circuitValuesAux, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma circuitEvalAt_append_left_local {n : ℕ} (inp : Fin n → Bool)
    (gs extra : List CircuitGate) (i : ℕ) (hi : i < gs.length) :
    circuitEvalAt inp (gs ++ extra) i = circuitEvalAt inp gs i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append_local]
  apply circuitValuesAux_getD_prefix_local
  rw [circuitValuesAux_length_local]
  simpa using hi

private lemma circuitEvalOne_shiftGate_local {n : ℕ} (inp : Fin n → Bool) (pref acc : List Bool)
    (g : CircuitGate) :
    circuitEvalOne inp (pref ++ acc) (shiftGateLocal pref.length g) = circuitEvalOne inp acc g := by
  have hget : ∀ a : ℕ, (pref ++ acc)[a + pref.length]?.getD false = acc[a]?.getD false := by
    intro a
    rw [List.getElem?_append_right (by omega)]
    simp
  cases g with
  | const b => rfl
  | input i => rfl
  | not a => simp [shiftGateLocal, circuitEvalOne, hget]
  | and a b => simp [shiftGateLocal, circuitEvalOne, hget]
  | or a b => simp [shiftGateLocal, circuitEvalOne, hget]

private lemma circuitValuesAux_shift_local {n : ℕ} (inp : Fin n → Bool) (pref : List Bool) :
    ∀ (acc : List Bool) (gs : List CircuitGate),
      circuitValuesAux inp (pref ++ acc) (gs.map (shiftGateLocal pref.length)) =
        pref ++ circuitValuesAux inp acc gs := by
  intro acc gs
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, circuitValuesAux, circuitEvalOne_shiftGate_local, List.append_assoc]
      exact ih _

private lemma circuitEvalAt_append_shift_local {n : ℕ} (inp : Fin n → Bool)
    (gs₁ gs₂ : List CircuitGate) (i : ℕ) :
    circuitEvalAt inp (gs₁ ++ gs₂.map (shiftGateLocal gs₁.length)) (i + gs₁.length) =
      circuitEvalAt inp gs₂ i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append_local]
  have hlen : (circuitValuesAux inp [] gs₁).length = gs₁.length := by
    rw [circuitValuesAux_length_local]; simp
  rw [← hlen]
  have hsh := circuitValuesAux_shift_local inp (circuitValuesAux inp [] gs₁) [] gs₂
  simp only [List.append_nil] at hsh
  rw [hsh]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

private lemma circuitEvalAt_snoc_local {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate)
    (g : CircuitGate) :
    circuitEvalAt inp (gs ++ [g]) gs.length = circuitEvalOne inp (circuitValues inp gs) g := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append_local, circuitValuesAux, circuitValuesAux]
  have hlen : (circuitValuesAux inp [] gs).length = gs.length := by
    rw [circuitValuesAux_length_local]; simp
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right le_rfl]
  simp

/-- Compile any `d`-ary Boolean predicate `P` over input wires `nbhd : Fin d → Fin n` into a
straight-line `CircuitGate` list via recursive Shannon expansion. -/
def compileLocalPred {n : ℕ} :
    ∀ {d : ℕ}, (Fin d → Fin n) → ((Fin d → Bool) → Bool) → List CircuitGate × ℕ
  | 0, _, P => ([.const (P Fin.elim0)], 0)
  | _ + 1, nbhd, P =>
      let c0 := compileLocalPred (fun k => nbhd k.succ) (fun v => P (Fin.cons false v))
      let c1 := compileLocalPred (fun k => nbhd k.succ) (fun v => P (Fin.cons true v))
      let off := c0.1.length
      let base := c0.1 ++ c1.1.map (shiftGateLocal off)
      let o0 := c0.2
      let o1 := c1.2 + off
      let wIdx := base.length
      let nwIdx := wIdx + 1
      let a0Idx := wIdx + 2
      let a1Idx := wIdx + 3
      let orIdx := wIdx + 4
      (base ++ [.input (nbhd 0).val, .not wIdx, .and nwIdx o0, .and wIdx o1, .or a0Idx a1Idx],
        orIdx)

lemma compileLocalPred_length {n : ℕ} :
    ∀ {d : ℕ} (nbhd : Fin d → Fin n) (P : (Fin d → Bool) → Bool),
      (compileLocalPred nbhd P).1.length = 6 * 2 ^ d - 5
  | 0, _, _ => rfl
  | d + 1, nbhd, P => by
      dsimp only [compileLocalPred]
      rw [List.length_append, List.length_append, List.length_map]
      have h0 := compileLocalPred_length (fun k : Fin d => nbhd k.succ)
        (fun v => P (Fin.cons false v))
      have h1 := compileLocalPred_length (fun k : Fin d => nbhd k.succ)
        (fun v => P (Fin.cons true v))
      rw [h0, h1]
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      simp only [List.length_cons, List.length_nil]
      omega

lemma compileLocalPred_out_lt {n : ℕ} :
    ∀ {d : ℕ} (nbhd : Fin d → Fin n) (P : (Fin d → Bool) → Bool),
      (compileLocalPred nbhd P).2 < (compileLocalPred nbhd P).1.length
  | 0, _, _ => by simp [compileLocalPred]
  | _ + 1, _, _ => by simp [compileLocalPred]; omega

lemma compileLocalPred_eval {n : ℕ} (inp : Fin n → Bool) :
    ∀ {d : ℕ} (nbhd : Fin d → Fin n) (P : (Fin d → Bool) → Bool),
      circuitEvalAt inp (compileLocalPred nbhd P).1 (compileLocalPred nbhd P).2 =
        P (fun k => inp (nbhd k))
  | 0, nbhd, P => by
      have hfn : (fun k : Fin 0 => inp (nbhd k)) = Fin.elim0 := funext fun k => Fin.elim0 k
      rw [hfn]
      simp [compileLocalPred, circuitEvalAt, circuitValues, circuitValuesAux, circuitEvalOne]
  | d + 1, nbhd, P => by
      dsimp only [compileLocalPred]
      set c0 := compileLocalPred (fun k : Fin d => nbhd k.succ) (fun v => P (Fin.cons false v))
      set c1 := compileLocalPred (fun k : Fin d => nbhd k.succ) (fun v => P (Fin.cons true v))
      set off := c0.1.length
      set base := c0.1 ++ c1.1.map (shiftGateLocal off)
      set o0 := c0.2
      set o1 := c1.2 + off
      set wIdx := base.length
      set nwIdx := wIdx + 1
      set a0Idx := wIdx + 2
      set a1Idx := wIdx + 3
      set g1 := base ++ [.input (nbhd 0).val]
      set g2 := g1 ++ [.not wIdx]
      set g3 := g2 ++ [.and nwIdx o0]
      set g4 := g3 ++ [.and wIdx o1]
      set g5 := g4 ++ [.or a0Idx a1Idx]
      have hg5 : base ++ [.input (nbhd 0).val, .not wIdx, .and nwIdx o0, .and wIdx o1,
          .or a0Idx a1Idx] = g5 := by
        simp [g5, g4, g3, g2, g1, List.append_assoc]
      have hl1 : g1.length = wIdx + 1 := by simp [g1, wIdx]
      have hl2 : g2.length = wIdx + 2 := by simp [g2, hl1]
      have hl3 : g3.length = wIdx + 3 := by simp [g3, hl2]
      have hl4 : g4.length = wIdx + 4 := by simp [g4, hl3]
      have ho0_lt : o0 < base.length := by
        have h : c0.2 < c0.1.length := compileLocalPred_out_lt (fun k : Fin d => nbhd k.succ)
          (fun v => P (Fin.cons false v))
        simp only [base, o0, List.length_append, List.length_map]
        omega
      have ho1_lt : o1 < base.length := by
        have h : c1.2 < c1.1.length := compileLocalPred_out_lt (fun k : Fin d => nbhd k.succ)
          (fun v => P (Fin.cons true v))
        simp only [base, o1, off, List.length_append, List.length_map]
        omega
      have h_o0 : circuitEvalAt inp base o0 = P (Fin.cons false (fun k => inp (nbhd k.succ))) := by
        have h : c0.2 < c0.1.length := compileLocalPred_out_lt (fun k : Fin d => nbhd k.succ)
          (fun v => P (Fin.cons false v))
        rw [show base = c0.1 ++ c1.1.map (shiftGateLocal off) from rfl,
          circuitEvalAt_append_left_local inp c0.1 _ o0 h]
        exact compileLocalPred_eval inp _ _
      have h_o1 : circuitEvalAt inp base o1 = P (Fin.cons true (fun k => inp (nbhd k.succ))) := by
        rw [show base = c0.1 ++ c1.1.map (shiftGateLocal off) from rfl,
          show o1 = c1.2 + c0.1.length from rfl,
          circuitEvalAt_append_shift_local inp c0.1 c1.1 c1.2]
        exact compileLocalPred_eval inp _ _
      have h_w : circuitEvalAt inp g1 wIdx = inp (nbhd 0) := by
        rw [show wIdx = base.length from rfl, show g1 = base ++ [.input (nbhd 0).val] from rfl,
          circuitEvalAt_snoc_local]
        simp [circuitEvalOne, (nbhd 0).isLt]
      have h_nw : circuitEvalAt inp g2 nwIdx = !inp (nbhd 0) := by
        rw [show nwIdx = g1.length from hl1.symm, show g2 = g1 ++ [.not wIdx] from rfl,
          circuitEvalAt_snoc_local]
        exact congrArg (!·) h_w
      have h_a0 : circuitEvalAt inp g3 a0Idx =
          (!inp (nbhd 0) && P (Fin.cons false (fun k => inp (nbhd k.succ)))) := by
        rw [show a0Idx = g2.length from hl2.symm, show g3 = g2 ++ [.and nwIdx o0] from rfl,
          circuitEvalAt_snoc_local]
        change (circuitEvalAt inp g2 nwIdx && circuitEvalAt inp g2 o0) = _
        rw [h_nw, show g2 = base ++ [.input (nbhd 0).val, .not wIdx] by simp [g2, g1],
          circuitEvalAt_append_left_local inp base _ o0 ho0_lt, h_o0]
      have h_a1 : circuitEvalAt inp g4 a1Idx =
          (inp (nbhd 0) && P (Fin.cons true (fun k => inp (nbhd k.succ)))) := by
        rw [show a1Idx = g3.length from hl3.symm, show g4 = g3 ++ [.and wIdx o1] from rfl,
          circuitEvalAt_snoc_local]
        change (circuitEvalAt inp g3 wIdx && circuitEvalAt inp g3 o1) = _
        have hw_g3 : circuitEvalAt inp g3 wIdx = inp (nbhd 0) := by
          rw [show g3 = g1 ++ [.not wIdx, .and nwIdx o0] by simp [g3, g2, List.append_assoc],
            circuitEvalAt_append_left_local inp g1 _ wIdx (by omega), h_w]
        have ho1_g3 : circuitEvalAt inp g3 o1 = P (Fin.cons true (fun k => inp (nbhd k.succ))) := by
          rw [show g3 = base ++ [.input (nbhd 0).val, .not wIdx, .and nwIdx o0] by
              simp [g3, g2, g1, List.append_assoc],
            circuitEvalAt_append_left_local inp base _ o1 ho1_lt, h_o1]
        rw [hw_g3, ho1_g3]
      rw [hg5, show wIdx + 4 = g4.length from hl4.symm, show g5 = g4 ++ [.or a0Idx a1Idx] from rfl,
        circuitEvalAt_snoc_local]
      change (circuitEvalAt inp g4 a0Idx || circuitEvalAt inp g4 a1Idx) = _
      have ha0_g4 : circuitEvalAt inp g4 a0Idx =
          (!inp (nbhd 0) && P (Fin.cons false (fun k => inp (nbhd k.succ)))) := by
        rw [show g4 = g3 ++ [.and wIdx o1] from rfl,
          circuitEvalAt_append_left_local inp g3 _ a0Idx (by omega), h_a0]
      rw [ha0_g4, h_a1]
      have hcons : Fin.cons (inp (nbhd 0)) (fun k : Fin d => inp (nbhd k.succ)) =
          fun k : Fin (d + 1) => inp (nbhd k) := by
        ext k
        refine Fin.cases ?_ ?_ k <;> simp
      cases h0 : inp (nbhd 0)
      · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
        rw [← h0, hcons]
      · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
        rw [← h0, hcons]

private def stackLocalCircuits :
    ∀ (m : ℕ), (Fin m → List CircuitGate × ℕ) → List CircuitGate × (Fin m → ℕ)
  | 0, _ => ([], Fin.elim0)
  | m + 1, cs =>
      let prev := stackLocalCircuits m (fun j => cs j.castSucc)
      let c := cs (Fin.last m)
      let off := prev.1.length
      (prev.1 ++ c.1.map (shiftGateLocal off), Fin.lastCases (c.2 + off) prev.2)

private lemma stackLocalCircuits_length (m L : ℕ) (cs : Fin m → List CircuitGate × ℕ)
    (hL : ∀ j, (cs j).1.length = L) :
    (stackLocalCircuits m cs).1.length = m * L := by
  induction m with
  | zero => simp [stackLocalCircuits]
  | succ m ih =>
      simp only [stackLocalCircuits, List.length_append, List.length_map]
      rw [ih (fun j => cs j.castSucc) (fun j => hL j.castSucc), hL (Fin.last m), Nat.succ_mul]

private lemma stackLocalCircuits_wire_lt (m : ℕ) (cs : Fin m → List CircuitGate × ℕ)
    (hout : ∀ j, (cs j).2 < (cs j).1.length) (j : Fin m) :
    (stackLocalCircuits m cs).2 j < (stackLocalCircuits m cs).1.length := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ j
      · simp only [stackLocalCircuits, Fin.lastCases_last, List.length_append, List.length_map]
        have h := hout (Fin.last m); omega
      · intro i
        simp only [stackLocalCircuits, Fin.lastCases_castSucc, List.length_append, List.length_map]
        have h := ih (fun r => cs r.castSucc) (fun r => hout r.castSucc) i; omega

private lemma stackLocalCircuits_eval {n : ℕ} (inp : Fin n → Bool) (m : ℕ)
    (cs : Fin m → List CircuitGate × ℕ) (hout : ∀ j, (cs j).2 < (cs j).1.length) (j : Fin m) :
    circuitEvalAt inp (stackLocalCircuits m cs).1 ((stackLocalCircuits m cs).2 j) =
      circuitEvalAt inp (cs j).1 (cs j).2 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.lastCases ?_ ?_ j
      · simp only [stackLocalCircuits, Fin.lastCases_last]
        exact circuitEvalAt_append_shift_local inp _ _ _
      · intro i
        simp only [stackLocalCircuits, Fin.lastCases_castSucc]
        have hlt := stackLocalCircuits_wire_lt m (fun r => cs r.castSucc)
          (fun r => hout r.castSucc) i
        rw [circuitEvalAt_append_left_local inp _ _ _ hlt]
        exact ih (fun r => cs r.castSucc) (fun r => hout r.castSucc) i

/-- Every `d`-local map (`NC⁰_d`) compiles to a `MultiCircuit n m` over `CircuitGate` with exact
gate count `m * (6 * 2ᵈ - 5)` computing the exact same map `G.eval`. -/
theorem LocalMap.exists_multiCircuit {n m d : ℕ} (G : LocalMap n m d) :
    ∃ C : MultiCircuit n m,
      (∀ x : Fin n → Bool, C.eval x = G.eval x) ∧
      C.gates.length = m * (6 * 2 ^ d - 5) := by
  let cs : Fin m → List CircuitGate × ℕ := fun j => compileLocalPred (G.nbhd j) (G.pred j)
  have hout : ∀ j : Fin m, (cs j).2 < (cs j).1.length :=
    fun j => compileLocalPred_out_lt (G.nbhd j) (G.pred j)
  let stacked := stackLocalCircuits m cs
  refine ⟨⟨stacked.1, stacked.2, stackLocalCircuits_wire_lt m cs hout⟩, ?_, ?_⟩
  · intro x
    ext j
    simp only [MultiCircuit.eval, LocalMap.eval]
    rw [stackLocalCircuits_eval x m cs hout j]
    exact compileLocalPred_eval x (G.nbhd j) (G.pred j)
  · exact stackLocalCircuits_length m (6 * 2 ^ d - 5) cs
      fun j => compileLocalPred_length (G.nbhd j) (G.pred j)

/-- **Bridge to `RangeAvoidance.lean`:** Every stretching `d`-local map (`n < m`) compiles to a
`MultiCircuit n m` of size `m * (6 * 2ᵈ - 5)` that admits an `Avoids` witness (hence `G.eval`
misses at least one `m`-bit string). -/
theorem LocalMap.exists_avoids_of_lt {n m d : ℕ} (h : n < m) (G : LocalMap n m d) :
    ∃ C : MultiCircuit n m,
      (∀ x : Fin n → Bool, C.eval x = G.eval x) ∧
      C.gates.length = m * (6 * 2 ^ d - 5) ∧
      ∃ y : Fin m → Bool, Avoids C y ∧ ∀ x : Fin n → Bool, G.eval x ≠ y := by
  obtain ⟨C, heval, hlen⟩ := G.exists_multiCircuit
  obtain ⟨y, hy⟩ := ComplexityTheory.exists_avoids_of_lt h C
  refine ⟨C, heval, hlen, y, hy, fun x => ?_⟩
  rw [← heval x]
  exact hy x

end LocalMapsAndAvoid

section SiegenthalerTradeoff

/-- Subset Walsh–Fourier character `χ_S(v) = ∏_{i ∈ S} (-1)^{v_i} ∈ {-1, 1}`. -/
def subsetWalshChar {d : ℕ} (S : Finset (Fin d)) (v : Fin d → Bool) : ℤ :=
  ∏ i ∈ S, (if v i then (-1 : ℤ) else 1)

/-- A `d`-ary Boolean predicate `P` is `t`-resilient iff its Walsh–Fourier correlation vanishes
for every subset `S` of size `|S| ≤ t` (so `t = 0` means balanced). -/
def IsResilient {d : ℕ} (P : (Fin d → Bool) → Bool) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin d), S.card ≤ t →
    ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) * subsetWalshChar S v = 0

/-- Algebraic Normal Form (Möbius transform over `ZMod 2`) coefficient of the monomial
`∏_{i ∈ S} x_i`: `anfCoeff P S = ∑_{v : supp(v) ⊆ S} P(v) (mod 2)`. -/
def anfCoeff {d : ℕ} (P : (Fin d → Bool) → Bool) (S : Finset (Fin d)) : ZMod 2 :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin d → Bool => ∀ i, v i = true → i ∈ S),
    if P v then (1 : ZMod 2) else 0

/-- `P` has `𝔽₂`-algebraic degree at most `k` iff every ANF monomial of size `> k` vanishes. -/
def HasAlgDegLe {d : ℕ} (P : (Fin d → Bool) → Bool) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin d), k < S.card → anfCoeff P S = 0

/-- Exact subcube indicator identity:
`∑_{T ⊆ I} χ_T(a) * χ_T(v) = if (∀ i ∈ I, v i = a i) then 2^{|I|} else 0`. -/
lemma sum_powerset_subsetWalshChar {d : ℕ} (I : Finset (Fin d)) (a v : Fin d → Bool) :
    ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v =
      if ∀ i ∈ I, v i = a i then (2 ^ I.card : ℤ) else 0 := by
  induction I using Finset.induction_on with
  | empty => simp [subsetWalshChar]
  | insert i I hi ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint I.powerset (I.powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
        exact hi (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i T'))
      rw [Finset.sum_union hdisj, ih]
      have himg :
          ∑ T ∈ I.powerset.image (insert i), subsetWalshChar T a * subsetWalshChar T v =
            ((if a i then (-1 : ℤ) else 1) * (if v i then (-1 : ℤ) else 1)) *
              ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T hT
          have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
          simp only [subsetWalshChar, Finset.prod_insert hiT]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hi1 : i ∉ T₁ := fun h => hi (Finset.mem_powerset.mp hT₁ h)
          have hi2 : i ∉ T₂ := fun h => hi (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun S => S.erase i) heq
          simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
      rw [himg, ih, Finset.card_insert_of_notMem hi]
      by_cases hvi : v i = a i
      · have hsign : (if a i then (-1 : ℤ) else 1) * (if v i then (-1 : ℤ) else 1) = 1 := by
          rw [hvi]; cases a i <;> decide
        rw [hsign, one_mul]
        by_cases hI : ∀ j ∈ I, v j = a j
        · have hall : ∀ j ∈ insert i I, v j = a j := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjI
            · exact hvi
            · exact hI j hjI
          rw [if_pos hI, if_pos hall, pow_succ]
          ring
        · have hnot : ¬∀ j ∈ insert i I, v j = a j := fun hall =>
            hI fun j hj => hall j (Finset.mem_insert_of_mem hj)
          rw [if_neg hI, if_neg hnot]
          ring
      · have hsign : (if a i then (-1 : ℤ) else 1) * (if v i then (-1 : ℤ) else 1) = -1 := by
          cases ha : a i <;> cases hv : v i <;> simp_all
        have hnot : ¬∀ j ∈ insert i I, v j = a j := fun hall =>
          hvi (hall i (Finset.mem_insert_self i I))
        rw [hsign, if_neg hnot]
        ring

/-- Cardinality of a `(d - |I|)`-dimensional subcube fixing coordinates in `I` to `a`. -/
lemma card_subcube {d : ℕ} (I : Finset (Fin d)) (a : Fin d → Bool) :
    (Finset.univ.filter fun v : Fin d → Bool => ∀ i ∈ I, v i = a i).card =
      2 ^ (d - I.card) := by
  let sub := Finset.univ.filter fun v : Fin d → Bool => ∀ i ∈ I, v i = a i
  have hbij : sub.card = Fintype.card ({ j : Fin d // j ∉ I } → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (v : Fin d → Bool) _ (j : { j : Fin d // j ∉ I }) => v j.1)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      ext i
      by_cases hi : i ∈ I
      · rw [hv₁ i hi, hv₂ i hi]
      · exact congrFun heq ⟨i, hi⟩
    · intro g _
      refine ⟨fun i => if hi : i ∈ I then a i else g ⟨i, hi⟩, ?_, ?_⟩
      · simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi; simp [hi]
      · ext ⟨i, hi⟩; simp [hi]
  rw [hbij, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcompl : Fintype.card { j : Fin d // j ∉ I } = Iᶜ.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_compl.mpr hj⟩
        invFun := fun ⟨j, hj⟩ => ⟨j, Finset.mem_compl.mp hj⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- **Subcube Balance Lemma:** If `P` is `t`-resilient, then on every `(d - t)`-dimensional
subcube fixing `I` (`|I| = t`) to `a`, `P` evaluates to `true` on exactly `2^{d - t - 1}` points
(stated division-free as `2 * count = 2^{d - t}`). -/
theorem card_true_subcube_of_isResilient {d t : ℕ}
    (P : (Fin d → Bool) → Bool) (hres : IsResilient P t)
    (I : Finset (Fin d)) (hI : I.card = t) (a : Fin d → Bool) :
    2 * (Finset.univ.filter fun v : Fin d → Bool => (∀ i ∈ I, v i = a i) ∧ P v = true).card =
      2 ^ (d - t) := by
  let sub := Finset.univ.filter fun v : Fin d → Bool => ∀ i ∈ I, v i = a i
  have hzero :
      ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) *
        ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v = 0 := by
    calc ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) *
            ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v
        = ∑ v : Fin d → Bool, ∑ T ∈ I.powerset,
            subsetWalshChar T a * ((if P v then (-1 : ℤ) else 1) * subsetWalshChar T v) := by
              apply Finset.sum_congr rfl
              intro v _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro T _; ring
      _ = ∑ T ∈ I.powerset, subsetWalshChar T a *
            ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) * subsetWalshChar T v := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro T _; rw [Finset.mul_sum]
      _ = ∑ _T ∈ I.powerset, (0 : ℤ) := by
              apply Finset.sum_congr rfl
              intro T hT
              have hTle : T.card ≤ t := hI ▸ Finset.card_le_card (Finset.mem_powerset.mp hT)
              rw [hres T hTle, mul_zero]
      _ = 0 := by simp
  have hsub_zero : ∑ v ∈ sub, (if P v then (-1 : ℤ) else 1) = 0 := by
    have hrew :
        ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) *
          ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v =
        (2 ^ I.card : ℤ) * ∑ v ∈ sub, (if P v then (-1 : ℤ) else 1) := by
      rw [Finset.mul_sum]
      have h1 :
          ∑ v : Fin d → Bool, (if P v then (-1 : ℤ) else 1) *
            ∑ T ∈ I.powerset, subsetWalshChar T a * subsetWalshChar T v =
          ∑ v : Fin d → Bool,
            if ∀ i ∈ I, v i = a i then (2 ^ I.card : ℤ) * (if P v then (-1 : ℤ) else 1) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [sum_powerset_subsetWalshChar]
        split_ifs <;> ring
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hrew] at hzero
    have hpos : (2 ^ I.card : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hzero).resolve_left hpos
  let subT := sub.filter fun v => P v = true
  let subF := sub.filter fun v => ¬(P v = true)
  have hsplit : ∑ v ∈ sub, (if P v then (-1 : ℤ) else 1) = (subF.card : ℤ) - (subT.card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not sub (fun v => P v = true)]
    have hT : ∑ v ∈ subT, (if P v then (-1 : ℤ) else 1) = -(subT.card : ℤ) := by
      calc ∑ v ∈ subT, (if P v then (-1 : ℤ) else 1)
          = ∑ _v ∈ subT, (-1 : ℤ) := Finset.sum_congr rfl fun v hv => by
              simp [(Finset.mem_filter.mp hv).2]
        _ = -(subT.card : ℤ) := by simp
    have hF : ∑ v ∈ subF, (if P v then (-1 : ℤ) else 1) = (subF.card : ℤ) := by
      calc ∑ v ∈ subF, (if P v then (-1 : ℤ) else 1)
          = ∑ _v ∈ subF, (1 : ℤ) := Finset.sum_congr rfl fun v hv => by
              simp [(Finset.mem_filter.mp hv).2]
        _ = (subF.card : ℤ) := by simp
    change (∑ v ∈ subT, _) + (∑ v ∈ subF, _) = _
    rw [hT, hF]
    ring
  have hcard_sum : subT.card + subF.card = 2 ^ (d - t) := by
    have hdisj : Disjoint subT subF := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; exact h2 h1
    have hunion : subT ∪ subF = sub := by
      ext v
      simp only [subT, subF, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv; by_cases hp : P v = true <;> [exact Or.inl ⟨hv, hp⟩; exact Or.inr ⟨hv, hp⟩]
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, card_subcube I a, hI] at h1
    exact h1.symm
  have hsubT_eq :
      subT = Finset.univ.filter (fun v : Fin d → Bool => (∀ i ∈ I, v i = a i) ∧ P v = true) := by
    ext v; simp [subT, sub]
  rw [← hsubT_eq]
  rw [hsplit] at hsub_zero
  have hTF : subT.card = subF.card := by omega
  omega

/-- **Siegenthaler's Resilience–Degree Trade-off (1984):**
Every `t`-resilient `d`-ary Boolean predicate with `t + 2 ≤ d` has `𝔽₂`-algebraic degree
at most `d - t - 1`. -/
theorem siegenthaler_bound {d t : ℕ} (ht : t + 2 ≤ d)
    (P : (Fin d → Bool) → Bool) (hres : IsResilient P t) :
    HasAlgDegLe P (d - t - 1) := by
  intro S hScard
  have hSc_le : Sᶜ.card ≤ t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hneed : t - Sᶜ.card ≤ S.card := by
    have htot := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at htot
    omega
  obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq hneed
  let I : Finset (Fin d) := Sᶜ ∪ J
  have hdisj : Disjoint Sᶜ J := by
    rw [Finset.disjoint_left]
    intro i hiSc hiJ
    exact (Finset.mem_compl.mp hiSc) (hJS hiJ)
  have hIcard : I.card = t := by
    rw [Finset.card_union_of_disjoint hdisj, hJcard]
    omega
  let domT := Finset.univ.filter fun v : Fin d → Bool =>
    (∀ i, v i = true → i ∈ S) ∧ P v = true
  let fiber : ({ j : Fin d // j ∈ J } → Bool) → Finset (Fin d → Bool) := fun a =>
    Finset.univ.filter fun v : Fin d → Bool =>
      (∀ i ∈ I, v i = if hi : i ∈ J then a ⟨i, hi⟩ else false) ∧ P v = true
  have hdom_eq : domT = Finset.univ.biUnion fiber := by
    ext v
    simp only [domT, fiber, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hsupp, hP⟩
      refine ⟨fun j => v j.1, fun i hi => ?_, hP⟩
      by_cases hiJ : i ∈ J
      · simp [hiJ]
      · simp only [hiJ, ↓reduceDIte]
        have hiSc : i ∈ Sᶜ := (Finset.mem_union.mp hi).resolve_right hiJ
        cases hvi : v i
        · rfl
        · exact absurd (hsupp i hvi) (Finset.mem_compl.mp hiSc)
    · rintro ⟨a, hIeq, hP⟩
      refine ⟨fun i hvi => ?_, hP⟩
      by_contra hiS
      have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
      have hiI : i ∈ I := Finset.mem_union_left J hiSc
      have hiJ : i ∉ J := fun h => hiS (hJS h)
      have hfalse := hIeq i hiI
      simp only [hiJ, ↓reduceDIte] at hfalse
      rw [hvi] at hfalse
      exact Bool.noConfusion hfalse
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset ({ j : Fin d // j ∈ J } → Bool)) fiber := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    apply hne
    ext ⟨j, hj⟩
    have hjI : j ∈ I := Finset.mem_union_right Sᶜ hj
    have h1 := hv1.1 j hjI
    have h2 := hv2.1 j hjI
    simp only [hj, ↓reduceDIte] at h1 h2
    rw [← h1, h2]
  have hcard_dom : domT.card = ∑ a : { j : Fin d // j ∈ J } → Bool, (fiber a).card := by
    rw [hdom_eq, Finset.card_biUnion hpair]
  have hfiber_even : ∀ a : { j : Fin d // j ∈ J } → Bool, 2 ∣ (fiber a).card := by
    intro a
    have hbal := card_true_subcube_of_isResilient P hres I hIcard
      (fun i => if hi : i ∈ J then a ⟨i, hi⟩ else false)
    have hpow : 2 ^ (d - t) = 2 * (2 * 2 ^ (d - t - 2)) := by
      have hsplit : d - t = (d - t - 2) + 2 := by omega
      calc 2 ^ (d - t) = 2 ^ ((d - t - 2) + 2) := congrArg (2 ^ ·) hsplit
        _ = 2 ^ (d - t - 2) * 2 ^ 2 := pow_add 2 (d - t - 2) 2
        _ = 2 * (2 * 2 ^ (d - t - 2)) := by ring
    refine ⟨2 ^ (d - t - 2), ?_⟩
    change 2 * (fiber a).card = 2 ^ (d - t) at hbal
    omega
  have heven : 2 ∣ domT.card := by
    rw [hcard_dom]
    exact Finset.dvd_sum fun a _ => hfiber_even a
  have hanf : anfCoeff P S = (domT.card : ZMod 2) := by
    unfold anfCoeff
    rw [Finset.sum_boole]
    congr 2
    ext v
    simp [domT, Finset.mem_filter]
  rw [hanf]
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  push_cast
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [h2z, zero_mul]

/-- **Why Locality 4 Fails (`d = 4` Corollary):**
Every 2-resilient 4-ary Boolean predicate is affine (`deg_{𝔽₂} ≤ 1`). -/
theorem locality4_twoResilient_isAffine
    (P : (Fin 4 → Bool) → Bool) (hres : IsResilient P 2) :
    HasAlgDegLe P 1 :=
  siegenthaler_bound (by omega) P hres

/-- **Why Locality 5 Is Optimal (`goldreichP5` Sharpness):**
Goldreich's canonical predicate `P₅(x₀..x₄) = x₀ ⊕ x₁ ⊕ x₂ ⊕ (x₃ ∧ x₄)` is 2-resilient, has
`𝔽₂`-algebraic degree at most 2 (by Siegenthaler's bound), and is NOT affine (degree strictly > 1),
attaining exact equality `2 = 5 - 2 - 1` at `d = 5`. -/
theorem goldreichP5_optimal :
    IsResilient goldreichP5 2 ∧
    HasAlgDegLe goldreichP5 2 ∧
    ¬ HasAlgDegLe goldreichP5 1 := by
  have hres : IsResilient goldreichP5 2 := by
    intro S hScard
    -- At least one linear coordinate `j ∈ {0, 1, 2}` lies outside `S` since `|S| ≤ 2`.
    have hex : ∃ j : Fin 5, (j = 0 ∨ j = 1 ∨ j = 2) ∧ j ∉ S := by
      by_contra hno
      push Not at hno
      have h0 : (0 : Fin 5) ∈ S := hno 0 (Or.inl rfl)
      have h1 : (1 : Fin 5) ∈ S := hno 1 (Or.inr (Or.inl rfl))
      have h2 : (2 : Fin 5) ∈ S := hno 2 (Or.inr (Or.inr rfl))
      have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ S := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      have h3 : ({0, 1, 2} : Finset (Fin 5)).card ≤ S.card := Finset.card_le_card hsub
      have hc3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      omega
    obtain ⟨j, hjlin, hjS⟩ := hex
    let flip : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
      { toFun := fun v => Function.update v j (!v j)
        invFun := fun v => Function.update v j (!v j)
        left_inv := fun v => by
          ext k; by_cases hk : k = j <;> simp [hk]
        right_inv := fun v => by
          ext k; by_cases hk : k = j <;> simp [hk] }
    have hflip_char : ∀ v : Fin 5 → Bool,
        subsetWalshChar S (flip v) = subsetWalshChar S v := by
      intro v
      unfold subsetWalshChar
      apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := fun h => hjS (h ▸ hi)
      simp [flip, hij]
    have hflip_P : ∀ v : Fin 5 → Bool,
        (if goldreichP5 (flip v) then (-1 : ℤ) else 1) =
          -(if goldreichP5 v then (-1 : ℤ) else 1) := by
      intro v
      rcases hjlin with rfl | rfl | rfl
      · unfold goldreichP5 flip
        simp only [Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (4 : Fin 5) ≠ 0)]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide
      · unfold goldreichP5 flip
        simp only [Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 5) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1),
          Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1)]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide
      · unfold goldreichP5 flip
        simp only [Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> decide
    have hneg :
        ∑ v : Fin 5 → Bool, (if goldreichP5 v then (-1 : ℤ) else 1) * subsetWalshChar S v =
          -(∑ v : Fin 5 → Bool, (if goldreichP5 v then (-1 : ℤ) else 1) * subsetWalshChar S v) := by
      calc ∑ v : Fin 5 → Bool, (if goldreichP5 v then (-1 : ℤ) else 1) * subsetWalshChar S v
          = ∑ v : Fin 5 → Bool,
              (if goldreichP5 (flip v) then (-1 : ℤ) else 1) * subsetWalshChar S (flip v) :=
                (Equiv.sum_comp flip _).symm
        _ = ∑ v : Fin 5 → Bool,
              -((if goldreichP5 v then (-1 : ℤ) else 1) * subsetWalshChar S v) := by
                apply Finset.sum_congr rfl
                intro v _
                rw [hflip_P v, hflip_char v, neg_mul]
        _ = -(∑ v : Fin 5 → Bool, (if goldreichP5 v then (-1 : ℤ) else 1) * subsetWalshChar S v) := by
              rw [Finset.sum_neg_distrib]
    linarith
  have hdeg2 : HasAlgDegLe goldreichP5 2 := siegenthaler_bound (by omega) goldreichP5 hres
  have hnot1 : ¬ HasAlgDegLe goldreichP5 1 := by
    intro h1
    let S34 : Finset (Fin 5) := {3, 4}
    have hcard34 : 1 < S34.card := by decide
    have hzero := h1 S34 hcard34
    let v34 : Fin 5 → Bool := fun i => decide (i = 3 ∨ i = 4)
    have hval : anfCoeff goldreichP5 S34 = 1 := by
      unfold anfCoeff
      rw [Finset.sum_eq_single v34]
      · decide
      · intro v hv hvne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv0 : v 0 = false := by
          cases h : v 0 with
          | false => rfl
          | true => exact absurd (hv 0 h) (by decide)
        have hv1 : v 1 = false := by
          cases h : v 1 with
          | false => rfl
          | true => exact absurd (hv 1 h) (by decide)
        have hv2 : v 2 = false := by
          cases h : v 2 with
          | false => rfl
          | true => exact absurd (hv 2 h) (by decide)
        have hnotboth : ¬(v 3 = true ∧ v 4 = true) := by
          rintro ⟨h3, h4⟩
          apply hvne
          ext i
          fin_cases i <;> simp [v34, hv0, hv1, hv2, h3, h4]
        have hPfalse : goldreichP5 v = false := by
          unfold goldreichP5
          rw [hv0, hv1, hv2]
          cases h3 : v 3 <;> cases h4 : v 4 <;> simp_all
        simp [hPfalse]
      · intro hv34
        exfalso
        apply hv34
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        fin_cases i <;> simp [v34, S34] at hi ⊢
    rw [hval] at hzero
    exact one_ne_zero hzero
  exact ⟨hres, hdeg2, hnot1⟩

end SiegenthalerTradeoff

section MonotoneBijections

/-- Componentwise monotonicity on `{0, 1}ⁿ` (corresponding to circuits with zero `NOT` gates). -/
def IsMonotoneMap {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i ≤ y i) → ∀ i, f x i ≤ f y i

/-- Hamming weight of an `n`-bit Boolean vector. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

private lemma hammingWeight_lt_of_le_ne {n : ℕ} {x y : Fin n → Bool}
    (hle : ∀ i, x i ≤ y i) (hne : x ≠ y) : hammingWeight x < hammingWeight y := by
  have hsub : (Finset.univ.filter fun i : Fin n => x i = true) ⊂
      (Finset.univ.filter fun i : Fin n => y i = true) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => hne ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hle i
      cases hy : y i
      · rw [hi, hy] at this; exact absurd this (by decide)
      · rfl
    · ext i
      have hiff : x i = true ↔ y i = true := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      cases hx : x i <;> cases hy : y i <;> simp_all
  exact Finset.card_lt_card hsub

/-- **No Monotone One-Way Permutations (cf. Guo–Malkin–Oliveira–Rosen, TCC 2015):**
Every monotone bijection `f : {0, 1}ⁿ → {0, 1}ⁿ` preserves Hamming weight and is a coordinate
permutation `∃ π : Equiv.Perm (Fin n), ∀ x i, f x (π i) = x i` (hence trivially invertible). -/
theorem monotone_bijection_is_perm {n : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool))
    (hmono : IsMonotoneMap f) (hbij : Function.Bijective f) :
    (∀ x, hammingWeight (f x) = hammingWeight x) ∧
    ∃ π : Equiv.Perm (Fin n), ∀ x i, f x (π i) = x i := by
  -- Step 1: `hammingWeight x ≤ hammingWeight (f x)` by induction on `hammingWeight x`.
  have hle_wt : ∀ w : ℕ, ∀ x : Fin n → Bool, hammingWeight x = w → w ≤ hammingWeight (f x) := by
    intro w
    induction w with
    | zero => intro _ _; exact Nat.zero_le _
    | succ w ih =>
        intro x hx
        have hpos : 0 < (Finset.univ.filter fun i : Fin n => x i = true).card := by
          unfold hammingWeight at hx; omega
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let x' : Fin n → Bool := Function.update x i₀ false
        have hfilt' : (Finset.univ.filter fun i : Fin n => x' i = true) =
            (Finset.univ.filter fun i : Fin n => x i = true).erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        have hwt' : hammingWeight x' = w := by
          unfold hammingWeight at hx ⊢
          have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n => x i = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
          rw [hfilt', Finset.card_erase_of_mem hmem]
          omega
        have hle' : ∀ i, x' i ≤ x i := by
          intro i
          by_cases h : i = i₀
          · subst h; simp [x', hi₀]
          · simp [x', h]
        have hne' : x' ≠ x := by
          intro heq
          have := congrFun heq i₀
          simp [x', hi₀] at this
        have hlt : hammingWeight (f x') < hammingWeight (f x) :=
          hammingWeight_lt_of_le_ne (hmono x' x hle') (fun h => hne' (hbij.1 h))
        have hih := ih x' hwt'
        omega
  -- Step 2: Bijectivity forces `∑ hw (f x) = ∑ hw x`, hence `hw (f x) = hw x` pointwise.
  have hwt_eq : ∀ x : Fin n → Bool, hammingWeight (f x) = hammingWeight x := by
    have hsum_eq : ∑ x : Fin n → Bool, hammingWeight (f x) = ∑ x : Fin n → Bool, hammingWeight x :=
      Fintype.sum_bijective f hbij _ _ fun _ => rfl
    have hall_eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun x => hammingWeight x) (g := fun x => hammingWeight (f x))
      (fun x _ => hle_wt (hammingWeight x) x rfl)).mp hsum_eq.symm
    intro x
    exact (hall_eq x (Finset.mem_univ x)).symm
  -- Step 3: `f` sends standard basis vectors `e_i` (weight 1) bijectively to weight-1 vectors `e_{π i}`.
  let e : Fin n → (Fin n → Bool) := fun i j => decide (j = i)
  have he_wt : ∀ i : Fin n, hammingWeight (e i) = 1 := by
    intro i
    unfold hammingWeight
    have hfilt : (Finset.univ.filter fun j : Fin n => e i j = true) = {i} := by
      ext j; simp [e]
    rw [hfilt, Finset.card_singleton]
  have hex_pi : ∀ i : Fin n, ∃ j : Fin n, f (e i) = e j := by
    intro i
    have h1 : hammingWeight (f (e i)) = 1 := by rw [hwt_eq, he_wt]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    refine ⟨j, funext fun k => ?_⟩
    have hmem : k ∈ (Finset.univ.filter fun r : Fin n => f (e i) r = true) ↔ k = j := by
      rw [hj, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hkj : k = j
    · subst hkj
      simp only [e, decide_true]
      exact hmem.mpr rfl
    · simp only [e, hkj, decide_false]
      cases hval : f (e i) k
      · rfl
      · exact absurd (hmem.mp hval) hkj
  choose πFun hπFun using hex_pi
  have hπInj : Function.Injective πFun := by
    intro i₁ i₂ heq
    have hf_eq : f (e i₁) = f (e i₂) := by rw [hπFun i₁, hπFun i₂, heq]
    have he_eq : e i₁ = e i₂ := hbij.1 hf_eq
    have := congrFun he_eq i₁
    simp [e] at this
    exact this
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπInj)
  refine ⟨hwt_eq, π, fun x i => ?_⟩
  -- Step 4: For any `x`, `{π i | x i = true} ⊆ {j | f x j = true}` with equal cardinalities.
  let Sx := (Finset.univ.filter fun k : Fin n => x k = true).image π
  let Sfx := Finset.univ.filter fun j : Fin n => f x j = true
  have hsub : Sx ⊆ Sfx := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hle_ek : ∀ r, e k r ≤ x r := by
      intro r
      by_cases hrk : r = k
      · subst hrk; simp [e, hk]
      · simp [e, hrk]
    have hmono_k := hmono (e k) x hle_ek (π k)
    have hfe : f (e k) (π k) = true := by
      change f (e k) (πFun k) = true
      rw [hπFun k]
      simp [e]
    rw [hfe] at hmono_k
    simp only [Sfx, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hval : f x (π k)
    · rw [hval] at hmono_k; exact absurd hmono_k (by decide)
    · rfl
  have hcard : Sfx.card ≤ Sx.card := by
    rw [Finset.card_image_of_injective _ π.injective]
    exact (hwt_eq x).le
  have heq_sets : Sx = Sfx := Finset.eq_of_subset_of_card_le hsub hcard
  have hiff : f x (π i) = true ↔ x i = true := by
    have hmem : π i ∈ Sx ↔ π i ∈ Sfx := by rw [heq_sets]
    simp only [Sx, Sfx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    constructor
    · intro hfx
      obtain ⟨k, hk, hpi⟩ := hmem.mpr hfx
      have hki : k = i := π.injective hpi
      rwa [← hki]
    · intro hxi
      exact hmem.mp ⟨i, hxi, rfl⟩
  cases hfx : f x (π i) <;> cases hxi : x i <;> simp_all

end MonotoneBijections

end ComplexityTheory
