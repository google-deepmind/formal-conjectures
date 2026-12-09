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
public import FormalConjecturesForMathlib.Computability.Complexity
import FormalConjecturesForMathlib.Computability.PSubsetInPPoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adleman's theorem ($BPP \subseteq \mathsf{P/poly}$)

Combinatorial amplification (Adleman 1978; Arora–Barak, Theorem 7.14), parallel composition of
straight-line `CircuitGate` circuits, and an `O(k²)` majority circuit. Together with a fixed-advice
circuit compiler for polynomial-time two-argument deciders, this yields `BPP ⊆ InPPoly`.
-/

namespace ComplexityTheory

section AdlemanCounting

/-- Elementary exponential tail bound in `ℕ`: if a predicate `good` holds on at least `2/3` of a
finite type `α`, then among all `k = 2 * t + 1` tuples `Fin k → α`, the number of tuples where
`good` fails on at least `t + 1` coordinates satisfies
`badCount * 9 ^ t ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1)`. -/
private lemma majority_bad_card_bound {α : Type*} [Fintype α] [DecidableEq α] (good : α → Bool)
    (hgood : 2 * Fintype.card α ≤ 3 * (Finset.univ.filter fun a => good a = true).card)
    (t : ℕ) :
    let k := 2 * t + 1
    let badTuples := Finset.univ.filter fun rs : Fin k → α =>
      t + 1 ≤ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
    badTuples.card * 9 ^ t ≤ 8 ^ t * (Fintype.card α) ^ k := by
  intro k badTuples
  let Sgood := Finset.univ.filter fun a : α => good a = true
  let Sbad := Finset.univ.filter fun a : α => good a = false
  let a := Sgood.card
  let b := Sbad.card
  let M := Fintype.card α
  have hdisj : Disjoint Sgood Sbad := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Sgood ∪ Sbad = Finset.univ := by
    ext x
    simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases good x <;> simp
  have hab : a + b = M := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at this
    exact this.symm
  have hb_le : 3 * b ≤ M := by
    change 2 * M ≤ 3 * a at hgood
    omega
  -- Weight each tuple `rs` by `2 ^ (number of bad coordinates)`.
  let w : α → ℕ := fun x => if good x = false then 2 else 1
  have hsum_w : ∑ x : α, w x = a + 2 * b := by
    have hsplit : ∑ x : α, w x = (∑ x ∈ Sgood, w x) + (∑ x ∈ Sbad, w x) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have h1 : ∑ x ∈ Sgood, w x = a := by
      calc ∑ x ∈ Sgood, w x = ∑ _x ∈ Sgood, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [w, hx]
        _ = a := by simp [a]
    have h2 : ∑ x ∈ Sbad, w x = 2 * b := by
      calc ∑ x ∈ Sbad, w x = ∑ _x ∈ Sbad, (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [w, hx]
        _ = 2 * b := by simp [b, mul_comm]
    rw [h1, h2]
  have hprod_eq : ∀ rs : Fin k → α,
      (∏ j : Fin k, w (rs j)) =
        2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
    intro rs
    let Jbad := Finset.univ.filter fun j : Fin k => good (rs j) = false
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => good (rs j) = false)]
    have h1 : (∏ j ∈ Jbad, w (rs j)) = 2 ^ Jbad.card := by
      calc (∏ j ∈ Jbad, w (rs j)) = ∏ _j ∈ Jbad, (2 : ℕ) := by
            apply Finset.prod_congr rfl
            intro j hj
            simp only [Jbad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [w, hj]
        _ = 2 ^ Jbad.card := by simp
    have h2 : (∏ j ∈ Finset.univ.filter (fun j => ¬good (rs j) = false), w (rs j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [w, hj]
    rw [h1, h2, mul_one]
  have htot : ∑ rs : Fin k → α,
      2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card = (a + 2 * b) ^ k := by
    calc ∑ rs : Fin k → α,
          2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card
        = ∑ rs : Fin k → α, ∏ j : Fin k, w (rs j) := by
            apply Finset.sum_congr rfl; intro rs _; exact (hprod_eq rs).symm
      _ = ∏ _j : Fin k, ∑ x : α, w x := (Fintype.prod_sum fun (_ : Fin k) x => w x).symm
      _ = (a + 2 * b) ^ k := by simp [hsum_w]
  have hlow : badTuples.card * 2 ^ (t + 1) ≤ (a + 2 * b) ^ k := by
    calc badTuples.card * 2 ^ (t + 1)
        = ∑ _rs ∈ badTuples, 2 ^ (t + 1) := by simp
      _ ≤ ∑ rs ∈ badTuples,
            2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card := by
          apply Finset.sum_le_sum
          intro rs hrs
          simp only [badTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
          exact Nat.pow_le_pow_right (by decide) hrs
      _ ≤ ∑ rs : Fin k → α,
            2 ^ (Finset.univ.filter fun j : Fin k => good (rs j) = false).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (a + 2 * b) ^ k := htot
  have h3ab : 3 * (a + 2 * b) ≤ 4 * M := by omega
  have hmul3 : badTuples.card * 2 ^ (t + 1) * 3 ^ k ≤ (4 * M) ^ k := by
    calc badTuples.card * 2 ^ (t + 1) * 3 ^ k
        ≤ (a + 2 * b) ^ k * 3 ^ k := Nat.mul_le_mul_right _ hlow
      _ = (3 * (a + 2 * b)) ^ k := by rw [mul_comm, ← mul_pow]
      _ ≤ (4 * M) ^ k := Nat.pow_le_pow_left h3ab k
  have h_lhs : badTuples.card * 2 ^ (t + 1) * 3 ^ k = (badTuples.card * 9 ^ t) * (6 * 2 ^ t) := by
    have h3k : (3 : ℕ) ^ k = 9 ^ t * 3 := by
      change (3 : ℕ) ^ (2 * t + 1) = 9 ^ t * 3
      rw [pow_succ, pow_mul]
      norm_num
    rw [h3k, pow_succ]
    ring
  have h_rhs : (4 * M) ^ k = (8 ^ t * M ^ k) * (4 * 2 ^ t) := by
    rw [mul_pow]
    have h4 : (4 : ℕ) ^ k = 8 ^ t * (4 * 2 ^ t) := by
      change (4 : ℕ) ^ (2 * t + 1) = 8 ^ t * (4 * 2 ^ t)
      rw [pow_succ, pow_mul, show (4 : ℕ) ^ 2 = 8 * 2 by decide, mul_pow]
      ring
    rw [h4]
    ring
  rw [h_lhs, h_rhs] at hmul3
  have hpos : 0 < 2 ^ t := Nat.pos_of_ne_zero (by positivity)
  have h64 : (badTuples.card * 9 ^ t) * (4 * 2 ^ t) ≤ (badTuples.card * 9 ^ t) * (6 * 2 ^ t) := by
    apply Nat.mul_le_mul_left
    omega
  have hle : (badTuples.card * 9 ^ t) * (4 * 2 ^ t) ≤ (8 ^ t * M ^ k) * (4 * 2 ^ t) :=
    le_trans h64 hmul3
  exact Nat.le_of_mul_le_mul_right hle (by omega)

/-- **Adleman's amplification lemma**: if for every `n`-bit input `x`, at least `2/3` of all `m`-bit
strings `r` give the right answer `R(x, r) = L(x)`, then for `k = 12 * n + 3` there exists a single
advice tuple `rs : Fin k → (Fin m → Bool)` whose majority vote agrees with `L(x)` on every `n`-bit
input `x`. -/
public theorem adleman_exists_advice {n m : ℕ}
    (R : (Fin n → Bool) → (Fin m → Bool) → Bool) (target : (Fin n → Bool) → Bool)
    (hprob : ∀ x : Fin n → Bool,
      2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Fin m → Bool => R x r = target x).card) :
    let t := 6 * n + 1
    let k := 2 * t + 1
    ∃ rs : Fin k → (Fin m → Bool), ∀ x : Fin n → Bool,
      t + 1 ≤ (Finset.univ.filter fun j : Fin k => R x (rs j) = target x).card := by
  intro t k
  let badFor : (Fin n → Bool) → Finset (Fin k → (Fin m → Bool)) := fun x =>
    Finset.univ.filter fun rs =>
      t + 1 ≤ (Finset.univ.filter fun j : Fin k => (R x (rs j) == target x) = false).card
  have hcard_m : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hbad_le : ∀ x : Fin n → Bool,
      (badFor x).card * 9 ^ t ≤ 8 ^ t * (2 ^ m) ^ k := by
    intro x
    have hgood : 2 * Fintype.card (Fin m → Bool) ≤
        3 * (Finset.univ.filter fun r : Fin m → Bool => (R x r == target x) = true).card := by
      rw [hcard_m]
      simpa [beq_iff_eq] using hprob x
    simpa [badFor, hcard_m] using majority_bad_card_bound (fun r => R x r == target x) hgood t
  let U := Finset.univ.biUnion badFor
  have hU_mul : U.card * 9 ^ t ≤ 2 ^ n * 8 ^ t * (2 ^ m) ^ k := by
    calc U.card * 9 ^ t
        ≤ (∑ x : Fin n → Bool, (badFor x).card) * 9 ^ t :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ x : Fin n → Bool, (badFor x).card * 9 ^ t := Finset.sum_mul _ _ _
      _ ≤ ∑ _x : Fin n → Bool, 8 ^ t * (2 ^ m) ^ k := Finset.sum_le_sum fun x _ => hbad_le x
      _ = 2 ^ n * (8 ^ t * (2 ^ m) ^ k) := by simp
      _ = 2 ^ n * 8 ^ t * (2 ^ m) ^ k := by ring
  have h9_gt : 2 ^ n * 8 ^ t < 9 ^ t := by
    have hstep : (2 * 8 ^ 6) ^ n ≤ (9 ^ 6) ^ n :=
      Nat.pow_le_pow_left (by decide : 2 * 8 ^ 6 ≤ 9 ^ 6) n
    have h8 : 2 ^ n * 8 ^ (6 * n + 1) = 8 * (2 * 8 ^ 6) ^ n := by
      rw [pow_succ, pow_mul, mul_pow]
      ring
    have h9 : 9 ^ (6 * n + 1) = 9 * (9 ^ 6) ^ n := by
      rw [pow_succ, pow_mul]
      ring
    change 2 ^ n * 8 ^ (6 * n + 1) < 9 ^ (6 * n + 1)
    rw [h8, h9]
    have hpos : 0 < (9 ^ 6) ^ n := Nat.pos_of_ne_zero (by positivity)
    omega
  have hU_lt : U.card < Fintype.card (Fin k → (Fin m → Bool)) := by
    have htot : Fintype.card (Fin k → (Fin m → Bool)) = (2 ^ m) ^ k := by simp
    rw [htot]
    have hpos_m : 0 < (2 ^ m) ^ k := Nat.pos_of_ne_zero (by positivity)
    have hstrict : 2 ^ n * 8 ^ t * (2 ^ m) ^ k < 9 ^ t * (2 ^ m) ^ k :=
      Nat.mul_lt_mul_of_pos_right h9_gt hpos_m
    have hlt' : U.card * 9 ^ t < (2 ^ m) ^ k * 9 ^ t := by
      rw [mul_comm ((2 ^ m) ^ k) (9 ^ t)]
      exact lt_of_le_of_lt hU_mul hstrict
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hne : (Finset.univ \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨rs, hrs⟩ := hne
  rw [Finset.mem_sdiff] at hrs
  refine ⟨rs, fun x => ?_⟩
  have hnotbad : rs ∉ badFor x := fun h => hrs.2 (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, h⟩)
  simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotbad
  let Jgood := Finset.univ.filter fun j : Fin k => R x (rs j) = target x
  let Jbad := Finset.univ.filter fun j : Fin k => (R x (rs j) == target x) = false
  have hdisj : Disjoint Jgood Jbad := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    simp [h1] at h2
  have hunion : Jgood ∪ Jbad = Finset.univ := by
    ext j
    simp only [Jgood, Jbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases h : R x (rs j) == target x
    · exact Or.inr rfl
    · exact Or.inl (beq_iff_eq.mp h)
  have hsum : Jgood.card + Jbad.card = k := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  change Jbad.card < t + 1 at hnotbad
  change t + 1 ≤ Jgood.card
  omega

end AdlemanCounting

section CircuitCombinators

/-- Shift all internal wire references of a gate by `off`, leaving `.const` and `.input` intact. -/
private def shiftGate (off : ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => .input i
  | .not a => .not (a + off)
  | .and a b => .and (a + off) (b + off)
  | .or a b => .or (a + off) (b + off)

private lemma circuitValuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g gs ih =>
      simp only [circuitValuesAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private lemma circuitValuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs extra : List CircuitGate) :
    circuitValuesAux inp acc (gs ++ extra) =
      circuitValuesAux inp (circuitValuesAux inp acc gs) extra := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih _

private lemma circuitValuesAux_getD_prefix {n : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (gs : List CircuitGate) (i : ℕ) (hi : i < acc.length) :
    (circuitValuesAux inp acc gs).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [circuitEvalOne inp acc g]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [circuitValuesAux, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma circuitEvalAt_append_left {n : ℕ} (inp : Fin n → Bool) (gs extra : List CircuitGate)
    (i : ℕ) (hi : i < gs.length) :
    circuitEvalAt inp (gs ++ extra) i = circuitEvalAt inp gs i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  apply circuitValuesAux_getD_prefix
  rw [circuitValuesAux_length]
  simpa using hi

private lemma circuitEvalOne_shiftGate {n : ℕ} (inp : Fin n → Bool) (pref acc : List Bool)
    (g : CircuitGate) :
    circuitEvalOne inp (pref ++ acc) (shiftGate pref.length g) = circuitEvalOne inp acc g := by
  have hget : ∀ a : ℕ, (pref ++ acc)[a + pref.length]?.getD false = acc[a]?.getD false := by
    intro a
    rw [List.getElem?_append_right (by omega)]
    simp
  cases g with
  | const b => rfl
  | input i => rfl
  | not a => simp [shiftGate, circuitEvalOne, hget]
  | and a b => simp [shiftGate, circuitEvalOne, hget]
  | or a b => simp [shiftGate, circuitEvalOne, hget]

private lemma circuitValuesAux_shift {n : ℕ} (inp : Fin n → Bool) (pref : List Bool) :
    ∀ (acc : List Bool) (gs : List CircuitGate),
      circuitValuesAux inp (pref ++ acc) (gs.map (shiftGate pref.length)) =
        pref ++ circuitValuesAux inp acc gs := by
  intro acc gs
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, circuitValuesAux, circuitEvalOne_shiftGate, List.append_assoc]
      exact ih _

private lemma circuitEvalAt_append_shift {n : ℕ} (inp : Fin n → Bool) (gs₁ gs₂ : List CircuitGate)
    (i : ℕ) :
    circuitEvalAt inp (gs₁ ++ gs₂.map (shiftGate gs₁.length)) (i + gs₁.length) =
      circuitEvalAt inp gs₂ i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  have hlen : (circuitValuesAux inp [] gs₁).length = gs₁.length := by
    rw [circuitValuesAux_length]; simp
  rw [← hlen]
  have hsh := circuitValuesAux_shift inp (circuitValuesAux inp [] gs₁) [] gs₂
  simp only [List.append_nil] at hsh
  rw [hsh]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

/-- Append `k` independent circuits in parallel, returning the combined gate list and each
circuit's shifted output wire. -/
private def parallelCircuits :
    ∀ (k : ℕ), (Fin k → List CircuitGate × ℕ) → List CircuitGate × (Fin k → ℕ)
  | 0, _ => ([], Fin.elim0)
  | k + 1, cs =>
      let prev := parallelCircuits k (fun j => cs j.castSucc)
      let c := cs (Fin.last k)
      let off := prev.1.length
      (prev.1 ++ c.1.map (shiftGate off),
        Fin.lastCases (c.2 + off) prev.2)

private lemma parallelCircuits_length (k : ℕ) (cs : Fin k → List CircuitGate × ℕ) (B : ℕ)
    (hB : ∀ j, (cs j).1.length ≤ B) :
    (parallelCircuits k cs).1.length ≤ k * B := by
  induction k with
  | zero => simp [parallelCircuits]
  | succ k ih =>
      simp only [parallelCircuits, List.length_append, List.length_map]
      have h1 := ih (fun j => cs j.castSucc) (fun j => hB j.castSucc)
      have h2 := hB (Fin.last k)
      rw [Nat.succ_mul]
      omega

private lemma parallelCircuits_wire_lt (k : ℕ) (cs : Fin k → List CircuitGate × ℕ)
    (hout : ∀ j, (cs j).2 < (cs j).1.length) (j : Fin k) :
    (parallelCircuits k cs).2 j < (parallelCircuits k cs).1.length := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      refine Fin.lastCases ?_ ?_ j
      · simp only [parallelCircuits, Fin.lastCases_last, List.length_append, List.length_map]
        have h := hout (Fin.last k)
        omega
      · intro i
        simp only [parallelCircuits, Fin.lastCases_castSucc, List.length_append, List.length_map]
        have h := ih (fun r => cs r.castSucc) (fun r => hout r.castSucc) i
        omega

private lemma parallelCircuits_eval {n : ℕ} (inp : Fin n → Bool) (k : ℕ)
    (cs : Fin k → List CircuitGate × ℕ) (hout : ∀ j, (cs j).2 < (cs j).1.length) (j : Fin k) :
    circuitEvalAt inp (parallelCircuits k cs).1 ((parallelCircuits k cs).2 j) =
      circuitEvalAt inp (cs j).1 (cs j).2 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      refine Fin.lastCases ?_ ?_ j
      · simp only [parallelCircuits, Fin.lastCases_last]
        exact circuitEvalAt_append_shift inp _ _ _
      · intro i
        simp only [parallelCircuits, Fin.lastCases_castSucc]
        have hlt := parallelCircuits_wire_lt k (fun r => cs r.castSucc)
          (fun r => hout r.castSucc) i
        rw [circuitEvalAt_append_left inp _ _ _ hlt]
        exact ih (fun r => cs r.castSucc) (fun r => hout r.castSucc) i

/-- Helper: evaluate a single appended gate at its fresh wire index `gs.length`. -/
private lemma circuitEvalAt_snoc_last {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate)
    (g : CircuitGate) :
    circuitEvalAt inp (gs ++ [g]) gs.length = circuitEvalOne inp (circuitValues inp gs) g := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append, circuitValuesAux, circuitValuesAux]
  have hlen : (circuitValuesAux inp [] gs).length = gs.length := by
    rw [circuitValuesAux_length]; simp
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right le_rfl]
  simp

private lemma circuitEvalAt_and {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) (a b : ℕ) :
    circuitEvalAt inp (gs ++ [.and a b]) gs.length =
      (circuitEvalAt inp gs a && circuitEvalAt inp gs b) := by
  rw [circuitEvalAt_snoc_last]
  rfl

private lemma circuitEvalAt_or {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) (a b : ℕ) :
    circuitEvalAt inp (gs ++ [.or a b]) gs.length =
      (circuitEvalAt inp gs a || circuitEvalAt inp gs b) := by
  rw [circuitEvalAt_snoc_last]
  rfl

/-- One DP layer for threshold counting: given wires `dp c` representing "at least `c` of the
previous bits are true" for `c = 0 .. m`, append `2 * m` gates to incorporate one new bit `w`. -/
private def threshStep (gs : List CircuitGate) (w : ℕ) (dp : ℕ → ℕ) :
    ℕ → List CircuitGate × (ℕ → ℕ)
  | 0 => (gs, dp)
  | c + 1 =>
      let prev := threshStep gs w dp c
      let aIdx := prev.1.length
      let gs1 := prev.1 ++ [.and w (dp c)]
      let oIdx := gs1.length
      let gs2 := gs1 ++ [.or (dp (c + 1)) aIdx]
      (gs2, fun r => if r = c + 1 then oIdx else prev.2 r)

private lemma threshStep_eq_append (gs : List CircuitGate) (w : ℕ) (dp : ℕ → ℕ) (m : ℕ) :
    ∃ extra : List CircuitGate, (threshStep gs w dp m).1 = gs ++ extra ∧ extra.length = 2 * m := by
  induction m with
  | zero => exact ⟨[], by simp [threshStep], rfl⟩
  | succ m ih =>
      obtain ⟨extra, heq, hlen⟩ := ih
      refine ⟨extra ++ [.and w (dp m), .or (dp (m + 1)) (threshStep gs w dp m).1.length], ?_, ?_⟩
      · simp [threshStep, heq, List.append_assoc]
      · simp [hlen]; omega

private lemma threshStep_wire_lt (gs : List CircuitGate) (w : ℕ) (dp : ℕ → ℕ) (m : ℕ)
    (hdp : ∀ c, c ≤ m → dp c < gs.length) :
    ∀ c, c ≤ m → (threshStep gs w dp m).2 c < (threshStep gs w dp m).1.length := by
  induction m with
  | zero =>
      intro c hc
      simpa [threshStep] using hdp c hc
  | succ m ih =>
      intro c hc
      dsimp only [threshStep]
      by_cases hcm : c = m + 1
      · rw [if_pos hcm]
        simp
      · rw [if_neg hcm]
        have hlt := ih (fun r hr => hdp r (by omega)) c (by omega)
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

private lemma threshStep_eval {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) (w : ℕ)
    (dp : ℕ → ℕ) (m : ℕ) (hw : w < gs.length) (hdp : ∀ c, c ≤ m → dp c < gs.length) :
    ∀ c, c ≤ m →
      circuitEvalAt inp (threshStep gs w dp m).1 ((threshStep gs w dp m).2 c) =
        if c = 0 then circuitEvalAt inp gs (dp 0)
        else (circuitEvalAt inp gs (dp c) ||
          (circuitEvalAt inp gs w && circuitEvalAt inp gs (dp (c - 1)))) := by
  induction m with
  | zero =>
      intro c hc
      have hc0 : c = 0 := by omega
      subst hc0
      simp [threshStep]
  | succ m ih =>
      intro c hc
      obtain ⟨extra, heq, _⟩ := threshStep_eq_append gs w dp m
      have hstep_eq : (threshStep gs w dp (m + 1)).1 =
          (threshStep gs w dp m).1 ++
            [.and w (dp m), .or (dp (m + 1)) (threshStep gs w dp m).1.length] := by
        simp [threshStep, List.append_assoc]
      by_cases hcm : c = m + 1
      · subst hcm
        have hwire : (threshStep gs w dp (m + 1)).2 (m + 1) =
            ((threshStep gs w dp m).1 ++ [CircuitGate.and w (dp m)]).length := by
          simp [threshStep]
        rw [hwire]
        dsimp only [threshStep]
        rw [circuitEvalAt_or]
        have hlt_dp1 : dp (m + 1) < (threshStep gs w dp m).1.length := by
          rw [heq]; simp only [List.length_append]; have := hdp (m + 1) le_rfl; omega
        rw [circuitEvalAt_append_left inp _ _ _ hlt_dp1]
        rw [circuitEvalAt_and]
        rw [heq]
        rw [circuitEvalAt_append_left inp gs extra (dp (m + 1)) (hdp (m + 1) le_rfl)]
        rw [circuitEvalAt_append_left inp gs extra w hw]
        rw [circuitEvalAt_append_left inp gs extra (dp m) (hdp m (by omega))]
        simp
      · have hcm' : c ≤ m := by omega
        have hwire : (threshStep gs w dp (m + 1)).2 c = (threshStep gs w dp m).2 c := by
          simp [threshStep, hcm]
        rw [hwire, hstep_eq]
        have hlt := threshStep_wire_lt gs w dp m (fun r hr => hdp r (by omega)) c hcm'
        rw [circuitEvalAt_append_left inp _ _ _ hlt]
        exact ih (fun r hr => hdp r (by omega)) c hcm'

/-- Build a threshold circuit on top of existing gate list `gs` with `k` Boolean wires
`ws : Fin k → ℕ`, returning `(gs', dp)` where `dp c` computes
`decide (c ≤ count of true wires in ws)` for `c ≤ m`. -/
private def buildThreshold (gs : List CircuitGate) (m : ℕ) :
    ∀ (k : ℕ), (Fin k → ℕ) → List CircuitGate × (ℕ → ℕ)
  | 0, _ =>
      let fIdx := gs.length
      let tIdx := gs.length + 1
      (gs ++ [.const false, .const true], fun c => if c = 0 then tIdx else fIdx)
  | k + 1, ws =>
      let prev := buildThreshold gs m k (fun j => ws j.castSucc)
      threshStep prev.1 (ws (Fin.last k)) prev.2 m

private lemma buildThreshold_eq_append (gs : List CircuitGate) (m k : ℕ) (ws : Fin k → ℕ) :
    ∃ extra : List CircuitGate,
      (buildThreshold gs m k ws).1 = gs ++ extra ∧ extra.length = 2 + 2 * k * m := by
  induction k with
  | zero =>
      refine ⟨[.const false, .const true], rfl, ?_⟩
      simp
  | succ k ih =>
      obtain ⟨e1, h1, hl1⟩ := ih (fun j => ws j.castSucc)
      obtain ⟨e2, h2, hl2⟩ :=
        threshStep_eq_append (buildThreshold gs m k (fun j => ws j.castSucc)).1
          (ws (Fin.last k)) (buildThreshold gs m k (fun j => ws j.castSucc)).2 m
      refine ⟨e1 ++ e2, ?_, ?_⟩
      · dsimp only [buildThreshold]
        rw [h2, h1, List.append_assoc]
      · simp only [List.length_append, hl1, hl2]
        ring

private lemma buildThreshold_wire_lt (gs : List CircuitGate) (m k : ℕ) (ws : Fin k → ℕ) :
    ∀ c, c ≤ m → (buildThreshold gs m k ws).2 c < (buildThreshold gs m k ws).1.length := by
  induction k with
  | zero =>
      intro c _
      dsimp only [buildThreshold]
      split_ifs <;> simp
  | succ k ih =>
      exact threshStep_wire_lt _ _ _ m (ih (fun j => ws j.castSucc))

private lemma buildThreshold_eval {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate)
    (m k : ℕ) (ws : Fin k → ℕ) (hws : ∀ j, ws j < gs.length) :
    ∀ c, c ≤ m →
      circuitEvalAt inp (buildThreshold gs m k ws).1 ((buildThreshold gs m k ws).2 c) =
        decide (c ≤
          (Finset.univ.filter fun j : Fin k => circuitEvalAt inp gs (ws j) = true).card) := by
  induction k with
  | zero =>
      intro c _
      dsimp only [buildThreshold]
      have hconstF : circuitEvalAt inp (gs ++ [.const false, .const true]) gs.length = false := by
        rw [show gs ++ [.const false, .const true] =
            (gs ++ [.const false]) ++ [.const true] by simp]
        rw [circuitEvalAt_append_left inp _ _ _ (by simp)]
        rw [circuitEvalAt_snoc_last]; rfl
      have hconstT :
          circuitEvalAt inp (gs ++ [.const false, .const true]) (gs.length + 1) = true := by
        rw [show gs ++ [.const false, .const true] =
            (gs ++ [.const false]) ++ [.const true] by simp]
        have hlen : (gs ++ [CircuitGate.const false]).length = gs.length + 1 := by simp
        rw [← hlen, circuitEvalAt_snoc_last]; rfl
      split_ifs with hc0
      · subst hc0; simp [hconstT]
      · simp [hconstF, hc0]
  | succ k ih =>
      intro c hc
      let prev := buildThreshold gs m k (fun j => ws j.castSucc)
      obtain ⟨e1, h1, _⟩ := buildThreshold_eq_append gs m k (fun j => ws j.castSucc)
      have hw_lt : ws (Fin.last k) < prev.1.length := by
        dsimp only [prev]; rw [h1]; simp only [List.length_append]; have := hws (Fin.last k); omega
      have hdp_lt : ∀ r, r ≤ m → prev.2 r < prev.1.length :=
        buildThreshold_wire_lt gs m k (fun j => ws j.castSucc)
      have hstep := threshStep_eval inp prev.1 (ws (Fin.last k)) prev.2 m hw_lt hdp_lt c hc
      change circuitEvalAt inp (threshStep prev.1 (ws (Fin.last k)) prev.2 m).1
        ((threshStep prev.1 (ws (Fin.last k)) prev.2 m).2 c) = _
      rw [hstep]
      have hw_val : circuitEvalAt inp prev.1 (ws (Fin.last k)) =
          circuitEvalAt inp gs (ws (Fin.last k)) := by
        dsimp only [prev]; rw [h1]
        exact circuitEvalAt_append_left inp gs e1 (ws (Fin.last k)) (hws (Fin.last k))
      have hih := ih (fun j => ws j.castSucc) (fun j => hws j.castSucc)
      have hcount :
          (Finset.univ.filter fun j : Fin (k + 1) => circuitEvalAt inp gs (ws j) = true).card =
            (Finset.univ.filter fun j : Fin k =>
              circuitEvalAt inp gs (ws j.castSucc) = true).card +
            if circuitEvalAt inp gs (ws (Fin.last k)) = true then 1 else 0 := by
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]
      by_cases hc0 : c = 0
      · subst hc0
        have h0 := hih 0 (Nat.zero_le m)
        dsimp only [prev]
        simp [h0]
      · rw [if_neg hc0]
        dsimp only [prev]
        rw [hih c hc, hih (c - 1) (by omega), hw_val, hcount]
        cases hlast : circuitEvalAt inp gs (ws (Fin.last k))
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.false_and, Bool.or_false]
        · simp only [↓reduceIte, Bool.true_and]
          by_cases h1c : c ≤ (Finset.univ.filter fun j : Fin k =>
              circuitEvalAt inp gs (ws j.castSucc) = true).card
          · have h2c : c ≤ (Finset.univ.filter fun j : Fin k =>
                circuitEvalAt inp gs (ws j.castSucc) = true).card + 1 := by omega
            simp [h1c, h2c]
          · by_cases h3c : c - 1 ≤ (Finset.univ.filter fun j : Fin k =>
                circuitEvalAt inp gs (ws j.castSucc) = true).card
            · have h2c : c ≤ (Finset.univ.filter fun j : Fin k =>
                  circuitEvalAt inp gs (ws j.castSucc) = true).card + 1 := by omega
              simp [h1c, h3c, h2c]
            · have h2c : ¬c ≤ (Finset.univ.filter fun j : Fin k =>
                  circuitEvalAt inp gs (ws j.castSucc) = true).card + 1 := by omega
              simp [h1c, h3c, h2c]

end CircuitCombinators

private lemma filter_card_congr_length {n m : ℕ} (h : n = m)
    (P : List Bool → Bool) :
    (Finset.univ.filter fun r : Fin n → Bool => P (List.ofFn r) = true).card =
      (Finset.univ.filter fun r : Fin m → Bool => P (List.ofFn r) = true).card := by
  subst h
  rfl

/-- **Adleman's reduction**: given a circuit family for a `BPP` verifier `R(x, r)` with fixed
advice `r`, `L` belongs to `InPPoly`. -/
public theorem bpp_mem_inPPoly_of_pair_circuits {L : DecisionProblem} {p : Polynomial ℕ}
    {R : (List Bool × List Bool) → Bool}
    (hprob : ∀ x : List Bool, (2 : ℚ) / 3 ≤
      ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length)
    (hcirc : ∃ q : Polynomial ℕ, ∀ (n : ℕ) (r : Fin (p.eval n) → Bool),
      ∃ gs : List CircuitGate, ∃ out : ℕ,
        out < gs.length ∧
        gs.length ≤ q.eval n ∧
        ∀ inp : Fin n → Bool, circuitEvalAt inp gs out = R (List.ofFn inp, List.ofFn r)) :
    L ∈ InPPoly := by
  obtain ⟨q, hq⟩ := hcirc
  let kPoly : Polynomial ℕ := Polynomial.C 12 * Polynomial.X + Polynomial.C 3
  let mPoly : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 2
  refine ⟨kPoly * q + Polynomial.C 2 + Polynomial.C 2 * kPoly * mPoly, fun n => ?_⟩
  let m : ℕ := p.eval n
  let t : ℕ := 6 * n + 1
  let k : ℕ := 2 * t + 1
  have hprobNat : ∀ x : Fin n → Bool,
      2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Fin m → Bool =>
        R (List.ofFn x, List.ofFn r) = L (List.ofFn x)).card := by
    intro x
    have hqRat := hprob (List.ofFn x)
    have hlen : p.eval (List.ofFn x).length = m := by simp [m]
    have hcardEq :
        (Finset.univ.filter fun r : Fin (p.eval (List.ofFn x).length) → Bool =>
          R (List.ofFn x, List.ofFn r) = L (List.ofFn x)).card =
        (Finset.univ.filter fun r : Fin m → Bool =>
          R (List.ofFn x, List.ofFn r) = L (List.ofFn x)).card := by
      simpa [beq_iff_eq] using
        filter_card_congr_length hlen (fun l => R (List.ofFn x, l) == L (List.ofFn x))
    rw [hcardEq, hlen] at hqRat
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpos] at hqRat
    have hnat : 2 * 2 ^ m ≤
        (Finset.univ.filter fun r : Fin m → Bool =>
          R (List.ofFn x, List.ofFn r) = L (List.ofFn x)).card * 3 := by
      exact_mod_cast hqRat
    omega
  obtain ⟨rs, hrs⟩ := adleman_exists_advice
    (fun (x : Fin n → Bool) (r : Fin m → Bool) => R (List.ofFn x, List.ofFn r))
    (fun x : Fin n → Bool => L (List.ofFn x)) hprobNat
  classical
  let pick : Fin k → List CircuitGate × ℕ := fun j =>
    let gs := Classical.choose (hq n (rs j))
    let out := Classical.choose (Classical.choose_spec (hq n (rs j)))
    (gs, out)
  have hpick_spec : ∀ j : Fin k,
      (pick j).2 < (pick j).1.length ∧
      (pick j).1.length ≤ q.eval n ∧
      ∀ inp : Fin n → Bool,
        circuitEvalAt inp (pick j).1 (pick j).2 = R (List.ofFn inp, List.ofFn (rs j)) := by
    intro j
    exact Classical.choose_spec (Classical.choose_spec (hq n (rs j)))
  let par := parallelCircuits k pick
  let thr := buildThreshold par.1 (t + 1) k par.2
  refine ⟨thr.1, thr.2 (t + 1), buildThreshold_wire_lt par.1 (t + 1) k par.2 (t + 1) le_rfl,
    ?_, ?_⟩
  · obtain ⟨extra, heq, hex⟩ := buildThreshold_eq_append par.1 (t + 1) k par.2
    have hparLen : par.1.length ≤ k * q.eval n :=
      parallelCircuits_length k pick (q.eval n) (fun j => (hpick_spec j).2.1)
    have hkeq : kPoly.eval n = k := by simp [kPoly, k, t]; omega
    have hmeq : mPoly.eval n = t + 1 := by simp [mPoly, t]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hkeq, hmeq]
    dsimp only [thr]
    rw [heq, List.length_append, hex]
    omega
  · intro inp
    have hpar_lt : ∀ j : Fin k, par.2 j < par.1.length :=
      parallelCircuits_wire_lt k pick (fun j => (hpick_spec j).1)
    have hev := buildThreshold_eval inp par.1 (t + 1) k par.2 hpar_lt (t + 1) le_rfl
    change circuitEvalAt inp thr.1 (thr.2 (t + 1)) = L (List.ofFn inp)
    dsimp only [thr]
    rw [hev]
    have hwire_eq : ∀ j : Fin k,
        circuitEvalAt inp par.1 (par.2 j) = R (List.ofFn inp, List.ofFn (rs j)) := by
      intro j
      rw [parallelCircuits_eval inp k pick (fun r => (hpick_spec r).1) j]
      exact (hpick_spec j).2.2 inp
    have hgood := hrs inp
    cases hL : L (List.ofFn inp)
    · rw [hL] at hgood
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin k => circuitEvalAt inp par.1 (par.2 j) = true)
          (Finset.univ.filter fun j : Fin k => R (List.ofFn inp, List.ofFn (rs j)) = false) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        rw [hwire_eq j, h2] at h1
        exact Bool.noConfusion h1
      have hsum :
          (Finset.univ.filter fun j : Fin k => circuitEvalAt inp par.1 (par.2 j) = true).card +
          (Finset.univ.filter fun j : Fin k => R (List.ofFn inp, List.ofFn (rs j)) = false).card ≤
            k := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_univ _) (by simp)
      have hgood' : t + 1 ≤
          (Finset.univ.filter fun j : Fin k =>
            R (List.ofFn inp, List.ofFn (rs j)) = false).card := by
        convert hgood
      have hlt : ¬t + 1 ≤
          (Finset.univ.filter fun j : Fin k => circuitEvalAt inp par.1 (par.2 j) = true).card := by
        omega
      simp [hlt]
    · rw [hL] at hgood
      have hge : t + 1 ≤
          (Finset.univ.filter fun j : Fin k => circuitEvalAt inp par.1 (par.2 j) = true).card := by
        have hfeq :
            (Finset.univ.filter fun j : Fin k => circuitEvalAt inp par.1 (par.2 j) = true) =
            (Finset.univ.filter fun j : Fin k => R (List.ofFn inp, List.ofFn (rs j)) = true) := by
          ext j; simp [hwire_eq j]
        rw [hfeq]
        convert hgood
      simp [hge]

/-- **Adleman's theorem** ($BPP \subseteq \mathsf{P/poly}$, Arora–Barak Theorem 7.14):
every language in `BPP` is decided by a polynomial-size family of straight-line Boolean circuits. -/
public theorem BPP_subset_InPPoly : BPP ⊆ InPPoly := by
  intro L hL
  rcases hL with ⟨p, R, hR, hprob⟩
  exact bpp_mem_inPPoly_of_pair_circuits hprob (Pin.p_pair_fixed_advice hR p)

end ComplexityTheory
