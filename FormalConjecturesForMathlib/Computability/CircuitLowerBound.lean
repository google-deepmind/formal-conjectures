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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shannon's counting lower bound for straight-line Boolean circuits

Every straight-line circuit on `n` inputs of length at most `s` is functionally equivalent to a
normalized circuit of exact length `s` whose input and wire indices lie in `Fin n` and `Fin s`
respectively. Counting these normalized circuits yields Shannon's counting lower bound (Arora–Barak,
Theorem 6.21) and shows that `ComplexityTheory.InPPoly` is a proper subset of all decision problems
(`ComplexityTheory.exists_not_inPPoly`).
-/

namespace ComplexityTheory

section CircuitCounting

/-- Normalized straight-line gate for `n` inputs and circuits of length `s`, with all wire and
input indices bounded by `Fin s` and `Fin n`. -/
public inductive NormGate (n s : ℕ)
  | const (b : Bool)
  | input (i : Fin n)
  | not (a : Fin s)
  | and (a b : Fin s)
  | or (a b : Fin s)

@[expose] public def NormGate.toCircuit {n s : ℕ} : NormGate n s → CircuitGate
  | .const b => .const b
  | .input i => .input i.val
  | .not a => .not a.val
  | .and a b => .and a.val b.val
  | .or a b => .or a.val b.val

private def NormGate.toSum {n s : ℕ} :
    NormGate n s → Bool ⊕ Fin n ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s)
  | .const b => .inl b
  | .input i => .inr (.inl i)
  | .not a => .inr (.inr (.inl a))
  | .and a b => .inr (.inr (.inr (.inl (a, b))))
  | .or a b => .inr (.inr (.inr (.inr (a, b))))

private def NormGate.ofSum {n s : ℕ} :
    Bool ⊕ Fin n ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s) → NormGate n s
  | .inl b => .const b
  | .inr (.inl i) => .input i
  | .inr (.inr (.inl a)) => .not a
  | .inr (.inr (.inr (.inl (a, b)))) => .and a b
  | .inr (.inr (.inr (.inr (a, b)))) => .or a b

private def NormGate.equivSum (n s : ℕ) :
    NormGate n s ≃ Bool ⊕ Fin n ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s) where
  toFun := NormGate.toSum
  invFun := NormGate.ofSum
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with b | i | a | ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

private local instance (n s : ℕ) : Fintype (NormGate n s) :=
  Fintype.ofEquiv _ (NormGate.equivSum n s).symm

private lemma card_normGate (n s : ℕ) :
    Fintype.card (NormGate n s) = 2 + n + s + s * s + s * s := by
  rw [Fintype.card_congr (NormGate.equivSum n s)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
  omega

/-- Replace out-of-range input/wire indices with equivalent in-range normalized gates. -/
private def normalizeGate (n s : ℕ) : CircuitGate → NormGate n s
  | .const b => .const b
  | .input i => if h : i < n then .input ⟨i, h⟩ else .const false
  | .not a => if h : a < s then .not ⟨a, h⟩ else .const true
  | .and a b =>
      if ha : a < s then
        if hb : b < s then .and ⟨a, ha⟩ ⟨b, hb⟩ else .const false
      else .const false
  | .or a b =>
      if ha : a < s then
        if hb : b < s then .or ⟨a, ha⟩ ⟨b, hb⟩ else .or ⟨a, ha⟩ ⟨a, ha⟩
      else
        if hb : b < s then .or ⟨b, hb⟩ ⟨b, hb⟩ else .const false

private lemma circuitEvalOne_normalizeGate {n s : ℕ} (inp : Fin n → Bool) (acc : List Bool)
    (hacc : acc.length ≤ s) (g : CircuitGate) :
    circuitEvalOne inp acc (normalizeGate n s g).toCircuit = circuitEvalOne inp acc g := by
  cases g with
  | const b => rfl
  | input i =>
      dsimp only [normalizeGate]
      split_ifs with h <;> simp [NormGate.toCircuit, circuitEvalOne, h]
  | not a =>
      dsimp only [normalizeGate]
      split_ifs with h
      · rfl
      · have hge : acc.length ≤ a := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hge]
  | and a b =>
      dsimp only [normalizeGate]
      split_ifs with ha hb
      · rfl
      · have hge : acc.length ≤ b := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hge]
      · have hge : acc.length ≤ a := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hge]
  | or a b =>
      dsimp only [normalizeGate]
      split_ifs with ha hb
      · rfl
      · have hge : acc.length ≤ b := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hge]
      · have hge : acc.length ≤ a := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hge]
      · have hgea : acc.length ≤ a := by omega
        have hgeb : acc.length ≤ b := by omega
        simp [NormGate.toCircuit, circuitEvalOne, List.getElem?_eq_none hgea,
          List.getElem?_eq_none hgeb]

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

private lemma circuitEvalAt_append {n : ℕ} (inp : Fin n → Bool) (gs extra : List CircuitGate)
    (i : ℕ) (hi : i < gs.length) :
    circuitEvalAt inp (gs ++ extra) i = circuitEvalAt inp gs i := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_append]
  apply circuitValuesAux_getD_prefix
  rw [circuitValuesAux_length]
  simpa using hi

private lemma circuitValuesAux_map_normalize {n s : ℕ} (inp : Fin n → Bool) :
    ∀ (acc : List Bool) (gs : List CircuitGate),
      acc.length + gs.length ≤ s →
      circuitValuesAux inp acc (gs.map fun g => (normalizeGate n s g).toCircuit) =
        circuitValuesAux inp acc gs := by
  intro acc gs hlen
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, circuitValuesAux]
      have hacc : acc.length ≤ s := by simp only [List.length_cons] at hlen; omega
      rw [circuitEvalOne_normalizeGate inp acc hacc g]
      apply ih
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega

/-- Evaluate a normalized circuit of exact length `s` with output wire `out : Fin s`. -/
@[expose] public def evalNormCircuit {n s : ℕ} (c : (Fin s → NormGate n s) × Fin s)
    (inp : Fin n → Bool) : Bool :=
  circuitEvalAt inp (List.ofFn fun i => (c.1 i).toCircuit) c.2.val

public lemma exists_normCircuit_eq {n s : ℕ} (gs : List CircuitGate) (out : ℕ)
    (hout : out < gs.length) (hlen : gs.length ≤ s) :
    ∃ c : (Fin s → NormGate n s) × Fin s,
      ∀ inp : Fin n → Bool, evalNormCircuit c inp = circuitEvalAt inp gs out := by
  let pad : List CircuitGate := gs ++ List.replicate (s - gs.length) (.const false)
  have hpadLen : pad.length = s := by
    simp only [pad, List.length_append, List.length_replicate]
    omega
  let fn : Fin s → NormGate n s := fun i =>
    normalizeGate n s (pad[i.val]'(by omega))
  refine ⟨(fn, ⟨out, Nat.lt_of_lt_of_le hout hlen⟩), ?_⟩
  intro inp
  have hlist : (List.ofFn fun i : Fin s => (fn i).toCircuit) =
      pad.map (fun g => (normalizeGate n s g).toCircuit) := by
    apply List.ext_getElem
    · simp [hpadLen]
    · intro i hi1 hi2
      simp [fn]
  unfold evalNormCircuit
  rw [hlist]
  have hnorm : circuitValues inp (pad.map fun g => (normalizeGate n s g).toCircuit) =
      circuitValues inp pad := by
    unfold circuitValues
    exact circuitValuesAux_map_normalize inp [] pad (by simp [hpadLen])
  unfold circuitEvalAt
  rw [hnorm]
  exact circuitEvalAt_append inp gs (List.replicate (s - gs.length) (.const false)) out hout

/-- Quantitative Shannon counting lower bound: whenever `(2 + n + s + 2 * s^2)^s * s < 2^(2^n)`,
there exists a Boolean function on `n` bits not computed by any straight-line circuit of length
at most `s`. -/
public theorem exists_hard_boolFun_of_card_lt {n s : ℕ}
    (hcard : (2 + n + s + 2 * s * s) ^ s * s < 2 ^ (2 ^ n)) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (gs : List CircuitGate) (out : ℕ),
        out < gs.length → gs.length ≤ s →
        ∃ inp : Fin n → Bool, circuitEvalAt inp gs out ≠ f inp := by
  have hcard' : Fintype.card ((Fin s → NormGate n s) × Fin s) <
      Fintype.card ((Fin n → Bool) → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, card_normGate, Fintype.card_bool,
      Fintype.card_fin]
    have hmul : 2 + n + s + s * s + s * s = 2 + n + s + 2 * s * s := by ring
    rw [hmul]
    exact hcard
  have hnotSurj : ¬Function.Surjective (evalNormCircuit (n := n) (s := s)) := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective _ hsurj
    omega
  rw [Function.Surjective] at hnotSurj
  push Not at hnotSurj
  obtain ⟨f, hf⟩ := hnotSurj
  refine ⟨f, fun gs out hout hlen => ?_⟩
  obtain ⟨c, hc⟩ := exists_normCircuit_eq gs out hout hlen
  by_contra h
  push Not at h
  apply hf c
  funext inp
  rw [hc inp, h inp]

private lemma card_lt_two_pow_two_pow_quarter {n : ℕ} (hn : 16 ≤ n) :
    let s := 2 ^ (n / 4)
    (2 + n + s + 2 * s * s) ^ s * s < 2 ^ (2 ^ n) := by
  intro s
  have hbase_le : 2 + n + s + 2 * s * s ≤ 2 ^ (n / 2 + 3) := by
    have hss : s * s = 2 ^ (2 * (n / 4)) := by
      simp only [s, ← pow_add, two_mul]
    have h2n : 2 * (n / 4) ≤ n / 2 := by omega
    have hss_le : s * s ≤ 2 ^ (n / 2) := by
      rw [hss]
      exact Nat.pow_le_pow_right (by decide) h2n
    have hs_le : s ≤ 2 ^ (n / 2) := by
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hn_le : n ≤ 2 ^ (n / 2) := by
      have : ∀ k : ℕ, 8 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
            rw [pow_succ]
            omega
      have hk := this (n / 2) (by omega)
      omega
    have h2_le : 2 ≤ 2 ^ (n / 2) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2ss : 2 * s * s = 2 * (s * s) := Nat.mul_assoc 2 s s
    have hsum : 2 + n + s + 2 * s * s ≤ 5 * 2 ^ (n / 2) := by omega
    calc 2 + n + s + 2 * s * s
        ≤ 5 * 2 ^ (n / 2) := hsum
      _ ≤ 8 * 2 ^ (n / 2) := by omega
      _ = 2 ^ (n / 2 + 3) := by rw [pow_add]; ring
  have hpow : (2 + n + s + 2 * s * s) ^ s * s ≤ 2 ^ ((n / 2 + 4) * s) := by
    calc (2 + n + s + 2 * s * s) ^ s * s
        ≤ (2 ^ (n / 2 + 3)) ^ s * 2 ^ s := by
          apply Nat.mul_le_mul (Nat.pow_le_pow_left hbase_le s)
          exact Nat.lt_two_pow_self.le
      _ = 2 ^ ((n / 2 + 3) * s) * 2 ^ (1 * s) := by rw [← pow_mul, one_mul]
      _ = 2 ^ ((n / 2 + 3) * s + 1 * s) := by rw [← pow_add]
      _ = 2 ^ ((n / 2 + 4) * s) := by ring_nf
  have hexp : (n / 2 + 4) * s < 2 ^ n := by
    have hlin : n / 2 + 4 < 2 ^ (n / 2) := by
      have : ∀ k : ℕ, 8 ≤ k → k + 4 < 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
            rw [pow_succ]
            omega
      exact this (n / 2) (by omega)
    have hmul : (n / 2 + 4) * s < 2 ^ (n / 2) * 2 ^ (n / 4) :=
      Nat.mul_lt_mul_of_pos_right hlin (Nat.pos_of_ne_zero (by positivity))
    calc (n / 2 + 4) * s
        < 2 ^ (n / 2) * 2 ^ (n / 4) := hmul
      _ = 2 ^ (n / 2 + n / 4) := by rw [← pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by decide) hexp)

private lemma poly_lt_two_pow_quarter (q : Polynomial ℕ) :
    ∃ n : ℕ, 16 ≤ n ∧ q.eval n ≤ 2 ^ (n / 4) := by
  let B : ℕ := q.sum fun _ a => a
  let d : ℕ := q.support.sup id
  have hpoly : ∀ n : ℕ, 1 ≤ n → q.eval n ≤ B * n ^ d := by
    intro n hn
    rw [Polynomial.eval_eq_sum]
    calc q.sum (fun e a => a * n ^ e)
        ≤ q.sum (fun _ a => a * n ^ d) := by
          apply Finset.sum_le_sum
          intro e he
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right hn (Finset.le_sup (f := id) he)
      _ = B * n ^ d := by
          simp only [B, Polynomial.sum, Finset.sum_mul]
  have hpow_dom : ∀ k : ℕ, ∃ m : ℕ, 4 ≤ m ∧ (B + 1) * (4 * m) ^ k ≤ 2 ^ m := by
    intro k
    have hstep : ∀ j : ℕ, ∀ C : ℕ, ∃ m : ℕ, 4 ≤ m ∧ C * m ^ j ≤ 2 ^ m := by
      intro j
      induction j with
      | zero =>
          intro C
          refine ⟨max 4 C, le_max_left _ _, ?_⟩
          simp only [pow_zero, mul_one]
          exact le_trans (le_max_right 4 C) Nat.lt_two_pow_self.le
      | succ j ih =>
          intro C
          obtain ⟨m0, hm0, hbase⟩ := ih (C * 2 ^ (j + 1))
          refine ⟨2 * m0, by omega, ?_⟩
          have h2m : (2 * m0) ^ (j + 1) = 2 ^ (j + 1) * m0 ^ j * m0 := by ring
          calc C * (2 * m0) ^ (j + 1)
              = (C * 2 ^ (j + 1) * m0 ^ j) * m0 := by rw [h2m]; ring
            _ ≤ 2 ^ m0 * 2 ^ m0 := Nat.mul_le_mul hbase Nat.lt_two_pow_self.le
            _ = 2 ^ (2 * m0) := by rw [← pow_add, two_mul]
    obtain ⟨m, hm, h⟩ := hstep k ((B + 1) * 4 ^ k)
    refine ⟨m, hm, ?_⟩
    calc (B + 1) * (4 * m) ^ k
        = (B + 1) * 4 ^ k * m ^ k := by rw [mul_pow]; ring
      _ ≤ 2 ^ m := h
  obtain ⟨m, hm, hbound⟩ := hpow_dom d
  refine ⟨4 * m, by omega, ?_⟩
  have h1 : 1 ≤ 4 * m := by omega
  have hdiv : 4 * m / 4 = m := by omega
  rw [hdiv]
  calc q.eval (4 * m)
      ≤ B * (4 * m) ^ d := hpoly (4 * m) h1
    _ ≤ (B + 1) * (4 * m) ^ d := by
        apply Nat.mul_le_mul_right; omega
    _ ≤ 2 ^ m := hbound

private lemma apply_ofFn (F : ∀ m : ℕ, (Fin m → Bool) → Bool) {n : ℕ} (inp : Fin n → Bool) :
    F (List.ofFn inp).length (fun i => (List.ofFn inp)[i.val]'i.isLt) = F n inp := by
  have aux : ∀ (l : List Bool) (hl : l.length = n),
      (∀ i : Fin l.length, l[i.val]'i.isLt = inp ⟨i.val, hl ▸ i.isLt⟩) →
      F l.length (fun i => l[i.val]'i.isLt) = F n inp := by
    intro l hl hget
    cases hl
    congr 1
    funext i
    exact hget i
  exact aux (List.ofFn inp) List.length_ofFn (fun i => by simp)

/-- **Shannon's non-containment theorem**: there exists a decision problem outside `P/poly`
(`ComplexityTheory.InPPoly`). -/
public theorem exists_not_inPPoly : ∃ L : DecisionProblem, L ∉ InPPoly := by
  have hhard : ∀ n : ℕ, 16 ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        ∀ (gs : List CircuitGate) (out : ℕ),
          out < gs.length → gs.length ≤ 2 ^ (n / 4) →
          ∃ inp : Fin n → Bool, circuitEvalAt inp gs out ≠ f inp :=
    fun n hn => exists_hard_boolFun_of_card_lt (card_lt_two_pow_two_pow_quarter hn)
  classical
  let hardFun : ∀ n : ℕ, (Fin n → Bool) → Bool := fun n =>
    if h : 16 ≤ n then Classical.choose (hhard n h) else fun _ => false
  let L : DecisionProblem := fun l => hardFun l.length (fun i => l[i.val]'i.isLt)
  refine ⟨L, fun hL => ?_⟩
  obtain ⟨q, hq⟩ := hL
  obtain ⟨n, hn16, hqn⟩ := poly_lt_two_pow_quarter q
  obtain ⟨gs, out, hout, hlen, heval⟩ := hq n
  have hspec := Classical.choose_spec (hhard n hn16)
  obtain ⟨inp, hne⟩ := hspec gs out hout (le_trans hlen hqn)
  apply hne
  have hLval : L (List.ofFn inp) = Classical.choose (hhard n hn16) inp := by
    dsimp only [L]
    rw [apply_ofFn hardFun inp]
    simp [hardFun, hn16]
  rw [heval inp, hLval]

/-- `P/poly` is a proper subset of all decision problems. -/
public theorem InPPoly_ne_univ : InPPoly ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := exists_not_inPPoly
  exact hL (h ▸ Set.mem_univ L)

end CircuitCounting

end ComplexityTheory
