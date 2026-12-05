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
import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# $P \subseteq \mathsf{P/poly}$ by pinned multi-stack simulation

A polynomial-time `TM2` configuration lives on stacks whose lengths are fixed by the
input length. After `T` steps each stack has length at most `3|x| + O(T)`. One extra
cell is the boundary: a push never writes it. One step reads only the top symbol,
so the next configuration is a Boolean circuit of size linear in that capacity.
`T` repetitions stay inside a polynomial.

This is the textbook inclusion of Arora–Barak, Theorem 6.6 (see also Definition 6.5).
The construction uses an internal `Pin.Gate` type isomorphic to `CircuitGate`; the
bridge at the end transports `Pin.P_subset_InPPoly` onto `ComplexityTheory.P ⊆ InPPoly`.
-/

open BitstringEncoding ComplexityTheory Turing Turing.TM2 Turing.TM2.Stmt

noncomputable section

namespace Pin

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin

/-! ## Gate lists -/

inductive Gate
  | const (b : Bool)
  | input (i : ℕ)
  | not (a : ℕ)
  | and (a b : ℕ)
  | or (a b : ℕ)

def evalOne {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) : Gate → Bool
  | .const b => b
  | .input i => if h : i < n then inp ⟨i, h⟩ else false
  | .not a => !(acc.getD a false)
  | .and a b => acc.getD a false && acc.getD b false
  | .or a b => acc.getD a false || acc.getD b false

def valuesAux {n : ℕ} (inp : Fin n → Bool) : List Bool → List Gate → List Bool
  | acc, [] => acc
  | acc, g :: gs => valuesAux inp (acc ++ [evalOne inp acc g]) gs

def values {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) : List Bool :=
  valuesAux inp [] gs

def evalAt {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (i : ℕ) : Bool :=
  (values inp gs).getD i false

lemma getD_append_left {α} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a l ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at hi ⊢
          exact ih i (Nat.lt_of_succ_lt_succ hi)

lemma getD_append_last {α} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
      exact ih

lemma valuesAux_length {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) (gs : List Gate) :
    (valuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [valuesAux, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

lemma values_length {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) :
    (values inp gs).length = gs.length := by
  simpa [values] using valuesAux_length inp [] gs

lemma valuesAux_getD_prefix {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) (gs : List Gate)
    (i : ℕ) (hi : i < acc.length) :
    (valuesAux inp acc gs).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [valuesAux, ih]
      · exact getD_append_left acc [evalOne inp acc g] i false hi
      · rw [List.length_append]
        omega

lemma valuesAux_append {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) (gs extra : List Gate) :
    valuesAux inp acc (gs ++ extra) = valuesAux inp (valuesAux inp acc gs) extra := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.cons_append, valuesAux]
      exact ih _

lemma evalAt_append {n : ℕ} (inp : Fin n → Bool) (gs extra : List Gate) (i : ℕ)
    (hi : i < gs.length) :
    evalAt inp (gs ++ extra) i = evalAt inp gs i := by
  simp only [evalAt, values, valuesAux_append]
  have hlen : (valuesAux inp [] gs).length = gs.length := values_length inp gs
  rw [valuesAux_getD_prefix inp (valuesAux inp [] gs) extra i (by simpa [hlen] using hi)]

lemma valuesAux_snoc {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) (gs : List Gate) (g : Gate) :
    valuesAux inp acc (gs ++ [g]) =
      valuesAux inp acc gs ++ [evalOne inp (valuesAux inp acc gs) g] := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g' gs ih =>
      simp only [List.cons_append, valuesAux]
      exact ih _

lemma evalAt_last {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (g : Gate) :
    evalAt inp (gs ++ [g]) gs.length = evalOne inp (values inp gs) g := by
  have hlen : (values inp gs).length = gs.length := values_length inp gs
  simp only [evalAt, values, valuesAux_snoc]
  rw [← hlen]
  exact getD_append_last (valuesAux inp [] gs) (evalOne inp (valuesAux inp [] gs) g) false

lemma evalAt_const {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (b : Bool) :
    evalAt inp (gs ++ [.const b]) gs.length = b := by
  rw [evalAt_last]
  rfl

lemma evalAt_input {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (j : ℕ) (hj : j < n) :
    evalAt inp (gs ++ [.input j]) gs.length = inp ⟨j, hj⟩ := by
  rw [evalAt_last]
  simp [evalOne, hj]

lemma evalAt_not {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (a : ℕ) :
    evalAt inp (gs ++ [.not a]) gs.length = !(evalAt inp gs a) := by
  rw [evalAt_last]
  rfl

lemma evalAt_and {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (a b : ℕ) :
    evalAt inp (gs ++ [.and a b]) gs.length = (evalAt inp gs a && evalAt inp gs b) := by
  rw [evalAt_last]
  rfl

lemma evalAt_or {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (a b : ℕ) :
    evalAt inp (gs ++ [.or a b]) gs.length = (evalAt inp gs a || evalAt inp gs b) := by
  rw [evalAt_last]
  rfl

def buildIte (gs : List Gate) (c t e : ℕ) : List Gate :=
  gs ++ [.not c, .and c t, .and gs.length e, .or (gs.length + 1) (gs.length + 2)]

def iteWire (gs : List Gate) : ℕ := gs.length + 3

lemma buildIte_length (gs : List Gate) (c t e : ℕ) :
    (buildIte gs c t e).length = gs.length + 4 := by
  simp [buildIte, List.length_append]

lemma evalAt_ite {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (c t e : ℕ)
    (hc : c < gs.length) (ht : t < gs.length) (he : e < gs.length) :
    evalAt inp (buildIte gs c t e) (iteWire gs) =
      bif evalAt inp gs c then evalAt inp gs t else evalAt inp gs e := by
  let g0 : List Gate := gs ++ [.not c]
  let g1 : List Gate := g0 ++ [.and c t]
  let g2 : List Gate := g1 ++ [.and gs.length e]
  let g3 : List Gate := g2 ++ [.or (gs.length + 1) (gs.length + 2)]
  have hg3 : buildIte gs c t e = g3 := by
    simp [buildIte, g0, g1, g2, g3, List.append_assoc]
  have hg0 : g0.length = gs.length + 1 := by simp [g0, List.length_append]
  have hg1 : g1.length = gs.length + 2 := by simp [g1, g0, List.length_append]
  have hg2 : g2.length = gs.length + 3 := by simp [g2, g1, g0, List.length_append]
  have hnot : evalAt inp g0 gs.length = !(evalAt inp gs c) := by
    simpa [g0] using evalAt_not inp gs c
  have hand : evalAt inp g1 g0.length = (evalAt inp g0 c && evalAt inp g0 t) := by
    simpa [g1] using evalAt_and inp g0 c t
  have hand' : evalAt inp g1 (gs.length + 1) = (evalAt inp gs c && evalAt inp gs t) := by
    have hc0 : evalAt inp g0 c = evalAt inp gs c := evalAt_append inp gs [.not c] c hc
    have ht0 : evalAt inp g0 t = evalAt inp gs t := evalAt_append inp gs [.not c] t ht
    simpa [hg0, hc0, ht0] using hand
  have hand2 : evalAt inp g2 g1.length =
      (evalAt inp g1 gs.length && evalAt inp g1 e) := by
    simpa [g2] using evalAt_and inp g1 gs.length e
  have hnot1 : evalAt inp g1 gs.length = !(evalAt inp gs c) := by
    rw [show evalAt inp g1 gs.length = evalAt inp g0 gs.length by
      simpa [g1] using evalAt_append inp g0 [.and c t] gs.length (by omega)]
    exact hnot
  have he1 : evalAt inp g1 e = evalAt inp gs e := by
    have he0 : evalAt inp g0 e = evalAt inp gs e := evalAt_append inp gs [.not c] e he
    rw [show evalAt inp g1 e = evalAt inp g0 e by
      simpa [g1] using evalAt_append inp g0 [.and c t] e (by omega)]
    exact he0
  have hand2' : evalAt inp g2 (gs.length + 2) =
      (!(evalAt inp gs c) && evalAt inp gs e) := by
    simpa [hg1, hnot1, he1] using hand2
  have hand1g2 : evalAt inp g2 (gs.length + 1) = (evalAt inp gs c && evalAt inp gs t) := by
    rw [show evalAt inp g2 (gs.length + 1) = evalAt inp g1 (gs.length + 1) by
      simpa [g2] using evalAt_append inp g1 [.and gs.length e] (gs.length + 1) (by omega)]
    exact hand'
  have hor : evalAt inp g3 g2.length =
      (evalAt inp g2 (gs.length + 1) || evalAt inp g2 (gs.length + 2)) := by
    simpa [g3] using evalAt_or inp g2 (gs.length + 1) (gs.length + 2)
  have hwire : iteWire gs = g2.length := by simp [iteWire, hg2]
  rw [hg3, hwire, hor, hand1g2, hand2']
  cases evalAt inp gs c <;> simp

def buildOrList : List Gate → List ℕ → List Gate
  | gs, [] => gs ++ [.const false]
  | gs, w :: ws => buildOrList gs ws ++ [.or w ((buildOrList gs ws).length - 1)]

def orWire (gs : List Gate) (ws : List ℕ) : ℕ :=
  (buildOrList gs ws).length - 1

lemma buildOrList_length (gs : List Gate) (ws : List ℕ) :
    (buildOrList gs ws).length = gs.length + ws.length + 1 := by
  induction ws with
  | nil => simp [buildOrList, List.length_append, List.length_cons, List.length_nil]
  | cons w ws ih =>
      simp only [buildOrList, List.length_append, List.length_cons, List.length_nil, ih]
      omega

lemma buildOrList_eq_append (gs : List Gate) (ws : List ℕ) :
    ∃ extra : List Gate, buildOrList gs ws = gs ++ extra := by
  induction ws with
  | nil => exact ⟨[.const false], by simp [buildOrList]⟩
  | cons w ws ih =>
      obtain ⟨extra, h⟩ := ih
      refine ⟨extra ++ [.or w ((buildOrList gs ws).length - 1)], ?_⟩
      simp [buildOrList, h, List.append_assoc]

lemma orWire_eq (gs : List Gate) (ws : List ℕ) :
    orWire gs ws = gs.length + ws.length := by
  simp [orWire, buildOrList_length]

lemma evalAt_orList {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < gs.length) :
    evalAt inp (buildOrList gs ws) (orWire gs ws) =
      ws.foldr (fun w acc => evalAt inp gs w || acc) false := by
  induction ws with
  | nil =>
      have hwire : orWire gs [] = gs.length := by
        simp [orWire, buildOrList, List.length_append, List.length_cons, List.length_nil]
      simp [buildOrList, hwire, evalAt_const]
  | cons w ws ih =>
      have hmem : ∀ x ∈ ws, x < gs.length := fun x hx => hws x (List.mem_cons_of_mem w hx)
      have hw : w < gs.length := hws w (List.mem_cons.2 (Or.inl rfl))
      have hrec := ih hmem
      obtain ⟨extra, hpre⟩ := buildOrList_eq_append gs ws
      have hlen := buildOrList_length gs ws
      have hw' : w < (buildOrList gs ws).length := by
        rw [hpre, List.length_append]
        omega
      have hidx : (buildOrList gs ws).length - 1 < (buildOrList gs ws).length := by omega
      have hor :=
        evalAt_or inp (buildOrList gs ws) w ((buildOrList gs ws).length - 1)
      have hwire : orWire gs (w :: ws) = (buildOrList gs ws).length := by
        simp [orWire, buildOrList, List.length_append, List.length_cons, List.length_nil]
      rw [hwire]
      have hdef : buildOrList gs (w :: ws) =
          buildOrList gs ws ++ [.or w ((buildOrList gs ws).length - 1)] := rfl
      rw [hdef, hor]
      have hwv : evalAt inp (buildOrList gs ws) w = evalAt inp gs w := by
        rw [hpre]
        exact evalAt_append inp gs extra w hw
      rw [hwv, show (buildOrList gs ws).length - 1 = orWire gs ws by rfl, hrec]
      rfl

def selectWires : List (ℕ × Bool) → List ℕ
  | [] => []
  | (_, false) :: rest => selectWires rest
  | (w, true) :: rest => w :: selectWires rest

lemma selectWires_lt {N : ℕ} (pairs : List (ℕ × Bool))
    (hp : ∀ p ∈ pairs, p.1 < N) : ∀ x ∈ selectWires pairs, x < N := by
  induction pairs with
  | nil =>
      intro x hx
      simp [selectWires] at hx
  | cons p rest ih =>
      rcases p with ⟨wire, bit⟩
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      cases bit with
      | false =>
          intro x hx
          exact ih hrest x (by simpa [selectWires] using hx)
      | true =>
          intro x hx
          have hdis : x = wire ∨ x ∈ selectWires rest := by
            simpa [selectWires, List.mem_cons] using hx
          rcases hdis with hEq | hx
          · rw [hEq]
            exact hp (wire, true) (List.mem_cons.2 (Or.inl rfl))
          · exact ih hrest x hx

lemma eval_selectWires {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (pairs : List (ℕ × Bool))
    (hp : ∀ p ∈ pairs, p.1 < gs.length) :
    evalAt inp (buildOrList gs (selectWires pairs)) (orWire gs (selectWires pairs)) =
      pairs.foldr (fun p acc => (evalAt inp gs p.1 && p.2) || acc) false := by
  induction pairs with
  | nil => simp [selectWires, evalAt_orList]
  | cons p rest ih =>
      rcases p with ⟨w, b⟩
      have hrest : ∀ q ∈ rest, q.1 < gs.length := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have ih' := ih hrest
      cases b with
      | false =>
          simpa [selectWires, List.foldr, Bool.and_false, Bool.false_or] using ih'
      | true =>
          have hw : w < gs.length := hp (w, true) (List.mem_cons.2 (Or.inl rfl))
          have hlt := selectWires_lt rest hrest
          have htail := evalAt_orList inp gs (selectWires rest) hlt
          rw [selectWires]
          rw [evalAt_orList inp gs (w :: selectWires rest) (by
            intro x hx
            have hx' : x = w ∨ x ∈ selectWires rest := by simpa [List.mem_cons] using hx
            rcases hx' with rfl | hx
            · exact hw
            · exact hlt x hx)]
          simp only [List.foldr, Bool.and_true]
          rw [← htail, ih']

def enum (α : Type) [Fintype α] : List α :=
  (List.finRange (Fintype.card α)).map (Fintype.equivFin α).symm

lemma mem_enum {α : Type} [Fintype α] (a : α) : a ∈ enum α := by
  refine List.mem_map.2 ⟨Fintype.equivFin α a, List.mem_finRange _, ?_⟩
  simp

def oneHot {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) {α : Type} (wire : α → ℕ) (a : α) : Prop :=
  evalAt inp gs (wire a) = true ∧ ∀ b, b ≠ a → evalAt inp gs (wire b) = false

def pairList {α : Type} [Fintype α] (wire : α → ℕ) (value : α → Bool) : List (ℕ × Bool) :=
  (enum α).map fun a => (wire a, value a)

lemma foldr_orAnd_true_iff {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) :
    ∀ l : List (ℕ × Bool),
      l.foldr (fun p acc => (evalAt inp gs p.1 && p.2) || acc) false = true ↔
        ∃ p ∈ l, evalAt inp gs p.1 = true ∧ p.2 = true
  | [] => by simp
  | p :: l => by
      simp only [List.foldr]
      have ih := foldr_orAnd_true_iff inp gs l
      constructor
      · intro h
        by_cases he : evalAt inp gs p.1 = true
        · by_cases hb : p.2 = true
          · exact ⟨p, List.mem_cons.2 (Or.inl rfl), he, hb⟩
          · have hb' : p.2 = false := Bool.eq_false_iff.mpr hb
            have htail :
                l.foldr (fun q acc => (evalAt inp gs q.1 && q.2) || acc) false = true := by
              simpa [he, hb', Bool.and_false, Bool.false_or] using h
            rw [ih] at htail
            rcases htail with ⟨q, hq, heq, hbq⟩
            exact ⟨q, List.mem_cons_of_mem p hq, heq, hbq⟩
        · have he' : evalAt inp gs p.1 = false := Bool.eq_false_iff.mpr he
          have htail :
              l.foldr (fun q acc => (evalAt inp gs q.1 && q.2) || acc) false = true := by
            simpa [he', Bool.false_and, Bool.false_or] using h
          rw [ih] at htail
          rcases htail with ⟨q, hq, heq, hbq⟩
          exact ⟨q, List.mem_cons_of_mem p hq, heq, hbq⟩
      · intro h
        rcases h with ⟨q, hq, he, hb⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · simp [he, hb]
        · have htail :
              l.foldr (fun r acc => (evalAt inp gs r.1 && r.2) || acc) false = true := by
            rw [ih]
            exact ⟨q, hq, he, hb⟩
          simp [htail]

lemma table_value {n : ℕ} {α : Type} [Fintype α] (inp : Fin n → Bool) (gs : List Gate)
    (wire : α → ℕ) (value : α → Bool) (a : α) (hhot : oneHot inp gs wire a) :
    (pairList wire value).foldr (fun p acc => (evalAt inp gs p.1 && p.2) || acc) false =
      value a := by
  cases hv : value a with
  | true =>
      have hiff := foldr_orAnd_true_iff (inp := inp) (gs := gs) (pairList wire value)
      have htrue : (pairList wire value).foldr
          (fun p acc => (evalAt inp gs p.1 && p.2) || acc) false = true := by
        rw [hiff]
        exact ⟨(wire a, true), List.mem_map.2 ⟨a, mem_enum a, by simp [hv]⟩, hhot.1, rfl⟩
      simpa [hv] using htrue
  | false =>
      have hiff := foldr_orAnd_true_iff (inp := inp) (gs := gs) (pairList wire value)
      have hfalse : (pairList wire value).foldr
          (fun p acc => (evalAt inp gs p.1 && p.2) || acc) false = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        rw [hiff] at htrue
        rcases htrue with ⟨p, hp, he, hb⟩
        rcases List.mem_map.1 hp with ⟨b, -, rfl⟩
        have hbEq : b = a := by
          by_contra hne
          exact Bool.false_ne_true ((hhot.2 b hne).symm.trans he)
        subst hbEq
        simp [hv] at hb
      simpa [hv] using hfalse


/-! ## Statement indices -/

section StmtIdx
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q1 q2 => pushCount q1 + pushCount q2
  | .goto _ => 0
  | .halt => 0

def pushAlong : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushAlong q + 1
  | .peek _ _ q => pushAlong q
  | .pop _ _ q => pushAlong q
  | .load _ q => pushAlong q
  | .branch _ q1 q2 => max (pushAlong q1) (pushAlong q2)
  | .goto _ => 0
  | .halt => 0

def funAt : TM2.Stmt Γ Λ σ → ℕ → Option (Σ k : K, σ → Γ k)
  | .push k f _, 0 => some ⟨k, f⟩
  | .push _ _ q, n + 1 => funAt q n
  | .peek _ _ q, i => funAt q i
  | .pop _ _ q, i => funAt q i
  | .load _ q, i => funAt q i
  | .branch _ q1 q2, i =>
      if i < pushCount q1 then funAt q1 i else funAt q2 (i - pushCount q1)
  | .goto _, _ => none
  | .halt, _ => none

lemma funAt_lt (q : TM2.Stmt Γ Λ σ) (i : ℕ) (p : Σ k : K, σ → Γ k)
    (h : funAt q i = some p) : i < pushCount q := by
  induction q generalizing i with
  | halt => simp [funAt] at h
  | goto _ => simp [funAt] at h
  | load _ q ih =>
      exact ih i h
  | peek _ _ q ih =>
      exact ih i (by simpa [funAt] using h)
  | pop _ _ q ih =>
      exact ih i (by simpa [funAt] using h)
  | push _ _ q ih =>
      cases i with
      | zero => simp [pushCount]
      | succ i =>
          have hi := ih i (by simpa [funAt] using h)
          simp only [pushCount]
          omega
  | branch _ q1 q2 ih1 ih2 =>
      by_cases hi : i < pushCount q1
      · have := ih1 i (by simpa [funAt, hi] using h)
        simp only [pushCount]
        omega
      · have := ih2 (i - pushCount q1) (by simpa [funAt, hi] using h)
        simp only [pushCount]
        omega

end StmtIdx

/-! ## Tokens, one machine step, and the length bound -/

def maxPush (M : FinTM2) : ℕ :=
  ((Finset.univ : Finset M.Λ).toList.map fun l => pushCount (M.m l)).foldr Nat.max 0

def pushBound (M : FinTM2) : ℕ := maxPush M + 1

def pushAlongMax (M : FinTM2) : ℕ :=
  ((Finset.univ : Finset M.Λ).toList.map fun l => pushAlong (M.m l)).foldr Nat.max 0

lemma le_foldr_max {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.foldr Nat.max 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      rw [List.foldr]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

lemma pushCount_le_maxPush (M : FinTM2) (lab : M.Λ) : pushCount (M.m lab) ≤ maxPush M := by
  unfold maxPush
  exact le_foldr_max (List.mem_map.2 ⟨lab, by simp, rfl⟩)

lemma pushAlong_le_max (M : FinTM2) (lab : M.Λ) : pushAlong (M.m lab) ≤ pushAlongMax M := by
  unfold pushAlongMax
  exact le_foldr_max (List.mem_map.2 ⟨lab, by simp, rfl⟩)

lemma pushBound_pos (M : FinTM2) : 0 < pushBound M := by
  simp [pushBound]

local instance pushBound_neZero (M : FinTM2) : NeZero (pushBound M) :=
  ⟨Nat.ne_of_gt (pushBound_pos M)⟩

lemma ofNat_val (M : FinTM2) {a : ℕ} (ha : a < pushBound M) :
    (Fin.ofNat (pushBound M) a).val = a := Nat.mod_eq_of_lt ha

inductive Tok (M : FinTM2)
  | input (b : Bool)
  | push (lab : M.Λ) (idx : Fin (pushBound M)) (v : M.σ) (k : M.K)

def Tok.toSum (M : FinTM2) : Tok M → Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K)
  | .input b => .inl b
  | .push lab idx v k => .inr ⟨lab, idx, v, k⟩

def Tok.ofSum (M : FinTM2) : Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K) → Tok M
  | .inl b => .input b
  | .inr ⟨lab, idx, v, k⟩ => .push lab idx v k

def Tok.sumEquiv (M : FinTM2) : Tok M ≃ Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K) where
  toFun := Tok.toSum M
  invFun := Tok.ofSum M
  left_inv := by intro t; cases t <;> rfl
  right_inv := by intro s; cases s <;> rfl

local instance (M : FinTM2) : Fintype (Tok M) :=
  Fintype.ofEquiv (Bool ⊕ (M.Λ × Fin (pushBound M) × M.σ × M.K)) (Tok.sumEquiv M).symm

variable {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool)

def decode (k : M.K) : Tok M → Option (M.Γ k)
  | .input b => if h : k = M.k₀ then some (h.symm ▸ inpA.invFun b) else none
  | .push lab idx v k' =>
      if _hk : k' = k then
        if _hidx : idx.val < pushCount (M.m lab) then
          match funAt (M.m lab) idx.val with
          | some ⟨k'', f⟩ => if hk'' : k'' = k then some (hk''.symm ▸ f v) else none
          | none => none
        else none
      else none

def decodeList (k : M.K) : List (Tok M) → Option (List (M.Γ k))
  | [] => some []
  | c :: cs =>
      match decode inpA k c with
      | none => none
      | some g => (decodeList k cs).map (g :: ·)

lemma decode_push {lab : M.Λ} {idx : Fin (pushBound M)} {v : M.σ} {k : M.K}
    {f : M.σ → M.Γ k} (hidx : idx.val < pushCount (M.m lab))
    (hfun : funAt (M.m lab) idx.val = some ⟨k, f⟩) :
    decode inpA k (Tok.push lab idx v k) = some (f v) := by
  simp [decode, hidx, hfun]

lemma decodeList_cons_some {k : M.K} {c : Tok M} {cs : List (Tok M)} {g : M.Γ k}
    {t : List (M.Γ k)} (hc : decode inpA k c = some g) (ht : decodeList inpA k cs = some t) :
    decodeList inpA k (c :: cs) = some (g :: t) := by
  simp [decodeList, hc, ht]

lemma decodeList_cons_inv {k : M.K} {c : Tok M} {cs : List (Tok M)} {real : List (M.Γ k)}
    (h : decodeList inpA k (c :: cs) = some real) :
    ∃ g t, decode inpA k c = some g ∧ decodeList inpA k cs = some t ∧ real = g :: t := by
  simp only [decodeList] at h
  cases hc : decode inpA k c with
  | none => simp [hc] at h
  | some g =>
      simp only [hc] at h
      cases ht : decodeList inpA k cs with
      | none => simp [ht] at h
      | some t =>
          simp [ht] at h
          exact ⟨g, t, rfl, rfl, h.symm⟩

def exec (lab : M.Λ) (base : ℕ) : TM2.Stmt M.Γ M.Λ M.σ → M.σ → (M.K → List (Tok M)) →
      Option M.Λ × M.σ × (M.K → List (Tok M))
  | .push k _ q, v, S =>
      let idx := Fin.ofNat (pushBound M) base
      exec lab (base + 1) q v (Function.update S k (Tok.push lab idx v k :: S k))
  | .pop k g q, v, S =>
      let sym := match (S k).head? with
        | none => none
        | some c => decode inpA k c
      exec lab base q (g v sym) (Function.update S k (S k).tail)
  | .peek k g q, v, S =>
      let sym := match (S k).head? with
        | none => none
        | some c => decode inpA k c
      exec lab base q (g v sym) S
  | .load a q, v, S => exec lab base q (a v) S
  | .branch c q1 q2, v, S =>
      if c v then exec lab base q1 v S else exec lab (base + pushCount q1) q2 v S
  | .goto f, v, S => (some (f v), v, S)
  | .halt, v, S => (none, v, S)

/-- Boundary: one statement pushes at most `pushAlong` symbols onto any one stack. -/
lemma exec_len (lab : M.Λ) (base : ℕ) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : M.K → List (Tok M)) (k : M.K) :
    ((exec inpA lab base q v S).2.2 k).length ≤ (S k).length + pushAlong q := by
  induction q generalizing base v S with
  | halt => simp [exec, pushAlong]
  | goto _ => simp [exec, pushAlong]
  | load a q ih => simpa [exec, pushAlong] using ih base (a v) S
  | peek kpeek g q ih =>
      simpa [exec, pushAlong] using
        ih base (g v (match (S kpeek).head? with
          | none => none
          | some c => decode inpA kpeek c)) S
  | pop kpop g q ih =>
      set S' := Function.update S kpop (S kpop).tail
      have htail : (S' k).length ≤ (S k).length := by
        by_cases hk : kpop = k
        · subst hk
          simp only [S', Function.update_self]
          cases S kpop <;> simp
        · have hk' : k ≠ kpop := Ne.symm hk
          simp [S', hk']
      have h := ih base (g v (match (S kpop).head? with
        | none => none
        | some c => decode inpA kpop c)) S'
      have hle := Nat.le_trans h (Nat.add_le_add_right htail (pushAlong q))
      simpa [exec, pushAlong, S'] using hle
  | push kpush _ q ih =>
      set tok := Tok.push lab (Fin.ofNat (pushBound M) base) v kpush
      set S' := Function.update S kpush (tok :: S kpush)
      have hpush : (S' k).length ≤ (S k).length + 1 := by
        by_cases hk : kpush = k
        · subst hk
          simp [S', tok, Function.update_self]
        · have hk' : k ≠ kpush := Ne.symm hk
          simp [S', tok, hk']
      have h := ih (base + 1) v S'
      have hle := Nat.le_trans h (Nat.add_le_add_right hpush (pushAlong q))
      have hcomm : (S k).length + 1 + pushAlong q = (S k).length + (pushAlong q + 1) := by
        omega
      simpa [exec, pushAlong, S', tok, hcomm] using hle
  | branch _ q1 q2 ih1 ih2 =>
      simp only [exec, pushAlong]
      split
      · exact (ih1 base v S).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
      · exact (ih2 (base + pushCount q1) v S).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)

/-- One pinned statement agrees with `stepAux` on stacks that decode. -/
theorem exec_agrees (lab : M.Λ) (base : ℕ) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (toks : M.K → List (Tok M)) (real : ∀ k : M.K, List (M.Γ k))
    (hfun : ∀ i, i < pushCount q → funAt (M.m lab) (base + i) = funAt q i)
    (hbase : base + pushCount q ≤ pushBound M)
    (hrep : ∀ k, decodeList inpA k (toks k) = some (real k)) :
    let r := exec inpA lab base q v toks
    let c := stepAux q v real
    r.1 = c.l ∧ r.2.1 = c.var ∧ ∀ k, decodeList inpA k (r.2.2 k) = some (c.stk k) := by
  induction q generalizing base v toks real with
  | halt =>
      simp [exec, stepAux, hrep]
  | goto f =>
      simp [exec, stepAux, hrep]
  | load a q ih =>
      have hfun' : ∀ i, i < pushCount q → funAt (M.m lab) (base + i) = funAt q i := by
        intro i hi
        simpa [funAt, pushCount] using hfun i hi
      have hbase' : base + pushCount q ≤ pushBound M := by
        simpa [pushCount] using hbase
      simpa [exec, stepAux] using ih base (a v) toks real hfun' hbase' hrep
  | peek kpeek g q ih =>
      have hsym : (match (toks kpeek).head? with
          | none => none
          | some c => decode inpA kpeek c) = (real kpeek).head? := by
        cases htok : toks kpeek with
        | nil =>
            have hempty : real kpeek = [] := by
              have h := hrep kpeek
              simp [htok, decodeList] at h
              exact h
            simp [hempty]
        | cons c cs =>
            rcases decodeList_cons_inv inpA (by simpa [htok] using hrep kpeek) with
              ⟨s, t, hc, ht, hr⟩
            simp [hc, hr, List.head?]
      have hfun' : ∀ i, i < pushCount q → funAt (M.m lab) (base + i) = funAt q i := by
        intro i hi
        simpa [funAt, pushCount] using hfun i hi
      have hbase' : base + pushCount q ≤ pushBound M := by simpa [pushCount] using hbase
      have h := ih base (g v (real kpeek).head?) toks real hfun' hbase' hrep
      simp only [exec, stepAux]
      rw [hsym]
      exact h
  | pop kpop g q ih =>
      have hsym : (match (toks kpop).head? with
          | none => none
          | some c => decode inpA kpop c) = (real kpop).head? := by
        cases htok : toks kpop with
        | nil =>
            have hempty : real kpop = [] := by
              have h := hrep kpop
              simp [htok, decodeList] at h
              exact h
            simp [hempty]
        | cons c cs =>
            rcases decodeList_cons_inv inpA (by simpa [htok] using hrep kpop) with ⟨s, t, hc, _, hr⟩
            simp [hc, hr]
      set toks' := Function.update toks kpop (toks kpop).tail
      set real' := Function.update real kpop (real kpop).tail
      have hrep' : ∀ k, decodeList inpA k (toks' k) = some (real' k) := by
        intro k
        by_cases hk : kpop = k
        · subst hk
          simp only [toks', real', Function.update_self]
          cases htok : toks kpop with
          | nil =>
              have hempty : real kpop = [] := by
                have h := hrep kpop
                simp [htok, decodeList] at h
                exact h
              simp [hempty, decodeList]
          | cons c cs =>
              rcases decodeList_cons_inv inpA (by simpa [htok] using hrep kpop) with
                ⟨_, t, _, ht, hr⟩
              simpa [htok, hr] using ht
        · have hk' : k ≠ kpop := Ne.symm hk
          simp [toks', real', hk', hrep k]
      have hfun' : ∀ i, i < pushCount q → funAt (M.m lab) (base + i) = funAt q i := by
        intro i hi
        simpa [funAt, pushCount] using hfun i hi
      have hbase' : base + pushCount q ≤ pushBound M := by simpa [pushCount] using hbase
      have h := ih base (g v (real kpop).head?) toks' real' hfun' hbase' hrep'
      simp only [exec, stepAux]
      rw [hsym]
      exact h
  | push kpush f q ih =>
      have hzero : 0 < pushCount (TM2.Stmt.push kpush f q) := by simp [pushCount]
      have hAt : funAt (M.m lab) base = some ⟨kpush, f⟩ := by
        simpa [funAt] using hfun 0 hzero
      have hlt : base < pushBound M := by
        have hcount := funAt_lt (M.m lab) base ⟨kpush, f⟩ hAt
        have hle := pushCount_le_maxPush M lab
        simp only [pushBound]
        omega
      have hidx : (Fin.ofNat (pushBound M) base).val = base := ofNat_val M hlt
      have hdec : decode inpA kpush (Tok.push lab (Fin.ofNat (pushBound M) base) v kpush) =
          some (f v) := by
        refine decode_push inpA ?_ ?_
        · rw [hidx]
          exact funAt_lt _ _ _ hAt
        · rw [hidx]
          exact hAt
      set toks' := Function.update toks kpush
        (Tok.push lab (Fin.ofNat (pushBound M) base) v kpush :: toks kpush)
      set real' := Function.update real kpush (f v :: real kpush)
      have hrep' : ∀ k, decodeList inpA k (toks' k) = some (real' k) := by
        intro k
        by_cases hk : kpush = k
        · subst hk
          simp only [toks', real', Function.update_self]
          exact decodeList_cons_some inpA hdec (hrep kpush)
        · have hk' : k ≠ kpush := Ne.symm hk
          simp [toks', real', hk', hrep k]
      have hfun' : ∀ i, i < pushCount q → funAt (M.m lab) (base + 1 + i) = funAt q i := by
        intro i hi
        have hi' : i + 1 < pushCount (TM2.Stmt.push kpush f q) := by
          simp [pushCount] at hi ⊢
          omega
        have h := hfun (i + 1) hi'
        simpa [funAt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
      have hbase' : base + 1 + pushCount q ≤ pushBound M := by
        have := hbase
        simp only [pushCount] at this
        omega
      have h := ih (base + 1) v toks' real' hfun' hbase' hrep'
      simpa [exec, stepAux, toks', real'] using h
  | branch c q1 q2 ih1 ih2 =>
      by_cases hc : c v
      · have hfun' : ∀ i, i < pushCount q1 → funAt (M.m lab) (base + i) = funAt q1 i := by
          intro i hi
          have hi' : i < pushCount (TM2.Stmt.branch c q1 q2) := by
            simp [pushCount]
            omega
          have h := hfun i hi'
          simpa [funAt, hi] using h
        have hbase' : base + pushCount q1 ≤ pushBound M := by
          have hle : pushCount q1 ≤ pushCount (TM2.Stmt.branch c q1 q2) := by
            simp [pushCount]
          omega
        have h := ih1 base v toks real hfun' hbase' hrep
        simpa [exec, stepAux, hc] using h
      · have hfun' : ∀ i, i < pushCount q2 →
            funAt (M.m lab) (base + pushCount q1 + i) = funAt q2 i := by
          intro i hi
          have hi' : pushCount q1 + i < pushCount (TM2.Stmt.branch c q1 q2) := by
            simp [pushCount]
            omega
          have h := hfun (pushCount q1 + i) hi'
          have hlt : ¬ pushCount q1 + i < pushCount q1 := by omega
          simpa [funAt, hlt, Nat.add_sub_cancel_left, Nat.add_assoc] using h
        have hbase' : base + pushCount q1 + pushCount q2 ≤ pushBound M := by
          simpa [pushCount, Nat.add_assoc] using hbase
        have h := ih2 (base + pushCount q1) v toks real hfun' hbase' hrep
        simpa [exec, stepAux, hc] using h

/-! ## One-hot configurations and the input initializer -/

def OneHotAt {m : ℕ} {α : Type} [DecidableEq α] (inp : Fin m → Bool) (gs : List Gate)
    (wire : α → ℕ) (a : α) : Prop :=
  ∀ x, evalAt inp gs (wire x) = decide (x = a)

structure ConfigWires (M : FinTM2) (cap : ℕ) where
  label : Option M.Λ → ℕ
  state : M.σ → ℕ
  cell : M.K → Fin cap → Option (Tok M) → ℕ

structure ConfigWires.Represents {M : FinTM2} {m cap : ℕ} [DecidableEq M.Λ] [DecidableEq M.σ]
    [DecidableEq (Tok M)] (inp : Fin m → Bool) (gs : List Gate) (cw : ConfigWires M cap)
    (lbl : Option M.Λ) (st : M.σ) (stk : M.K → List (Tok M)) : Prop where
  valid_label : ∀ x, cw.label x < gs.length
  valid_state : ∀ s, cw.state s < gs.length
  valid_cell : ∀ k i t, cw.cell k i t < gs.length
  label_oh : OneHotAt inp gs cw.label lbl
  state_oh : OneHotAt inp gs cw.state st
  cell_oh : ∀ k (i : Fin cap), OneHotAt inp gs (cw.cell k i) (getElem? (stk k) i.val)

lemma ConfigWires.Represents.mono {M : FinTM2} {m cap : ℕ} [DecidableEq M.Λ] [DecidableEq M.σ]
    [DecidableEq (Tok M)] {inp : Fin m → Bool} {gs extra : List Gate} {cw : ConfigWires M cap}
    {lbl : Option M.Λ} {st : M.σ} {stk : M.K → List (Tok M)}
    (h : ConfigWires.Represents inp gs cw lbl st stk) :
    ConfigWires.Represents inp (gs ++ extra) cw lbl st stk where
  valid_label x := Nat.lt_of_lt_of_le (h.valid_label x) (by simp [List.length_append])
  valid_state s := Nat.lt_of_lt_of_le (h.valid_state s) (by simp [List.length_append])
  valid_cell k i t := Nat.lt_of_lt_of_le (h.valid_cell k i t) (by simp [List.length_append])
  label_oh x := by rw [evalAt_append inp gs extra _ (h.valid_label x), h.label_oh x]
  state_oh s := by rw [evalAt_append inp gs extra _ (h.valid_state s), h.state_oh s]
  cell_oh k i t := by rw [evalAt_append inp gs extra _ (h.valid_cell k i t), h.cell_oh k i t]

def falseW : ℕ := 0
def trueW : ℕ := 1
/-- Input bit `i` lives at index `2 + 2i`, and its negation at `3 + 2i`. -/
def bitW (i : ℕ) : ℕ := 2 + 2 * i
def notBitW (i : ℕ) : ℕ := 3 + 2 * i

def initGates : ℕ → List Gate
  | 0 => [.const false, .const true]
  | n + 1 => initGates n ++ [.input n, .not (bitW n)]

lemma initGates_length (n : ℕ) : (initGates n).length = 2 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [initGates, List.length_append, List.length_cons, List.length_nil, ih, bitW]
      omega

lemma initGates_succ (n : ℕ) : initGates (n + 1) = initGates n ++ [.input n, .not (bitW n)] := rfl

lemma eval_init_false {m n : ℕ} (inp : Fin m → Bool) :
    evalAt inp (initGates n) falseW = false := by
  induction n with
  | zero =>
      have h0 := evalAt_const inp [] false
      have happ := evalAt_append inp [.const false] [.const true] 0 (by simp)
      simpa [initGates, falseW] using happ.trans h0
  | succ n ih =>
      rw [initGates_succ, evalAt_append inp (initGates n) _ falseW
        (by simp [falseW, initGates_length])]
      exact ih

lemma eval_init_true {m n : ℕ} (inp : Fin m → Bool) :
    evalAt inp (initGates n) trueW = true := by
  induction n with
  | zero =>
      simpa [initGates, trueW] using evalAt_const inp [.const false] true
  | succ n ih =>
      rw [initGates_succ, evalAt_append inp (initGates n) _ trueW
        (by simp [trueW, initGates_length])]
      exact ih

lemma eval_init_bit {m n : ℕ} (inp : Fin m → Bool) (hn : n ≤ m) (i : Fin n) :
    evalAt inp (initGates n) (bitW i.val) = inp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [initGates_succ]
      by_cases hlt : i.val < n
      · have hpos : bitW i.val < (initGates n).length := by
          rw [initGates_length, bitW]; omega
        rw [evalAt_append inp (initGates n) _ (bitW i.val) hpos]
        exact ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)) ⟨i.val, hlt⟩
      · have hlast : i.val = n := by omega
        have hidx : bitW i.val = (initGates n).length := by
          rw [initGates_length, bitW, hlast]; omega
        have hinp := evalAt_input inp (initGates n) n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
        rw [show initGates n ++ [.input n, .not (bitW n)] =
            (initGates n ++ [.input n]) ++ [.not (bitW n)] by simp]
        have happ := evalAt_append inp (initGates n ++ [.input n]) [.not (bitW n)]
          (initGates n).length (by simp)
        rw [hidx, happ, hinp]
        simp [hlast]

lemma eval_init_not {m n : ℕ} (inp : Fin m → Bool) (hn : n ≤ m) (i : Fin n) :
    evalAt inp (initGates n) (notBitW i.val) = !(inp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [initGates_succ]
      by_cases hlt : i.val < n
      · have hpos : notBitW i.val < (initGates n).length := by
          rw [initGates_length, notBitW]; omega
        rw [evalAt_append inp (initGates n) _ (notBitW i.val) hpos]
        exact ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)) ⟨i.val, hlt⟩
      · have hlast : i.val = n := by omega
        have hidx : notBitW i.val = (initGates n).length + 1 := by
          rw [initGates_length, notBitW, hlast]; omega
        have hbitIdx : bitW n = (initGates n).length := by
          rw [initGates_length, bitW]; omega
        rw [show ([Gate.input n, Gate.not (bitW n)] : List Gate) =
            [Gate.input n] ++ [Gate.not (bitW n)] from rfl]
        rw [← List.append_assoc]
        rw [hidx]
        have hnot := evalAt_not inp (initGates n ++ [Gate.input n]) (bitW n)
        have hlen : (initGates n ++ [Gate.input n]).length = (initGates n).length + 1 := by
          rw [List.length_append, List.length_singleton]
        rw [hlen] at hnot
        rw [hnot, hbitIdx]
        have hread := evalAt_input inp (initGates n) n
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
        rw [hread]
        simp [hlast]

local instance decEqΛ (M : FinTM2) : DecidableEq M.Λ := Classical.decEq _
local instance decEqσ (M : FinTM2) : DecidableEq M.σ := Classical.decEq _
local instance decEqTok (M : FinTM2) : DecidableEq (Tok M) := Classical.decEq _

def initLabelWire (M : FinTM2) (x : Option M.Λ) : ℕ :=
  if x = some M.main then trueW else falseW

def initStateWire (M : FinTM2) (s : M.σ) : ℕ :=
  if s = M.initialState then trueW else falseW

lemma flag_eval {m : ℕ} {α : Type} [DecidableEq α] {n : ℕ} (inp : Fin m → Bool) (a x : α) :
    evalAt inp (initGates n) (if x = a then trueW else falseW) = decide (x = a) := by
  by_cases hx : x = a
  · simp [hx, eval_init_true]
  · simp [hx, eval_init_false]

/-- One-hot wires for the initial label and state. Stack cells are filled by `initCellWire`. -/
def initHeadWires (M : FinTM2) (cap : ℕ) (cell : M.K → Fin cap → Option (Tok M) → ℕ) :
    ConfigWires M cap where
  label := initLabelWire M
  state := initStateWire M
  cell := cell

lemma initLabel_oh {M : FinTM2} {m n : ℕ} (inp : Fin m → Bool) :
    OneHotAt inp (initGates n) (initLabelWire M) (some M.main) := by
  intro x
  simpa [initLabelWire] using flag_eval inp (some M.main) x

lemma initState_oh {M : FinTM2} {m n : ℕ} (inp : Fin m → Bool) :
    OneHotAt inp (initGates n) (initStateWire M) M.initialState := by
  intro s
  simpa [initStateWire] using flag_eval inp M.initialState s

lemma bitEncode_listBool_length (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
      rw [show bitEncode (b :: t) = delimit (bitEncode b) ++ bitEncode t by rfl,
        List.length_append, length_delimit, show bitEncode b = [b] by rfl, ih]
      simp
      omega

lemma bitEncode_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = [true, b, false] ++ bitEncode t := by
  rw [show bitEncode (b :: t) = delimit (bitEncode b) ++ bitEncode t by rfl]
  rfl


lemma prefix3_length (b : Bool) : ([true, b, false] : List Bool).length = 3 := by
  simp [List.length_cons, List.length_nil]

lemma bitEncode_at (x : List Bool) (r : ℕ) (hr : r < x.length) :
    (bitEncode x)[3 * r]? = some true ∧
    (bitEncode x)[3 * r + 1]? = some (x[r]'hr) ∧
    (bitEncode x)[3 * r + 2]? = some false := by
  induction x generalizing r with
  | nil => simp at hr
  | cons b t ih =>
      rw [bitEncode_bool_cons]
      cases r with
      | zero =>
          refine ⟨?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by simp)]
            simp
          · rw [List.getElem?_append_left (by simp)]
            simp
          · rw [List.getElem?_append_left (by simp)]
            simp
      | succ r =>
          have hr' : r < t.length := by simp at hr; omega
          obtain ⟨h0, h1, h2⟩ := ih r hr'
          have hlen := prefix3_length b
          refine ⟨?_, ?_, ?_⟩
          · have e : 3 * (r + 1) = 3 + 3 * r := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h0
          · have e : 3 * (r + 1) + 1 = 3 + (3 * r + 1) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen, List.getElem_cons_succ] using h1
          · have e : 3 * (r + 1) + 2 = 3 + (3 * r + 2) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h2

/-- Wire for one optional token at tape index `i`.
Occupied input cells use the `bitEncode` pattern. -/
def initCellWire {M : FinTM2} (n : ℕ) (k : M.K) (i : ℕ) (t : Option (Tok M)) : ℕ :=
  if k = M.k₀ ∧ i < 3 * n then
    if i % 3 = 0 then
      if t = some (Tok.input true) then trueW else falseW
    else if i % 3 = 1 then
      if t = some (Tok.input true) then bitW (i / 3)
      else if t = some (Tok.input false) then notBitW (i / 3)
      else falseW
    else
      if t = some (Tok.input false) then trueW else falseW
  else
    if t = none then trueW else falseW

lemma div_three_lt {i n : ℕ} (h : i < 3 * n) : i / 3 < n := by
  have h3 : 0 < 3 := by omega
  exact (Nat.div_lt_iff_lt_mul h3).2 (by simpa [Nat.mul_comm] using h)

lemma initCellWire_lt {M : FinTM2} (n : ℕ) (k : M.K) (i : ℕ) (t : Option (Tok M)) :
    initCellWire n k i t < (initGates n).length := by
  have hlen : (initGates n).length = 2 * n + 2 := initGates_length n
  unfold initCellWire
  by_cases hocc : k = M.k₀ ∧ i < 3 * n
  · rw [if_pos hocc]
    by_cases h0 : i % 3 = 0
    · rw [if_pos h0]
      by_cases ht : t = some (Tok.input true)
      · rw [if_pos ht, trueW, hlen]; omega
      · rw [if_neg ht, falseW, hlen]; omega
    · rw [if_neg h0]
      by_cases h1 : i % 3 = 1
      · rw [if_pos h1]
        have hr : i / 3 < n := div_three_lt hocc.2
        by_cases ht : t = some (Tok.input true)
        · rw [if_pos ht, bitW, hlen]; omega
        · rw [if_neg ht]
          by_cases hf : t = some (Tok.input false)
          · rw [if_pos hf, notBitW, hlen]; omega
          · rw [if_neg hf, falseW, hlen]; omega
      · rw [if_neg h1]
        by_cases hf : t = some (Tok.input false)
        · rw [if_pos hf, trueW, hlen]; omega
        · rw [if_neg hf, falseW, hlen]; omega
  · rw [if_neg hocc]
    by_cases ht : t = none
    · rw [if_pos ht, trueW, hlen]; omega
    · rw [if_neg ht, falseW, hlen]; omega

def initToks (M : FinTM2) (x : List Bool) (k : M.K) : List (Tok M) :=
  if k = M.k₀ then (bitEncode x).map Tok.input else []

lemma initToks_getElem? (M : FinTM2) (x : List Bool) (k : M.K) (i : ℕ) :
    getElem? (initToks M x k) i =
      if k = M.k₀ then Option.map Tok.input (getElem? (bitEncode x) i) else none := by
  simp only [initToks]
  by_cases hk : k = M.k₀
  · simp [hk, List.getElem?_map]
  · simp [hk]

lemma initCellWire_oh {M : FinTM2} {n : ℕ} (inp : Fin n → Bool) (k : M.K) (i : ℕ) :
    OneHotAt inp (initGates n) (initCellWire n k i)
      (getElem? (initToks M (List.ofFn inp) k) i) := by
  intro t
  rw [initToks_getElem?]
  by_cases hk : k = M.k₀
  · rw [if_pos hk]
    by_cases hi : i < 3 * n
    · have hr : i / 3 < n := div_three_lt hi
      have hlen : (List.ofFn inp).length = n := List.length_ofFn
      have hat := bitEncode_at (List.ofFn inp) (i / 3) (by simpa [hlen] using hr)
      have hget : (List.ofFn inp)[i / 3]'(by simpa [hlen] using hr) = inp ⟨i / 3, hr⟩ := by
        simp [List.getElem_ofFn]
      unfold initCellWire
      rw [if_pos (And.intro hk hi)]
      by_cases h0 : i % 3 = 0
      · rw [if_pos h0]
        have hidx : i = 3 * (i / 3) := by omega
        have henc : getElem? (bitEncode (List.ofFn inp)) i = some true := by
          rw [hidx]; exact hat.1
        rw [henc, Option.map_some]
        exact flag_eval inp (some (Tok.input true)) t
      · rw [if_neg h0]
        by_cases h1 : i % 3 = 1
        · rw [if_pos h1]
          have hidx : i = 3 * (i / 3) + 1 := by omega
          have henc : getElem? (bitEncode (List.ofFn inp)) i =
              some (inp ⟨i / 3, hr⟩) := by
            have h := hat.2.1
            rw [hget] at h
            conv_lhs => rw [hidx]
            exact h
          rw [henc, Option.map_some]
          have hbitv := eval_init_bit inp (le_refl n) ⟨i / 3, hr⟩
          have hnot := eval_init_not inp (le_refl n) ⟨i / 3, hr⟩
          by_cases hb : inp ⟨i / 3, hr⟩ = true
          · by_cases ht : t = some (Tok.input true)
            · rw [if_pos ht, hbitv, hb, ht]; simp
            · by_cases hf : t = some (Tok.input false)
              · rw [if_neg ht, if_pos hf, hnot, hb, hf]; simp
              · rw [if_neg ht, if_neg hf, eval_init_false, hb]; simp [ht]
          · have hb' : inp ⟨i / 3, hr⟩ = false := Bool.eq_false_iff.mpr hb
            by_cases ht : t = some (Tok.input true)
            · rw [if_pos ht, hbitv, hb', ht]; simp
            · by_cases hf : t = some (Tok.input false)
              · rw [if_neg ht, if_pos hf, hnot, hb', hf]; simp
              · rw [if_neg ht, if_neg hf, eval_init_false, hb']; simp [hf]
        · rw [if_neg h1]
          have hidx : i = 3 * (i / 3) + 2 := by
            have hlt : i % 3 < 3 := Nat.mod_lt i (by omega)
            omega
          have henc : getElem? (bitEncode (List.ofFn inp)) i = some false := by
            rw [hidx]; exact hat.2.2
          rw [henc, Option.map_some]
          exact flag_eval inp (some (Tok.input false)) t
    · have hnone : getElem? (bitEncode (List.ofFn inp)) i = none := by
        rw [List.getElem?_eq_none_iff, bitEncode_listBool_length, List.length_ofFn]
        omega
      rw [hnone, Option.map_none]
      unfold initCellWire
      have hocc : ¬(k = M.k₀ ∧ i < 3 * n) := fun h => hi h.2
      rw [if_neg hocc]
      by_cases ht : t = none
      · rw [if_pos ht, ht, eval_init_true]; simp
      · rw [if_neg ht, eval_init_false]; simp [ht]
  · rw [if_neg hk]
    unfold initCellWire
    have hocc : ¬(k = M.k₀ ∧ i < 3 * n) := fun h => hk h.1
    rw [if_neg hocc]
    by_cases ht : t = none
    · rw [if_pos ht, ht, eval_init_true]; simp
    · rw [if_neg ht, eval_init_false]; simp [ht]

def initWires (M : FinTM2) (n cap : ℕ) : ConfigWires M cap :=
  initHeadWires M cap fun k i t => initCellWire n k i.val t

theorem init_represents {M : FinTM2} {n cap : ℕ} (inp : Fin n → Bool) :
    ConfigWires.Represents inp (initGates n) (initWires M n cap)
      (some M.main) M.initialState (initToks M (List.ofFn inp)) where
  valid_label x := by
    simp only [initWires, initHeadWires, initLabelWire]
    by_cases hx : x = some M.main
    · simp [hx, trueW, initGates_length]
    · simp [hx, falseW, initGates_length]
  valid_state s := by
    simp only [initWires, initHeadWires, initStateWire]
    by_cases hs : s = M.initialState
    · simp [hs, trueW, initGates_length]
    · simp [hs, falseW, initGates_length]
  valid_cell k i t := by
    simp only [initWires, initHeadWires]
    exact initCellWire_lt n k i.val t
  label_oh := by
    simpa [initWires, initHeadWires] using initLabel_oh (M := M) inp
  state_oh := by
    simpa [initWires, initHeadWires] using initState_oh (M := M) inp
  cell_oh k i := by
    simpa [initWires, initHeadWires] using initCellWire_oh (M := M) inp k i.val

/-! ## One step of the pinned machine -/

/-- Constant false and true remain available at `falseW` and `trueW`. -/
structure BoolRails {m : ℕ} (inp : Fin m → Bool) (gs : List Gate) : Prop where
  false_lt : falseW < gs.length
  true_lt : trueW < gs.length
  false_eval : evalAt inp gs falseW = false
  true_eval : evalAt inp gs trueW = true

lemma BoolRails.mono {m : ℕ} {inp : Fin m → Bool} {gs extra : List Gate}
    (h : BoolRails inp gs) : BoolRails inp (gs ++ extra) where
  false_lt := Nat.lt_of_lt_of_le h.false_lt (by simp [List.length_append])
  true_lt := Nat.lt_of_lt_of_le h.true_lt (by simp [List.length_append])
  false_eval := by rw [evalAt_append inp gs extra _ h.false_lt, h.false_eval]
  true_eval := by rw [evalAt_append inp gs extra _ h.true_lt, h.true_eval]

lemma rails_init {m n : ℕ} (inp : Fin m → Bool) : BoolRails inp (initGates n) where
  false_lt := by simp [falseW, initGates_length]
  true_lt := by simp [trueW, initGates_length]
  false_eval := eval_init_false inp
  true_eval := eval_init_true inp

lemma OneHotAt.toOneHot {m : ℕ} {α : Type} [DecidableEq α] {inp : Fin m → Bool}
    {gs : List Gate} {wire : α → ℕ} {a : α} (h : OneHotAt inp gs wire a) :
    oneHot inp gs wire a := by
  refine ⟨?_, ?_⟩
  · simpa using h a
  · intro b hb
    have hb' : decide (b = a) = false := by simp [hb]
    simpa [hb'] using h b

lemma enum_nodup (α : Type) [Fintype α] : (enum α).Nodup := by
  simpa [enum] using (List.nodup_finRange _).map (Equiv.injective (Fintype.equivFin α).symm)

/-- OR of the one-hot wires whose static bit is true. -/
def lookupOne {α : Type} [Fintype α] [DecidableEq α] (gs : List Gate) (wire : α → ℕ)
    (p : α → Bool) : List Gate × ℕ :=
  let ws := selectWires (pairList wire p)
  (buildOrList gs ws, orWire gs ws)

lemma lookupOne_eval {m : ℕ} {α : Type} [Fintype α] [DecidableEq α] (inp : Fin m → Bool)
    (gs : List Gate) (wire : α → ℕ) (p : α → Bool) (a : α)
    (h : OneHotAt inp gs wire a) (hw : ∀ x, wire x < gs.length) :
    evalAt inp (lookupOne gs wire p).1 (lookupOne gs wire p).2 = p a := by
  have hp : ∀ q ∈ pairList wire p, q.1 < gs.length := by
    intro q hq
    rcases List.mem_map.1 hq with ⟨x, -, rfl⟩
    exact hw x
  have hlt := selectWires_lt (pairList wire p) hp
  simp only [lookupOne]
  rw [eval_selectWires inp gs (pairList wire p) hp]
  exact table_value inp gs wire p a h.toOneHot

lemma lookupOne_append {α : Type} [Fintype α] [DecidableEq α] (gs : List Gate) (wire : α → ℕ)
    (p : α → Bool) : ∃ extra, (lookupOne gs wire p).1 = gs ++ extra := by
  simpa [lookupOne] using buildOrList_eq_append gs (selectWires (pairList wire p))

lemma lookupOne_wire_lt {α : Type} [Fintype α] [DecidableEq α] (gs : List Gate) (wire : α → ℕ)
    (p : α → Bool) : (lookupOne gs wire p).2 < (lookupOne gs wire p).1.length := by
  simp only [lookupOne, orWire_eq, buildOrList_length]
  omega

/-- Pointwise conditional. The list is the support of the index type. -/
def muxPointwise {ι : Type} [DecidableEq ι] (gs : List Gate) (c : ℕ) (A B : ι → ℕ) :
    List ι → List Gate × (ι → ℕ)
  | [] => (gs, fun _ => falseW)
  | x :: xs =>
      let gs1 := buildIte gs c (A x) (B x)
      let w := iteWire gs
      let rest := muxPointwise gs1 c A B xs
      (rest.1, fun y => if y = x then w else rest.2 y)

lemma muxPointwise_append {ι : Type} [DecidableEq ι] (gs : List Gate) (c : ℕ) (A B : ι → ℕ)
    (xs : List ι) : ∃ extra, (muxPointwise gs c A B xs).1 = gs ++ extra := by
  induction xs generalizing gs with
  | nil => exact ⟨[], by simp [muxPointwise]⟩
  | cons x xs ih =>
      obtain ⟨extra, h⟩ := ih (buildIte gs c (A x) (B x))
      have hb : buildIte gs c (A x) (B x) =
          gs ++ [.not c, .and c (A x), .and gs.length (B x),
            .or (gs.length + 1) (gs.length + 2)] := rfl
      rw [hb] at h
      refine ⟨[.not c, .and c (A x), .and gs.length (B x), .or (gs.length + 1) (gs.length + 2)] ++
        extra, ?_⟩
      simp only [muxPointwise]
      rw [List.append_assoc] at h
      exact h

lemma muxPointwise_eval {m : ℕ} {ι : Type} [DecidableEq ι] (inp : Fin m → Bool)
    (gs : List Gate) (c : ℕ) (A B : ι → ℕ) (xs : List ι) (y : ι)
    (hy : y ∈ xs) (hnd : xs.Nodup) (hc : c < gs.length)
    (hA : ∀ i ∈ xs, A i < gs.length) (hB : ∀ i ∈ xs, B i < gs.length) :
    evalAt inp (muxPointwise gs c A B xs).1 ((muxPointwise gs c A B xs).2 y) =
      bif evalAt inp gs c then evalAt inp gs (A y) else evalAt inp gs (B y) := by
  induction xs generalizing gs with
  | nil => cases hy
  | cons x xs ih =>
      simp only [muxPointwise]
      have hx : x ∈ x :: xs := List.mem_cons.2 (Or.inl rfl)
      have hA0 : A x < gs.length := hA x hx
      have hB0 : B x < gs.length := hB x hx
      have hite := evalAt_ite inp gs c (A x) (B x) hc hA0 hB0
      obtain ⟨extra, happ⟩ := muxPointwise_append (buildIte gs c (A x) (B x)) c A B xs
      by_cases hyx : y = x
      · have hw : iteWire gs < (buildIte gs c (A x) (B x)).length := by
          simp [iteWire, buildIte_length]
        rw [if_pos hyx, happ]
        rw [evalAt_append inp (buildIte gs c (A x) (B x)) extra _ hw, hite, hyx]
      · have hy' : y ∈ xs := by
          simpa [hyx] using List.mem_cons.1 hy
        have hnd' : xs.Nodup := (List.nodup_cons.1 hnd).2
        have hne : y ≠ x := hyx
        have hlt : ∀ i ∈ xs, A i < (buildIte gs c (A x) (B x)).length := by
          intro i hi
          exact Nat.lt_of_lt_of_le (hA i (List.mem_cons_of_mem _ hi)) (by simp [buildIte_length])
        have hltB : ∀ i ∈ xs, B i < (buildIte gs c (A x) (B x)).length := by
          intro i hi
          exact Nat.lt_of_lt_of_le (hB i (List.mem_cons_of_mem _ hi)) (by simp [buildIte_length])
        have hc' : c < (buildIte gs c (A x) (B x)).length := by
          simp [buildIte_length]; omega
        have ih' := ih (buildIte gs c (A x) (B x)) hy' hnd' hc' hlt hltB
        have hc0 : evalAt inp (buildIte gs c (A x) (B x)) c = evalAt inp gs c :=
          evalAt_append inp gs _ c hc
        have hAy : evalAt inp (buildIte gs c (A x) (B x)) (A y) = evalAt inp gs (A y) :=
          evalAt_append inp gs _ (A y) (hA y hy)
        have hBy : evalAt inp (buildIte gs c (A x) (B x)) (B y) = evalAt inp gs (B y) :=
          evalAt_append inp gs _ (B y) (hB y hy)
        simpa [hne, hc0, hAy, hBy] using ih'

/-- Reindex a one-hot wire by a static function, one OR-list per target. -/
def assignAll {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (wire : α → ℕ) (f : α → β) : List β → List Gate × (β → ℕ)
  | [] => (gs, fun _ => falseW)
  | b :: bs =>
      let head := lookupOne gs wire (fun a => decide (f a = b))
      let rest := assignAll head.1 wire f bs
      (rest.1, fun y => if y = b then head.2 else rest.2 y)

lemma assignAll_append {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (wire : α → ℕ) (f : α → β) (bs : List β) :
    ∃ extra, (assignAll gs wire f bs).1 = gs ++ extra := by
  induction bs generalizing gs with
  | nil => exact ⟨[], by simp [assignAll]⟩
  | cons b bs ih =>
      simp only [assignAll]
      obtain ⟨e1, h1⟩ := lookupOne_append gs wire (fun a => decide (f a = b))
      obtain ⟨e2, h2⟩ := ih (lookupOne gs wire (fun a => decide (f a = b))).1
      rw [h1] at h2
      rw [List.append_assoc] at h2
      rw [← h1] at h2
      exact ⟨e1 ++ e2, h2⟩

lemma assignAll_eval {m : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (inp : Fin m → Bool) (gs : List Gate) (wire : α → ℕ) (f : α → β) (a : α)
    (bs : List β) (h : OneHotAt inp gs wire a) (hw : ∀ x, wire x < gs.length)
    (hnd : bs.Nodup) (y : β) (hy : y ∈ bs) :
    evalAt inp (assignAll gs wire f bs).1 ((assignAll gs wire f bs).2 y) =
      decide (y = f a) := by
  induction bs generalizing gs with
  | nil => cases hy
  | cons b bs ih =>
      simp only [assignAll]
      have hhead := lookupOne_eval inp gs wire (fun z => decide (f z = b)) a h hw
      obtain ⟨extra, happ⟩ := assignAll_append (lookupOne gs wire (fun z => decide (f z = b))).1
        wire f bs
      have hwire := lookupOne_wire_lt gs wire (fun z => decide (f z = b))
      by_cases hyb : y = b
      · rw [if_pos hyb, happ, evalAt_append inp _ extra _ hwire, hhead, hyb]
        simp [eq_comm]
      · have hy' : y ∈ bs := by simpa [hyb] using List.mem_cons.1 hy
        have hnd' : bs.Nodup := (List.nodup_cons.1 hnd).2
        obtain ⟨eL, hL⟩ := lookupOne_append gs wire (fun z => decide (f z = b))
        have h' : OneHotAt inp (lookupOne gs wire (fun z => decide (f z = b))).1 wire a := by
          intro z
          rw [hL, evalAt_append inp gs eL _ (hw z), h z]
        have hw' : ∀ x, wire x < (lookupOne gs wire (fun z => decide (f z = b))).1.length := by
          intro x
          rw [hL, List.length_append]
          exact Nat.lt_add_right _ (hw x)
        have ih' := ih (lookupOne gs wire (fun z => decide (f z = b))).1 h' hw' hnd' hy'
        simpa [hyb] using ih'

/-- AND of every pair of wires, in `enum` order. -/
def andEnumGo {α β : Type} (w1 : α → ℕ) (w2 : β → ℕ) : List (α × β) → List Gate → List Gate
  | [], acc => acc
  | p :: ps, acc => andEnumGo w1 w2 ps (acc ++ [Gate.and (w1 p.1) (w2 p.2)])

def posOf {α : Type} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | b :: bs => if a = b then 0 else posOf a bs + 1

lemma posOf_lt {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    posOf a l < l.length := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
      simp only [posOf, List.length_cons]
      by_cases hab : a = b
      · simp [hab]
      · have hmem : a ∈ bs := by simpa [hab] using List.mem_cons.1 h
        simp only [hab, ite_false]
        have := ih hmem
        omega

lemma posOf_get {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l[posOf a l]'(posOf_lt h) = a := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
      simp only [posOf]
      by_cases hab : a = b
      · simp [hab]
      · have hmem : a ∈ bs := by simpa [hab] using List.mem_cons.1 h
        simpa [hab, List.getElem_cons_succ] using ih hmem

def andEnum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (w1 : α → ℕ) (w2 : β → ℕ) : List Gate × ((α × β) → ℕ) :=
  let ps := enum (α × β)
  (andEnumGo w1 w2 ps gs, fun p => gs.length + posOf p ps)

lemma andEnum_length {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (w1 : α → ℕ) (w2 : β → ℕ) :
    (andEnum gs w1 w2).1.length = gs.length + Fintype.card (α × β) := by
  simp only [andEnum]
  have hgo : ∀ (ps : List (α × β)) (acc : List Gate),
      (andEnumGo w1 w2 ps acc).length = acc.length + ps.length := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons p ps ih =>
        intro acc
        simp only [andEnumGo, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  rw [hgo, enum, List.length_map, List.length_finRange]

lemma andEnum_append {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (w1 : α → ℕ) (w2 : β → ℕ) :
    ∃ extra, (andEnum gs w1 w2).1 = gs ++ extra := by
  simp only [andEnum]
  have hgo : ∀ (ps : List (α × β)) (acc : List Gate),
      ∃ extra, andEnumGo w1 w2 ps acc = acc ++ extra := by
    intro ps
    induction ps with
    | nil => intro acc; exact ⟨[], by simp [andEnumGo]⟩
    | cons p ps ih =>
        intro acc
        obtain ⟨extra, h⟩ := ih (acc ++ [Gate.and (w1 p.1) (w2 p.2)])
        exact ⟨[Gate.and (w1 p.1) (w2 p.2)] ++ extra, by simp [andEnumGo, h, List.append_assoc]⟩
  exact hgo (enum (α × β)) gs

lemma andEnum_go_append {α β : Type} (w1 : α → ℕ) (w2 : β → ℕ) :
    ∀ (ps : List (α × β)) (acc : List Gate), ∃ extra, andEnumGo w1 w2 ps acc = acc ++ extra
  | [], acc => ⟨[], by simp [andEnumGo]⟩
  | p :: ps, acc => by
      obtain ⟨extra, h⟩ := andEnum_go_append w1 w2 ps (acc ++ [Gate.and (w1 p.1) (w2 p.2)])
      exact ⟨[Gate.and (w1 p.1) (w2 p.2)] ++ extra, by simp [andEnumGo, h, List.append_assoc]⟩

lemma andEnum_go_eval {m : ℕ} {α β : Type} (inp : Fin m → Bool) (gs : List Gate)
    (w1 : α → ℕ) (w2 : β → ℕ) (hw1 : ∀ a, w1 a < gs.length) (hw2 : ∀ b, w2 b < gs.length) :
    ∀ (ps : List (α × β)) (extra : List Gate) (i : ℕ) (_ : i < ps.length),
      evalAt inp (andEnumGo w1 w2 ps (gs ++ extra)) ((gs ++ extra).length + i) =
        (evalAt inp gs (w1 (ps[i]).1) && evalAt inp gs (w2 (ps[i]).2)) := by
  intro ps
  induction ps with
  | nil =>
      intro extra i hi
      simp at hi
  | cons p ps ih =>
      intro extra i hi
      cases i with
      | zero =>
          have hpre : andEnumGo w1 w2 (p :: ps) (gs ++ extra) =
              andEnumGo w1 w2 ps ((gs ++ extra) ++ [Gate.and (w1 p.1) (w2 p.2)]) := rfl
          obtain ⟨more, hmore⟩ := andEnum_go_append w1 w2 ps
            ((gs ++ extra) ++ [Gate.and (w1 p.1) (w2 p.2)])
          have hand := evalAt_and inp (gs ++ extra) (w1 p.1) (w2 p.2)
          have hw1' : evalAt inp (gs ++ extra) (w1 p.1) = evalAt inp gs (w1 p.1) :=
            evalAt_append inp gs extra _ (hw1 p.1)
          have hw2' : evalAt inp (gs ++ extra) (w2 p.2) = evalAt inp gs (w2 p.2) :=
            evalAt_append inp gs extra _ (hw2 p.2)
          rw [hpre, hmore, Nat.add_zero]
          rw [evalAt_append inp ((gs ++ extra) ++ [Gate.and (w1 p.1) (w2 p.2)]) more
            ((gs ++ extra).length) (by
              simp only [List.length_append, List.length_singleton]
              omega)]
          rw [hand, hw1', hw2', List.getElem_cons_zero]
      | succ i =>
          have hpre : andEnumGo w1 w2 (p :: ps) (gs ++ extra) =
              andEnumGo w1 w2 ps ((gs ++ extra) ++ [Gate.and (w1 p.1) (w2 p.2)]) := rfl
          have hi' : i < ps.length := by
            simp only [List.length_cons] at hi
            omega
          have ih' := ih (extra ++ [Gate.and (w1 p.1) (w2 p.2)]) i hi'
          rw [hpre]
          have hassoc : (gs ++ extra) ++ [Gate.and (w1 p.1) (w2 p.2)] =
              gs ++ (extra ++ [Gate.and (w1 p.1) (w2 p.2)]) := by simp [List.append_assoc]
          rw [hassoc]
          have hidx : (gs ++ extra).length + (i + 1) =
              (gs ++ (extra ++ [Gate.and (w1 p.1) (w2 p.2)])).length + i := by
            simp only [List.length_append, List.length_singleton]
            omega
          rw [hidx, ih', List.getElem_cons_succ]

lemma andEnum_eval {m : ℕ} {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (inp : Fin m → Bool) (gs : List Gate) (w1 : α → ℕ) (w2 : β → ℕ)
    (hw1 : ∀ a, w1 a < gs.length) (hw2 : ∀ b, w2 b < gs.length) (p : α × β) :
    evalAt inp (andEnum gs w1 w2).1 ((andEnum gs w1 w2).2 p) =
      (evalAt inp gs (w1 p.1) && evalAt inp gs (w2 p.2)) := by
  have hmem : p ∈ enum (α × β) := mem_enum p
  have hidx : posOf p (enum (α × β)) < (enum (α × β)).length := posOf_lt hmem
  have hget : (enum (α × β))[posOf p (enum (α × β))] = p := posOf_get hmem
  have hpos := andEnum_go_eval inp gs w1 w2 hw1 hw2 (enum (α × β)) [] (posOf p (enum (α × β))) hidx
  simp only [andEnum, List.append_nil] at hpos ⊢
  simpa [hget] using hpos

lemma muxPointwise_wire_lt {ι : Type} [DecidableEq ι] (gs : List Gate) (c : ℕ) (A B : ι → ℕ)
    (xs : List ι) (y : ι) (hy : y ∈ xs) :
    (muxPointwise gs c A B xs).2 y < (muxPointwise gs c A B xs).1.length := by
  induction xs generalizing gs with
  | nil => cases hy
  | cons x xs ih =>
      simp only [muxPointwise]
      by_cases hyx : y = x
      · rw [if_pos hyx]
        obtain ⟨extra, happ⟩ := muxPointwise_append (buildIte gs c (A x) (B x)) c A B xs
        rw [happ, List.length_append]
        simp [iteWire, buildIte_length]
        omega
      · have hy' : y ∈ xs := by simpa [hyx] using List.mem_cons.1 hy
        rw [if_neg hyx]
        exact ih (buildIte gs c (A x) (B x)) hy'

lemma assignAll_wire_lt {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (wire : α → ℕ) (f : α → β) (bs : List β) (y : β) (hy : y ∈ bs) :
    (assignAll gs wire f bs).2 y < (assignAll gs wire f bs).1.length := by
  induction bs generalizing gs with
  | nil => cases hy
  | cons b bs ih =>
      simp only [assignAll]
      by_cases hyb : y = b
      · rw [if_pos hyb]
        obtain ⟨extra, happ⟩ := assignAll_append (lookupOne gs wire (fun a => decide (f a = b))).1
          wire f bs
        have hlt := lookupOne_wire_lt gs wire (fun a => decide (f a = b))
        rw [happ, List.length_append]
        omega
      · rw [if_neg hyb]
        exact ih (lookupOne gs wire (fun a => decide (f a = b))).1
          (by simpa [hyb] using List.mem_cons.1 hy)

lemma OneHotAt.append {m : ℕ} {α : Type} [DecidableEq α] {inp : Fin m → Bool}
    {gs extra : List Gate} {wire : α → ℕ} {a : α}
    (h : OneHotAt inp gs wire a) (hw : ∀ x, wire x < gs.length) :
    OneHotAt inp (gs ++ extra) wire a := by
  intro x
  rw [evalAt_append inp gs extra (wire x) (hw x), h x]

/-- Local state and pinned cells, without a label. -/
structure LocWires (M : FinTM2) (cap : ℕ) where
  state : M.σ → ℕ
  cell : M.K → Fin cap → Option (Tok M) → ℕ

structure LocWires.Represents {M : FinTM2} {m cap : ℕ}
    [DecidableEq M.σ] [DecidableEq (Tok M)]
    (inp : Fin m → Bool) (gs : List Gate) (lw : LocWires M cap)
    (st : M.σ) (stk : M.K → List (Tok M)) : Prop where
  valid_state : ∀ s, lw.state s < gs.length
  valid_cell : ∀ k i t, lw.cell k i t < gs.length
  state_oh : OneHotAt inp gs lw.state st
  cell_oh : ∀ k (i : Fin cap), OneHotAt inp gs (lw.cell k i) ((stk k)[i.val]?)

lemma LocWires.Represents.mono {M : FinTM2} {m cap : ℕ}
    [DecidableEq M.σ] [DecidableEq (Tok M)]
    {inp : Fin m → Bool} {gs extra : List Gate} {lw : LocWires M cap}
    {st : M.σ} {stk : M.K → List (Tok M)}
    (h : LocWires.Represents inp gs lw st stk) :
    LocWires.Represents inp (gs ++ extra) lw st stk where
  valid_state s := Nat.lt_of_lt_of_le (h.valid_state s) (by simp [List.length_append])
  valid_cell k i t := Nat.lt_of_lt_of_le (h.valid_cell k i t) (by simp [List.length_append])
  state_oh := h.state_oh.append h.valid_state
  cell_oh k i := (h.cell_oh k i).append (h.valid_cell k i)

lemma rails_flag {m : ℕ} {α : Type} [DecidableEq α] {inp : Fin m → Bool} {gs : List Gate}
    (h : BoolRails inp gs) (a x : α) :
    evalAt inp gs (if x = a then trueW else falseW) = decide (x = a) := by
  by_cases hx : x = a
  · simp [hx, h.true_eval]
  · simp [hx, h.false_eval]

lemma getElem?_zero_head {α : Type} (l : List α) : l[0]? = l.head? := by
  cases l <;> simp

lemma getElem?_cons_pos {α : Type} (a : α) (l : List α) {i : ℕ} (hi : i ≠ 0) :
    (a :: l)[i]? = l[i - 1]? := by
  cases i with
  | zero => exact (hi rfl).elim
  | succ i => simp [List.getElem?_cons_succ]

lemma getElem?_of_tail {α : Type} (l : List α) (i : ℕ) : l.tail[i]? = l[i + 1]? := by
  cases l <;> simp

/-- The token pushed at a static site is one-hot in the current state. -/
def pushTopWire {M : FinTM2} (lab : M.Λ) (idx : Fin (pushBound M)) (k : M.K)
    (state : M.σ → ℕ) : Option (Tok M) → ℕ
  | some (.push lab' idx' s k') =>
      if lab' = lab ∧ idx' = idx ∧ k' = k then state s else falseW
  | _ => falseW

lemma pushTopWire_oh {M : FinTM2} {m : ℕ} {inp : Fin m → Bool} {gs : List Gate}
    {state : M.σ → ℕ} {st : M.σ} (lab : M.Λ) (idx : Fin (pushBound M)) (k : M.K)
    (hrails : BoolRails inp gs) (hs : OneHotAt inp gs state st) :
    OneHotAt inp gs (pushTopWire lab idx k state) (some (Tok.push lab idx st k)) := by
  intro t
  cases t with
  | none =>
      simp [pushTopWire, hrails.false_eval]
  | some tok =>
      cases tok with
      | input b =>
          simp [pushTopWire, hrails.false_eval]
      | push lab' idx' s k' =>
          by_cases hmatch : lab' = lab ∧ idx' = idx ∧ k' = k
          · simp only [pushTopWire, hmatch]
            by_cases hsEq : s = st
            · simp [hsEq, hs st]
            · simp [hsEq, hs s]
          · simp only [pushTopWire, hmatch, ite_false, hrails.false_eval]
            have hne : some (Tok.push lab' idx' s k') ≠ some (Tok.push lab idx st k) := by
              intro h
              cases h
              exact hmatch ⟨rfl, rfl, rfl⟩
            simp [hne]

def shiftPush {M : FinTM2} {cap : ℕ} (cell : Fin cap → Option (Tok M) → ℕ)
    (top : Option (Tok M) → ℕ) : Fin cap → Option (Tok M) → ℕ :=
  fun i t => if h : i.val = 0 then top t else cell ⟨i.val - 1, by have := i.isLt; omega⟩ t

lemma shiftPush_oh {M : FinTM2} {m cap : ℕ} {inp : Fin m → Bool}
    {gs : List Gate} {cell : Fin cap → Option (Tok M) → ℕ} {top : Option (Tok M) → ℕ}
    {tok : Tok M} {stk : List (Tok M)}
    (htop : OneHotAt inp gs top (some tok))
    (hcell : ∀ i : Fin cap, OneHotAt inp gs (cell i) (stk[i.val]?)) (i : Fin cap) :
    OneHotAt inp gs (shiftPush cell top i) ((tok :: stk)[i.val]?) := by
  by_cases h0 : i.val = 0
  · rw [h0, getElem?_zero_head]
    intro x
    have hhead : (tok :: stk).head? = some tok := by simp
    rw [hhead]
    simpa [shiftPush, h0] using htop x
  · have hpos := getElem?_cons_pos tok stk h0
    intro x
    simpa [shiftPush, h0, hpos] using
      hcell ⟨i.val - 1, by have := i.isLt; omega⟩ x

/-- Drop the head. The last pinned cell becomes the constant `none` pattern. -/
def shiftPop {M : FinTM2} {cap : ℕ} (cell : Fin cap → Option (Tok M) → ℕ) :
    Fin cap → Option (Tok M) → ℕ :=
  fun i t =>
    if h : i.val + 1 < cap then cell ⟨i.val + 1, h⟩ t
    else if t = none then trueW else falseW

lemma shiftPop_oh {M : FinTM2} {m cap : ℕ} {inp : Fin m → Bool}
    {gs : List Gate} {cell : Fin cap → Option (Tok M) → ℕ} {stk : List (Tok M)}
    (hrails : BoolRails inp gs) (hlen : stk.length ≤ cap)
    (hcell : ∀ i : Fin cap, OneHotAt inp gs (cell i) (stk[i.val]?)) (i : Fin cap) :
    OneHotAt inp gs (shiftPop cell i) (stk.tail[i.val]?) := by
  by_cases hlt : i.val + 1 < cap
  · intro t
    simpa [shiftPop, hlt, getElem?_of_tail] using hcell ⟨i.val + 1, hlt⟩ t
  · have hlast : i.val = cap - 1 := by have := i.isLt; omega
    have hempty : stk[cap]? = none := by
      rw [List.getElem?_eq_none_iff]
      omega
    have htail : stk.tail[i.val]? = none := by
      have hcap : cap - 1 + 1 = cap := by omega
      simpa [getElem?_of_tail, hlast, hcap] using hempty
    intro t
    simpa [shiftPop, hlt, htail] using rails_flag hrails none t

def setStack {M : FinTM2} {cap : ℕ} (k0 : M.K)
    (cell : M.K → Fin cap → Option (Tok M) → ℕ)
    (fresh : Fin cap → Option (Tok M) → ℕ) : M.K → Fin cap → Option (Tok M) → ℕ :=
  fun k i t => if k = k0 then fresh i t else cell k i t

def headWire {M : FinTM2} {cap : ℕ} (cell : M.K → Fin cap → Option (Tok M) → ℕ) (k : M.K) :
    Option (Tok M) → ℕ :=
  if h : 0 < cap then cell k ⟨0, h⟩ else fun t => if t = none then trueW else falseW

lemma headWire_oh {M : FinTM2} {m cap : ℕ}
    {inp : Fin m → Bool} {gs : List Gate} {cell : M.K → Fin cap → Option (Tok M) → ℕ}
    {stk : M.K → List (Tok M)} (k : M.K)
    (hrails : BoolRails inp gs) (hlen : (stk k).length ≤ cap)
    (hcell : ∀ i : Fin cap, OneHotAt inp gs (cell k i) ((stk k)[i.val]?)) :
    OneHotAt inp gs (headWire cell k) (stk k).head? := by
  by_cases hcap : 0 < cap
  · have h0 := hcell ⟨0, hcap⟩
    intro t
    simpa [headWire, hcap, getElem?_zero_head] using h0 t
  · have hlen0 : (stk k).length = 0 := by omega
    have hempty : stk k = [] := List.length_eq_zero_iff.mp hlen0
    intro t
    simpa [headWire, hcap, hempty] using rails_flag hrails none t

/-- Symbol read off a head token. `none` is the empty stack. -/
def headSym {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) :
    Option (Tok M) → Option (M.Γ k)
  | none => none
  | some c => decode inpA k c

def topFun {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K)
    (g : M.σ → Option (M.Γ k) → M.σ) : M.σ × Option (Tok M) → M.σ :=
  fun p => g p.1 (headSym inpA k p.2)

/-- Replace the state by `g` of the state and the decoded head token. -/
def mapTop {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) (gs : List Gate)
    (state : M.σ → ℕ) (top : Option (Tok M) → ℕ)
    (g : M.σ → Option (M.Γ k) → M.σ) : List Gate × (M.σ → ℕ) :=
  let prod := andEnum gs state top
  assignAll prod.1 prod.2 (topFun inpA k g) (enum M.σ)

lemma mapTop_spec {M : FinTM2} {m : ℕ} {inp : Fin m → Bool}
    {gs : List Gate} {state : M.σ → ℕ} {top : Option (Tok M) → ℕ}
    {st : M.σ} {hd : Option (Tok M)} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K)
    (g : M.σ → Option (M.Γ k) → M.σ)
    (hs : OneHotAt inp gs state st) (hTop : OneHotAt inp gs top hd)
    (hws : ∀ s, state s < gs.length) (hwt : ∀ t, top t < gs.length) :
    let r := mapTop inpA k gs state top g
    (∀ s, r.2 s < r.1.length) ∧
      OneHotAt inp r.1 r.2 (g st (headSym inpA k hd)) ∧
      ∃ extra, r.1 = gs ++ extra := by
  have hprod : OneHotAt inp (andEnum gs state top).1 (andEnum gs state top).2 (st, hd) := by
    intro p
    rw [andEnum_eval inp gs state top hws hwt p]
    by_cases hp : p = (st, hd)
    · simp [hp, hs st, hTop hd]
    · by_cases h1 : p.1 = st
      · have h2 : p.2 ≠ hd := by
          intro h2
          exact hp (Prod.ext h1 h2)
        have hfalse : evalAt inp gs (top p.2) = false := by simpa [h2] using hTop p.2
        simp [hfalse, hp]
      · have hfalse : evalAt inp gs (state p.1) = false := by simpa [h1] using hs p.1
        simp [hfalse, hp]
  have hws' : ∀ p, (andEnum gs state top).2 p < (andEnum gs state top).1.length := by
    intro p
    have hlen := andEnum_length gs state top
    have hi := posOf_lt (mem_enum (α := M.σ × Option (Tok M)) p)
    have hcard : (enum (M.σ × Option (Tok M))).length =
        Fintype.card (M.σ × Option (Tok M)) := by
      simp [enum, List.length_map, List.length_finRange]
    have hlt : gs.length + posOf p (enum (M.σ × Option (Tok M))) <
        gs.length + Fintype.card (M.σ × Option (Tok M)) :=
      Nat.add_lt_add_left (by simpa [hcard] using hi) _
    simp only [andEnum] at hlen ⊢
    rw [hlen]
    exact hlt
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simpa only [mapTop] using
      assignAll_wire_lt (andEnum gs state top).1 (andEnum gs state top).2 (topFun inpA k g)
        (enum M.σ) s (mem_enum s)
  · intro s
    show evalAt inp (assignAll (andEnum gs state top).1 (andEnum gs state top).2
        (topFun inpA k g) (enum M.σ)).1
        ((assignAll (andEnum gs state top).1 (andEnum gs state top).2
          (topFun inpA k g) (enum M.σ)).2 s) =
      decide (s = g st (headSym inpA k hd))
    exact assignAll_eval inp (andEnum gs state top).1 (andEnum gs state top).2
      (topFun inpA k g) (st, hd) (enum M.σ) hprod hws' (enum_nodup _) s (mem_enum s)
  · obtain ⟨e1, h1⟩ := andEnum_append gs state top
    obtain ⟨e2, h2⟩ := assignAll_append (andEnum gs state top).1 (andEnum gs state top).2
      (topFun inpA k g) (enum M.σ)
    rw [h1, List.append_assoc] at h2
    refine ⟨e1 ++ e2, ?_⟩
    simp only [mapTop, h1]
    exact h2

def cellPack {M : FinTM2} {cap : ℕ} (cell : M.K → Fin cap → Option (Tok M) → ℕ) :
    M.K × Fin cap × Option (Tok M) → ℕ :=
  fun p => cell p.1 p.2.1 p.2.2

/-- Select one configuration when `c` is true and the other when it is false. -/
def muxCfg {M : FinTM2} (cap : ℕ) (gs : List Gate) (c : ℕ) (cw1 cw2 : ConfigWires M cap) :
    List Gate × ConfigWires M cap :=
  let lab := muxPointwise gs c cw1.label cw2.label (enum (Option M.Λ))
  let st := muxPointwise lab.1 c cw1.state cw2.state (enum M.σ)
  let cells := muxPointwise st.1 c (cellPack cw1.cell) (cellPack cw2.cell)
    (enum (M.K × Fin cap × Option (Tok M)))
  (cells.1, { label := lab.2, state := st.2, cell := fun k i t => cells.2 (k, i, t) })

/-- One statement, appending gates only for lookups and branch muxes. Shifts reuse wires. -/
def runStmt {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) (base : ℕ)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (cap : ℕ) (gs : List Gate) (lw : LocWires M cap) :
    List Gate × ConfigWires M cap :=
  match q with
  | .halt =>
      (gs, { label := fun x => if x = none then trueW else falseW
             state := lw.state, cell := lw.cell })
  | .goto f =>
      let asg := assignAll gs lw.state (fun s => some (f s)) (enum (Option M.Λ))
      (asg.1, { label := asg.2, state := lw.state, cell := lw.cell })
  | .load a q =>
      let asg := assignAll gs lw.state a (enum M.σ)
      runStmt inpA lab base q cap asg.1 { lw with state := asg.2 }
  | .push k _ q =>
      let idx := Fin.ofNat (pushBound M) base
      let top := pushTopWire lab idx k lw.state
      let cell := setStack k lw.cell (shiftPush (lw.cell k) top)
      runStmt inpA lab (base + 1) q cap gs { lw with cell := cell }
  | .peek k g q =>
      let top := headWire lw.cell k
      let asg := mapTop inpA k gs lw.state top g
      runStmt inpA lab base q cap asg.1 { lw with state := asg.2 }
  | .pop k g q =>
      let top := headWire lw.cell k
      let asg := mapTop inpA k gs lw.state top g
      let cell := setStack k lw.cell (shiftPop (lw.cell k))
      runStmt inpA lab base q cap asg.1 { state := asg.2, cell := cell }
  | .branch c q1 q2 =>
      let cond := lookupOne gs lw.state c
      let r1 := runStmt inpA lab base q1 cap cond.1 lw
      let r2 := runStmt inpA lab (base + pushCount q1) q2 cap r1.1 lw
      muxCfg cap r2.1 cond.2 r1.2 r2.2

lemma pushTopWire_lt {M : FinTM2} {gs : List Gate} {state : M.σ → ℕ}
    (lab : M.Λ) (idx : Fin (pushBound M)) (k : M.K)
    (hs : ∀ s, state s < gs.length) (hf : falseW < gs.length) (t : Option (Tok M)) :
    pushTopWire lab idx k state t < gs.length := by
  cases t with
  | none => simp [pushTopWire, hf]
  | some tok =>
      cases tok with
      | input _ => simp [pushTopWire, hf]
      | push lab' idx' s k' =>
          by_cases h : lab' = lab ∧ idx' = idx ∧ k' = k
          · simp [pushTopWire, h, hs s]
          · simp [pushTopWire, h, hf]

lemma shiftPush_lt {M : FinTM2} {cap : ℕ} {gsLen : ℕ}
    {cell : Fin cap → Option (Tok M) → ℕ} {top : Option (Tok M) → ℕ}
    (hcell : ∀ i t, cell i t < gsLen) (htop : ∀ t, top t < gsLen) (i : Fin cap)
    (t : Option (Tok M)) : shiftPush cell top i t < gsLen := by
  by_cases h : i.val = 0
  · simp [shiftPush, h, htop t]
  · simp [shiftPush, h, hcell]

lemma shiftPop_lt {M : FinTM2} {cap : ℕ} {gsLen : ℕ}
    {cell : Fin cap → Option (Tok M) → ℕ}
    (hcell : ∀ i t, cell i t < gsLen) (hf : falseW < gsLen) (ht : trueW < gsLen)
    (i : Fin cap) (t : Option (Tok M)) : shiftPop cell i t < gsLen := by
  by_cases h : i.val + 1 < cap
  · simp [shiftPop, h, hcell]
  · by_cases hn : t = none
    · simp [shiftPop, h, hn, ht]
    · simp [shiftPop, h, hn, hf]

lemma headWire_lt {M : FinTM2} {cap : ℕ} {gsLen : ℕ}
    {cell : M.K → Fin cap → Option (Tok M) → ℕ}
    (hcell : ∀ k i t, cell k i t < gsLen) (hf : falseW < gsLen) (ht : trueW < gsLen)
    (k : M.K) (t : Option (Tok M)) : headWire cell k t < gsLen := by
  by_cases hcap : 0 < cap
  · simp [headWire, hcap, hcell]
  · by_cases hn : t = none
    · simp [headWire, hcap, hn, ht]
    · simp [headWire, hcap, hn, hf]

lemma setStack_lt {M : FinTM2} {cap : ℕ} {gsLen : ℕ}
    {cell : M.K → Fin cap → Option (Tok M) → ℕ}
    {fresh : Fin cap → Option (Tok M) → ℕ} (k0 : M.K)
    (hcell : ∀ k i t, cell k i t < gsLen) (hfresh : ∀ i t, fresh i t < gsLen)
    (k : M.K) (i : Fin cap) (t : Option (Tok M)) :
    setStack k0 cell fresh k i t < gsLen := by
  by_cases hk : k = k0
  · simp [setStack, hk, hfresh]
  · simp [setStack, hk, hcell]

lemma muxPointwise_select {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {inp : Fin m → Bool} {gs : List Gate} {c : ℕ} {A B : ι → ℕ} {va vb : ι} {b : Bool}
    (hc : evalAt inp gs c = b) (hA : OneHotAt inp gs A va) (hB : OneHotAt inp gs B vb)
    (hAb : ∀ i, A i < gs.length) (hBb : ∀ i, B i < gs.length) (hc0 : c < gs.length) :
    OneHotAt inp (muxPointwise gs c A B (enum ι)).1 (muxPointwise gs c A B (enum ι)).2
      (bif b then va else vb) := by
  intro y
  have he := muxPointwise_eval inp gs c A B (enum ι) y (mem_enum y) (enum_nodup _) hc0
    (fun i _ => hAb i) (fun i _ => hBb i)
  rw [he, hc]
  cases b with
  | false => exact hB y
  | true => exact hA y

lemma decide_bif {α : Type} [DecidableEq α] (b : Bool) (t a d : α) :
    (bif b then decide (t = a) else decide (t = d)) = decide (t = bif b then a else d) := by
  cases b <;> simp

lemma getElem?_bif {α : Type} (b : Bool) (l₁ l₂ : List α) (i : ℕ) :
    (bif b then l₁ else l₂)[i]? = bif b then l₁[i]? else l₂[i]? := by
  cases b <;> rfl

lemma cellPack_apply {M : FinTM2} {cap : ℕ}
    (cell : M.K → Fin cap → Option (Tok M) → ℕ) (k : M.K) (i : Fin cap)
    (t : Option (Tok M)) : cellPack cell (k, i, t) = cell k i t := rfl

lemma mapTop_append {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) (gs : List Gate)
    (state : M.σ → ℕ) (top : Option (Tok M) → ℕ) (g : M.σ → Option (M.Γ k) → M.σ) :
    ∃ extra, (mapTop inpA k gs state top g).1 = gs ++ extra := by
  obtain ⟨e1, h1⟩ := andEnum_append gs state top
  obtain ⟨e2, h2⟩ := assignAll_append (andEnum gs state top).1 (andEnum gs state top).2
    (topFun inpA k g) (enum M.σ)
  rw [h1, List.append_assoc] at h2
  refine ⟨e1 ++ e2, ?_⟩
  simp only [mapTop, h1]
  exact h2

lemma muxCfg_append {M : FinTM2} (cap : ℕ) (gs : List Gate) (c : ℕ)
    (cw1 cw2 : ConfigWires M cap) : ∃ extra, (muxCfg cap gs c cw1 cw2).1 = gs ++ extra := by
  obtain ⟨e1, h1⟩ := muxPointwise_append gs c cw1.label cw2.label (enum (Option M.Λ))
  obtain ⟨e2, h2⟩ :=
    muxPointwise_append (muxPointwise gs c cw1.label cw2.label (enum (Option M.Λ))).1
    c cw1.state cw2.state (enum M.σ)
  obtain ⟨e3, h3⟩ := muxPointwise_append
    (muxPointwise (muxPointwise gs c cw1.label cw2.label (enum (Option M.Λ))).1
      c cw1.state cw2.state (enum M.σ)).1
    c (cellPack cw1.cell) (cellPack cw2.cell) (enum (M.K × Fin cap × Option (Tok M)))
  refine ⟨e1 ++ e2 ++ e3, ?_⟩
  simp only [muxCfg]
  rw [h3, h2, h1]
  simp [List.append_assoc]

lemma muxCfg_represents {M : FinTM2} {m cap : ℕ} {inp : Fin m → Bool} {gs : List Gate}
    {c : ℕ} {cw1 cw2 : ConfigWires M cap} {l1 l2 : Option M.Λ} {s1 s2 : M.σ}
    {stk1 stk2 : M.K → List (Tok M)} {b : Bool}
    (hc : evalAt inp gs c = b) (hc0 : c < gs.length)
    (h1 : ConfigWires.Represents inp gs cw1 l1 s1 stk1)
    (h2 : ConfigWires.Represents inp gs cw2 l2 s2 stk2) :
    ConfigWires.Represents inp (muxCfg cap gs c cw1 cw2).1 (muxCfg cap gs c cw1 cw2).2
      (bif b then l1 else l2) (bif b then s1 else s2)
      (fun k => bif b then stk1 k else stk2 k) := by
  let labM := muxPointwise gs c cw1.label cw2.label (enum (Option M.Λ))
  let stM := muxPointwise labM.1 c cw1.state cw2.state (enum M.σ)
  let cellM := muxPointwise stM.1 c (cellPack cw1.cell) (cellPack cw2.cell)
    (enum (M.K × Fin cap × Option (Tok M)))
  obtain ⟨eLab, hLab⟩ := muxPointwise_append gs c cw1.label cw2.label (enum (Option M.Λ))
  obtain ⟨eSt, hSt⟩ := muxPointwise_append labM.1 c cw1.state cw2.state (enum M.σ)
  obtain ⟨eCell, hCell⟩ := muxPointwise_append stM.1 c (cellPack cw1.cell) (cellPack cw2.cell)
    (enum (M.K × Fin cap × Option (Tok M)))
  have hcfg : muxCfg cap gs c cw1 cw2 =
      (cellM.1, { label := labM.2, state := stM.2, cell := fun k i t => cellM.2 (k, i, t) }) := rfl
  have hcLab : c < labM.1.length := by rw [hLab, List.length_append]; exact Nat.lt_add_right _ hc0
  have hcLabv : evalAt inp labM.1 c = b := by
    rw [hLab, evalAt_append inp gs eLab c hc0, hc]
  have hcSt : c < stM.1.length := by rw [hSt, List.length_append]; exact Nat.lt_add_right _ hcLab
  have hcStv : evalAt inp stM.1 c = b := by
    rw [hSt, evalAt_append inp labM.1 eSt c hcLab, hcLabv]
  have h1s : OneHotAt inp labM.1 cw1.state s1 := by
    rw [hLab]; exact h1.state_oh.append h1.valid_state
  have h2s : OneHotAt inp labM.1 cw2.state s2 := by
    rw [hLab]; exact h2.state_oh.append h2.valid_state
  have hstateBound1 : ∀ s, cw1.state s < labM.1.length := by
    intro s; rw [hLab, List.length_append]; exact Nat.lt_add_right _ (h1.valid_state s)
  have hstateBound2 : ∀ s, cw2.state s < labM.1.length := by
    intro s; rw [hLab, List.length_append]; exact Nat.lt_add_right _ (h2.valid_state s)
  have hlabHot := muxPointwise_select hc h1.label_oh h2.label_oh h1.valid_label h2.valid_label hc0
  have hstHot := muxPointwise_select hcLabv h1s h2s hstateBound1 hstateBound2 hcLab
  have hlabWire : ∀ x, labM.2 x < labM.1.length := fun x =>
    muxPointwise_wire_lt gs c cw1.label cw2.label (enum (Option M.Λ)) x (mem_enum x)
  have hstWire : ∀ s, stM.2 s < stM.1.length := fun s =>
    muxPointwise_wire_lt labM.1 c cw1.state cw2.state (enum M.σ) s (mem_enum s)
  have hcellWire : ∀ p, cellM.2 p < cellM.1.length := fun p =>
    muxPointwise_wire_lt stM.1 c (cellPack cw1.cell) (cellPack cw2.cell)
      (enum (M.K × Fin cap × Option (Tok M))) p (mem_enum p)
  have hlabFin : OneHotAt inp cellM.1 labM.2 (bif b then l1 else l2) := by
    have happ : cellM.1 = labM.1 ++ (eSt ++ eCell) := by rw [hCell, hSt, List.append_assoc]
    rw [happ]
    exact hlabHot.append hlabWire
  have hstFin : OneHotAt inp cellM.1 stM.2 (bif b then s1 else s2) := by
    rw [hCell]; exact hstHot.append hstWire
  refine {
    valid_label := ?_
    valid_state := ?_
    valid_cell := ?_
    label_oh := ?_
    state_oh := ?_
    cell_oh := ?_
  }
  · intro x
    rw [hcfg]
    exact Nat.lt_of_lt_of_le (hlabWire x)
      (by rw [hCell, hSt, List.length_append, List.length_append]; omega)
  · intro s
    rw [hcfg]
    exact Nat.lt_of_lt_of_le (hstWire s) (by rw [hCell, List.length_append]; omega)
  · intro k i t
    rw [hcfg]
    exact hcellWire (k, i, t)
  · intro x
    rw [hcfg]
    exact hlabFin x
  · intro s
    rw [hcfg]
    exact hstFin s
  · intro k i t
    rw [hcfg]
    have hy : (k, i, t) ∈ enum (M.K × Fin cap × Option (Tok M)) := mem_enum _
    have hAb : ∀ p ∈ enum (M.K × Fin cap × Option (Tok M)),
        cellPack cw1.cell p < stM.1.length := by
      intro p _
      rw [hSt, hLab, List.length_append, List.length_append]
      exact Nat.lt_add_right _ (Nat.lt_add_right _ (h1.valid_cell p.1 p.2.1 p.2.2))
    have hBb : ∀ p ∈ enum (M.K × Fin cap × Option (Tok M)),
        cellPack cw2.cell p < stM.1.length := by
      intro p _
      rw [hSt, hLab, List.length_append, List.length_append]
      exact Nat.lt_add_right _ (Nat.lt_add_right _ (h2.valid_cell p.1 p.2.1 p.2.2))
    have he := muxPointwise_eval inp stM.1 c (cellPack cw1.cell) (cellPack cw2.cell)
      (enum (M.K × Fin cap × Option (Tok M))) (k, i, t) hy (enum_nodup _) hcSt hAb hBb
    have h1e : evalAt inp stM.1 (cw1.cell k i t) = decide (t = (stk1 k)[i.val]?) := by
      rw [hSt, hLab, evalAt_append inp (gs ++ eLab) eSt _ (by
        rw [List.length_append]; exact Nat.lt_add_right _ (h1.valid_cell k i t))]
      rw [evalAt_append inp gs eLab _ (h1.valid_cell k i t), h1.cell_oh k i t]
    have h2e : evalAt inp stM.1 (cw2.cell k i t) = decide (t = (stk2 k)[i.val]?) := by
      rw [hSt, hLab, evalAt_append inp (gs ++ eLab) eSt _ (by
        rw [List.length_append]; exact Nat.lt_add_right _ (h2.valid_cell k i t))]
      rw [evalAt_append inp gs eLab _ (h2.valid_cell k i t), h2.cell_oh k i t]
    rw [he, hcStv, cellPack_apply, cellPack_apply, h1e, h2e, decide_bif, getElem?_bif]

lemma runStmt_append {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) (base : ℕ)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (cap : ℕ) (gs : List Gate) (lw : LocWires M cap) :
    ∃ extra, (runStmt inpA lab base q cap gs lw).1 = gs ++ extra := by
  induction q generalizing base gs lw with
  | halt => exact ⟨[], by simp [runStmt]⟩
  | goto f =>
      simpa [runStmt] using
        assignAll_append gs lw.state (fun s => some (f s)) (enum (Option M.Λ))
  | load a q ih =>
      obtain ⟨e1, h1⟩ := assignAll_append gs lw.state a (enum M.σ)
      obtain ⟨e2, h2⟩ := ih base (assignAll gs lw.state a (enum M.σ)).1
        { lw with state := (assignAll gs lw.state a (enum M.σ)).2 }
      simp only [runStmt]
      exact ⟨e1 ++ e2, by rw [h2, h1]; simp [List.append_assoc]⟩
  | push k _ q ih =>
      simpa [runStmt] using ih (base + 1) gs
        { lw with cell := setStack k lw.cell (shiftPush (lw.cell k)
            (pushTopWire lab (Fin.ofNat (pushBound M) base) k lw.state)) }
  | peek k g q ih =>
      obtain ⟨e1, h1⟩ := mapTop_append inpA k gs lw.state (headWire lw.cell k) g
      obtain ⟨e2, h2⟩ := ih base (mapTop inpA k gs lw.state (headWire lw.cell k) g).1
        { lw with state := (mapTop inpA k gs lw.state (headWire lw.cell k) g).2 }
      simp only [runStmt]
      exact ⟨e1 ++ e2, by rw [h2, h1]; simp [List.append_assoc]⟩
  | pop k g q ih =>
      obtain ⟨e1, h1⟩ := mapTop_append inpA k gs lw.state (headWire lw.cell k) g
      obtain ⟨e2, h2⟩ := ih base (mapTop inpA k gs lw.state (headWire lw.cell k) g).1
        { state := (mapTop inpA k gs lw.state (headWire lw.cell k) g).2
          cell := setStack k lw.cell (shiftPop (lw.cell k)) }
      simp only [runStmt]
      exact ⟨e1 ++ e2, by rw [h2, h1]; simp [List.append_assoc]⟩
  | branch c q1 q2 ih1 ih2 =>
      let cond := lookupOne gs lw.state c
      obtain ⟨e0, h0⟩ := lookupOne_append gs lw.state c
      obtain ⟨e1, h1⟩ := ih1 base cond.1 lw
      obtain ⟨e2, h2⟩ := ih2 (base + pushCount q1) (runStmt inpA lab base q1 cap cond.1 lw).1 lw
      obtain ⟨e3, h3⟩ := muxCfg_append cap (runStmt inpA lab (base + pushCount q1) q2 cap
        (runStmt inpA lab base q1 cap cond.1 lw).1 lw).1 cond.2
        (runStmt inpA lab base q1 cap cond.1 lw).2
        (runStmt inpA lab (base + pushCount q1) q2 cap
          (runStmt inpA lab base q1 cap cond.1 lw).1 lw).2
      simp only [runStmt]
      exact ⟨e0 ++ e1 ++ e2 ++ e3, by rw [h3, h2, h1, h0]; simp [List.append_assoc]⟩

theorem runStmt_represents {M : FinTM2} {m cap : ℕ} (inp : Fin m → Bool)
    (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) (base : ℕ) (q : TM2.Stmt M.Γ M.Λ M.σ)
    (gs : List Gate) (lw : LocWires M cap) (st : M.σ) (stk : M.K → List (Tok M))
    (hrails : BoolRails inp gs) (hrep : LocWires.Represents inp gs lw st stk)
    (hlen : ∀ k, (stk k).length + pushAlong q ≤ cap)
    (hbase : base + pushCount q ≤ pushBound M) :
    BoolRails inp (runStmt inpA lab base q cap gs lw).1 ∧
      ConfigWires.Represents inp (runStmt inpA lab base q cap gs lw).1
        (runStmt inpA lab base q cap gs lw).2 (exec inpA lab base q st stk).1
        (exec inpA lab base q st stk).2.1 (exec inpA lab base q st stk).2.2 := by
  induction q generalizing base gs lw st stk with
  | halt =>
      simp only [runStmt, exec]
      exact ⟨hrails, {
        valid_label := fun x => by
          by_cases hx : x = none
          · simpa [hx] using hrails.true_lt
          · simpa [hx] using hrails.false_lt
        valid_state := hrep.valid_state
        valid_cell := hrep.valid_cell
        label_oh := fun x => rails_flag hrails none x
        state_oh := hrep.state_oh
        cell_oh := hrep.cell_oh
      }⟩
  | goto f =>
      simp only [runStmt, exec]
      let asg := assignAll gs lw.state (fun s => some (f s)) (enum (Option M.Λ))
      obtain ⟨extra, happ⟩ := assignAll_append gs lw.state (fun s => some (f s)) (enum (Option M.Λ))
      have hoh : OneHotAt inp asg.1 asg.2 (some (f st)) := by
        intro y
        exact assignAll_eval inp gs lw.state (fun s => some (f s)) st (enum (Option M.Λ))
          hrep.state_oh hrep.valid_state (enum_nodup _) y (mem_enum y)
      refine ⟨by rw [happ]; exact hrails.mono, {
        valid_label := fun x => assignAll_wire_lt gs lw.state (fun s => some (f s))
          (enum (Option M.Λ)) x (mem_enum x)
        valid_state := fun s => by
          rw [happ, List.length_append]; exact Nat.lt_add_right _ (hrep.valid_state s)
        valid_cell := fun k i t => by
          rw [happ, List.length_append]; exact Nat.lt_add_right _ (hrep.valid_cell k i t)
        label_oh := hoh
        state_oh := by rw [happ]; exact hrep.state_oh.append hrep.valid_state
        cell_oh := fun k i => by rw [happ]; exact (hrep.cell_oh k i).append (hrep.valid_cell k i)
      }⟩
  | load a q ih =>
      simp only [runStmt, exec]
      let asg := assignAll gs lw.state a (enum M.σ)
      obtain ⟨extra, happ⟩ := assignAll_append gs lw.state a (enum M.σ)
      have hoh : OneHotAt inp asg.1 asg.2 (a st) := by
        intro s
        exact assignAll_eval inp gs lw.state a st (enum M.σ) hrep.state_oh hrep.valid_state
          (enum_nodup _) s (mem_enum s)
      have hrep' : LocWires.Represents inp asg.1 { lw with state := asg.2 } (a st) stk := {
        valid_state := fun s => assignAll_wire_lt gs lw.state a (enum M.σ) s (mem_enum s)
        valid_cell := fun k i t => by
          rw [happ, List.length_append]; exact Nat.lt_add_right _ (hrep.valid_cell k i t)
        state_oh := hoh
        cell_oh := fun k i => by rw [happ]; exact (hrep.cell_oh k i).append (hrep.valid_cell k i)
      }
      have hrails' : BoolRails inp asg.1 := by rw [happ]; exact hrails.mono
      have hlen' : ∀ k, (stk k).length + pushAlong q ≤ cap := by
        intro k; simpa [pushAlong] using hlen k
      have hbase' : base + pushCount q ≤ pushBound M := by simpa [pushCount] using hbase
      exact ih base asg.1 { lw with state := asg.2 } (a st) stk hrails' hrep' hlen' hbase'
  | push k _ q ih =>
      simp only [runStmt, exec]
      let idx := Fin.ofNat (pushBound M) base
      let top := pushTopWire lab idx k lw.state
      let cell' := setStack k lw.cell (shiftPush (lw.cell k) top)
      let stk' := Function.update stk k (Tok.push lab idx st k :: stk k)
      have htop := pushTopWire_oh lab idx k hrails hrep.state_oh
      have hrep' : LocWires.Represents inp gs { lw with cell := cell' } st stk' := {
        valid_state := hrep.valid_state
        valid_cell := fun k' i t => setStack_lt k (fun k' i t => hrep.valid_cell k' i t)
          (fun i t => shiftPush_lt (fun i t => hrep.valid_cell k i t)
            (fun t => pushTopWire_lt lab idx k hrep.valid_state hrails.false_lt t) i t) k' i t
        state_oh := hrep.state_oh
        cell_oh := by
          intro k' i
          dsimp
          by_cases hk : k' = k
          · rw [hk]
            have hwire : cell' k i = shiftPush (lw.cell k) top i := by
              funext t; unfold cell'; rw [setStack, if_pos rfl]
            have hstk : stk' k = Tok.push lab idx st k :: stk k := by
              unfold stk'; rw [Function.update_self]
            rw [hwire, hstk]
            exact shiftPush_oh htop (fun j => hrep.cell_oh k j) i
          · have hk' : k ≠ k' := Ne.symm hk
            have hwire : cell' k' i = lw.cell k' i := by
              funext t; unfold cell'; rw [setStack, if_neg hk]
            have hstk : stk' k' = stk k' := by
              unfold stk'; rw [Function.update_of_ne hk]
            rw [hwire, hstk]
            exact hrep.cell_oh k' i
      }
      have hlen' : ∀ k', (stk' k').length + pushAlong q ≤ cap := by
        intro k'
        by_cases hk : k' = k
        · rw [hk]
          have hlenk := hlen k
          have hlenPush : (stk' k).length = (stk k).length + 1 := by
            unfold stk'; rw [Function.update_self]; simp
          simp only [pushAlong] at hlenk
          omega
        · have hk' : k ≠ k' := Ne.symm hk
          have hlenk := hlen k'
          have hsame : (stk' k').length = (stk k').length := by
            unfold stk'; rw [Function.update_of_ne hk]
          simp only [pushAlong] at hlenk
          omega
      have hbase' : base + 1 + pushCount q ≤ pushBound M := by
        simp only [pushCount] at hbase
        omega
      exact ih (base + 1) gs { lw with cell := cell' } st stk' hrails hrep' hlen' hbase'
  | peek k g q ih =>
      simp only [runStmt, exec]
      let top := headWire lw.cell k
      have hhead := headWire_oh k hrails
        (by have hlenk := hlen k; simp only [pushAlong] at hlenk; omega)
        (fun i => hrep.cell_oh k i)
      have htopLt : ∀ t, top t < gs.length := fun t =>
        headWire_lt (fun k i t => hrep.valid_cell k i t) hrails.false_lt hrails.true_lt k t
      have hmt := mapTop_spec inpA k g hrep.state_oh hhead hrep.valid_state htopLt
      let asg := mapTop inpA k gs lw.state top g
      obtain ⟨extra, happ⟩ := mapTop_append inpA k gs lw.state top g
      have hrep' : LocWires.Represents inp asg.1 { lw with state := asg.2 }
          (g st (headSym inpA k (stk k).head?)) stk := {
        valid_state := hmt.1
        valid_cell := fun k' i t => by
          rw [happ, List.length_append]; exact Nat.lt_add_right _ (hrep.valid_cell k' i t)
        state_oh := hmt.2.1
        cell_oh := fun k' i => by rw [happ]; exact (hrep.cell_oh k' i).append (hrep.valid_cell k' i)
      }
      have hrails' : BoolRails inp asg.1 := by rw [happ]; exact hrails.mono
      have hlen' : ∀ k', (stk k').length + pushAlong q ≤ cap := by
        intro k'; simpa [pushAlong] using hlen k'
      have hbase' : base + pushCount q ≤ pushBound M := by simpa [pushCount] using hbase
      exact ih base asg.1 { lw with state := asg.2 } (g st (headSym inpA k (stk k).head?)) stk
        hrails' hrep' hlen' hbase'
  | pop k g q ih =>
      simp only [runStmt, exec]
      let top := headWire lw.cell k
      have hhead := headWire_oh k hrails
        (by have hlenk := hlen k; simp only [pushAlong] at hlenk; omega)
        (fun i => hrep.cell_oh k i)
      have htopLt : ∀ t, top t < gs.length := fun t =>
        headWire_lt (fun k i t => hrep.valid_cell k i t) hrails.false_lt hrails.true_lt k t
      have hmt := mapTop_spec inpA k g hrep.state_oh hhead hrep.valid_state htopLt
      let asg := mapTop inpA k gs lw.state top g
      let cell' := setStack k lw.cell (shiftPop (lw.cell k))
      let stk' := Function.update stk k (stk k).tail
      obtain ⟨extra, happ⟩ := mapTop_append inpA k gs lw.state top g
      have hpop : ∀ k' (i : Fin cap), OneHotAt inp gs (cell' k' i) ((stk' k')[i.val]?) := by
        intro k' i
        by_cases hk : k' = k
        · rw [hk]
          have hwire : cell' k i = shiftPop (lw.cell k) i := by
            funext t; unfold cell'; rw [setStack, if_pos rfl]
          have hstk : stk' k = (stk k).tail := by
            unfold stk'; rw [Function.update_self]
          rw [hwire, hstk]
          exact shiftPop_oh hrails
            (by have hlenk := hlen k; simp only [pushAlong] at hlenk; omega)
            (fun j => hrep.cell_oh k j) i
        · have hk' : k ≠ k' := Ne.symm hk
          have hwire : cell' k' i = lw.cell k' i := by
            funext t; unfold cell'; rw [setStack, if_neg hk]
          have hstk : stk' k' = stk k' := by
            unfold stk'; rw [Function.update_of_ne hk]
          rw [hwire, hstk]
          exact hrep.cell_oh k' i
      have hcellLt : ∀ k' i t, cell' k' i t < gs.length := fun k' i t =>
        setStack_lt k (fun k' i t => hrep.valid_cell k' i t)
          (fun i t =>
            shiftPop_lt (fun i t => hrep.valid_cell k i t) hrails.false_lt hrails.true_lt i t)
          k' i t
      have hrep' : LocWires.Represents inp asg.1 { state := asg.2, cell := cell' }
          (g st (headSym inpA k (stk k).head?)) stk' := {
        valid_state := hmt.1
        valid_cell := fun k' i t => by
          rw [happ, List.length_append]; exact Nat.lt_add_right _ (hcellLt k' i t)
        state_oh := hmt.2.1
        cell_oh := fun k' i => by rw [happ]; exact (hpop k' i).append (hcellLt k' i)
      }
      have hrails' : BoolRails inp asg.1 := by rw [happ]; exact hrails.mono
      have hlen' : ∀ k', (stk' k').length + pushAlong q ≤ cap := by
        intro k'
        by_cases hk : k' = k
        · rw [hk]
          have hlenk := hlen k
          have htail : (stk' k).length ≤ (stk k).length := by
            unfold stk'; rw [Function.update_self]; cases stk k <;> simp
          simp only [pushAlong] at hlenk
          omega
        · have hk' : k ≠ k' := Ne.symm hk
          have hlenk := hlen k'
          have hsame : (stk' k').length = (stk k').length := by
            unfold stk'; rw [Function.update_of_ne hk]
          simp only [pushAlong] at hlenk
          omega
      have hbase' : base + pushCount q ≤ pushBound M := by simpa [pushCount] using hbase
      exact ih base asg.1 { state := asg.2, cell := cell' }
        (g st (headSym inpA k (stk k).head?)) stk' hrails' hrep' hlen' hbase'
  | branch c q1 q2 ih1 ih2 =>
      simp only [runStmt]
      let cond := lookupOne gs lw.state c
      obtain ⟨e0, h0⟩ := lookupOne_append gs lw.state c
      have hrep0 : LocWires.Represents inp cond.1 lw st stk := by rw [h0]; exact hrep.mono
      have hrails0 : BoolRails inp cond.1 := by rw [h0]; exact hrails.mono
      have hlen1 : ∀ k, (stk k).length + pushAlong q1 ≤ cap := by
        intro k
        have hlenk := hlen k
        simp only [pushAlong] at hlenk
        exact le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hlenk
      have hbase1 : base + pushCount q1 ≤ pushBound M := by
        simp only [pushCount] at hbase
        omega
      have ihA := ih1 base cond.1 lw st stk hrails0 hrep0 hlen1 hbase1
      let r1 := runStmt inpA lab base q1 cap cond.1 lw
      obtain ⟨e1, h1⟩ := runStmt_append inpA lab base q1 cap cond.1 lw
      have hrepB : LocWires.Represents inp r1.1 lw st stk := by rw [h1]; exact hrep0.mono
      have hrailsB : BoolRails inp r1.1 := by rw [h1]; exact hrails0.mono
      have hlen2 : ∀ k, (stk k).length + pushAlong q2 ≤ cap := by
        intro k
        have hlenk := hlen k
        simp only [pushAlong] at hlenk
        exact le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hlenk
      have hbase2 : base + pushCount q1 + pushCount q2 ≤ pushBound M := by
        simpa [pushCount, Nat.add_assoc] using hbase
      have ihB := ih2 (base + pushCount q1) r1.1 lw st stk hrailsB hrepB hlen2 hbase2
      let r2 := runStmt inpA lab (base + pushCount q1) q2 cap r1.1 lw
      obtain ⟨e2, h2⟩ := runStmt_append inpA lab (base + pushCount q1) q2 cap r1.1 lw
      have h1on2 : ConfigWires.Represents inp r2.1 r1.2 (exec inpA lab base q1 st stk).1
          (exec inpA lab base q1 st stk).2.1 (exec inpA lab base q1 st stk).2.2 := by
        rw [h2]; exact ihA.2.mono
      have hcond : evalAt inp r2.1 cond.2 = c st := by
        have he := lookupOne_eval inp gs lw.state c st hrep.state_oh hrep.valid_state
        have hlt := lookupOne_wire_lt gs lw.state c
        have hlt1 : cond.2 < (cond.1 ++ e1).length := by
          rw [List.length_append]; exact Nat.lt_add_right _ hlt
        rw [h2, h1]
        rw [evalAt_append inp (cond.1 ++ e1) e2 cond.2 (by
          rw [List.length_append]; exact Nat.lt_add_right _ hlt)]
        rw [evalAt_append inp cond.1 e1 cond.2 hlt]
        exact he
      have hc0 : cond.2 < r2.1.length := by
        have hlt := lookupOne_wire_lt gs lw.state c
        rw [h2, h1, List.length_append, List.length_append]
        exact Nat.lt_add_right _ (Nat.lt_add_right _ hlt)
      have hrailsF : BoolRails inp (muxCfg cap r2.1 cond.2 r1.2 r2.2).1 := by
        obtain ⟨e3, h3⟩ := muxCfg_append cap r2.1 cond.2 r1.2 r2.2
        rw [h3]; exact ihB.1.mono
      cases hb : c st with
      | true =>
          have hmux := muxCfg_represents (b := true) (by rw [hcond]; exact hb) hc0 h1on2 ihB.2
          simp only [exec, hb]
          exact ⟨hrailsF, hmux⟩
      | false =>
          have hmux := muxCfg_represents (b := false) (by rw [hcond]; exact hb) hc0 h1on2 ihB.2
          simp only [exec, hb]
          exact ⟨hrailsF, hmux⟩

lemma selectWires_length_le : ∀ pairs : List (ℕ × Bool), (selectWires pairs).length ≤ pairs.length
  | [] => by simp [selectWires]
  | ⟨_, false⟩ :: rest => by
      simp only [selectWires, List.length_cons]
      exact Nat.le_trans (selectWires_length_le rest) (Nat.le_succ _)
  | ⟨_, true⟩ :: rest => by
      simp only [selectWires, List.length_cons]
      have ih := selectWires_length_le rest
      omega

lemma enum_length (α : Type) [Fintype α] : (enum α).length = Fintype.card α := by
  simp [enum, List.length_map, List.length_finRange]

lemma lookupOne_length_le {α : Type} [Fintype α] [DecidableEq α] (gs : List Gate)
    (wire : α → ℕ) (p : α → Bool) :
    (lookupOne gs wire p).1.length ≤ gs.length + Fintype.card α + 1 := by
  simp only [lookupOne, buildOrList_length]
  have hsel := selectWires_length_le (pairList wire p)
  have hpair : (pairList wire p).length = Fintype.card α := by
    simp [pairList, List.length_map, enum_length]
  omega

lemma assignAll_length_le {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (gs : List Gate) (wire : α → ℕ) (f : α → β) (bs : List β) :
    (assignAll gs wire f bs).1.length ≤ gs.length + bs.length * (Fintype.card α + 1) := by
  induction bs generalizing gs with
  | nil => simp [assignAll]
  | cons b bs ih =>
      simp only [assignAll, List.length_cons]
      have hlook := lookupOne_length_le gs wire (fun a => decide (f a = b))
      have ih' := ih (lookupOne gs wire (fun a => decide (f a = b))).1
      calc
        (assignAll (lookupOne gs wire (fun a => decide (f a = b))).1 wire f bs).1.length ≤
            (lookupOne gs wire (fun a => decide (f a = b))).1.length +
              bs.length * (Fintype.card α + 1) := ih'
        _ ≤ gs.length + Fintype.card α + 1 + bs.length * (Fintype.card α + 1) :=
          Nat.add_le_add_right hlook _
        _ = gs.length + (bs.length + 1) * (Fintype.card α + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          ac_rfl

lemma muxPointwise_length {ι : Type} [DecidableEq ι] (gs : List Gate) (c : ℕ) (A B : ι → ℕ)
    (xs : List ι) : (muxPointwise gs c A B xs).1.length = gs.length + 4 * xs.length := by
  induction xs generalizing gs with
  | nil => simp [muxPointwise]
  | cons x xs ih =>
      simp only [muxPointwise, buildIte_length, ih, List.length_cons]
      omega

lemma card_opt_tok (M : FinTM2) : Fintype.card (Option (Tok M)) = Fintype.card (Tok M) + 1 :=
  Fintype.card_option

lemma card_opt_lab (M : FinTM2) : Fintype.card (Option M.Λ) = Fintype.card M.Λ + 1 :=
  Fintype.card_option

lemma card_cells (M : FinTM2) (cap : ℕ) :
    Fintype.card (M.K × Fin cap × Option (Tok M)) =
      Fintype.card M.K * cap * (Fintype.card (Tok M) + 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_opt_tok, Nat.mul_assoc]

/-- Gates added by one configuration mux. Linear in `cap`, independent of the input and the step. -/
def muxCfgCost (M : FinTM2) (cap : ℕ) : ℕ :=
  4 * ((Fintype.card M.Λ + 1) + Fintype.card M.σ +
    Fintype.card M.K * cap * (Fintype.card (Tok M) + 1))

lemma muxCfg_length {M : FinTM2} (cap : ℕ) (gs : List Gate) (c : ℕ)
    (cw1 cw2 : ConfigWires M cap) :
    (muxCfg cap gs c cw1 cw2).1.length = gs.length + muxCfgCost M cap := by
  simp only [muxCfg, muxPointwise_length, muxCfgCost, enum_length, card_opt_lab, card_cells]
  omega

/-- Gates added by one head-dependent state update. Independent of `cap`. -/
def mapTopCost (M : FinTM2) : ℕ :=
  let s := Fintype.card M.σ
  let t := Fintype.card (Tok M) + 1
  s * t + s * (s * t + 1)

lemma mapTop_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (k : M.K) (gs : List Gate)
    (state : M.σ → ℕ) (top : Option (Tok M) → ℕ) (g : M.σ → Option (M.Γ k) → M.σ) :
    (mapTop inpA k gs state top g).1.length ≤ gs.length + mapTopCost M := by
  have hprod : Fintype.card (M.σ × Option (Tok M)) =
      Fintype.card M.σ * (Fintype.card (Tok M) + 1) := by
    rw [Fintype.card_prod, card_opt_tok]
  simp only [mapTop, mapTopCost]
  have hassign := assignAll_length_le (andEnum gs state top).1 (andEnum gs state top).2
    (topFun inpA k g) (enum M.σ)
  have henum : (enum M.σ).length = Fintype.card M.σ := enum_length _
  simp only [andEnum_length, henum, hprod] at hassign
  omega

def stmtNodes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .halt => 1
  | .goto _ => 1
  | .load _ q => stmtNodes q + 1
  | .push _ _ q => stmtNodes q + 1
  | .peek _ _ q => stmtNodes q + 1
  | .pop _ _ q => stmtNodes q + 1
  | .branch _ q1 q2 => stmtNodes q1 + stmtNodes q2 + 1

/-- Gates one statement may add. Depends on `cap` only through branch muxes. -/
def stmtGateBound (M : FinTM2) (cap : ℕ) : TM2.Stmt M.Γ M.Λ M.σ → ℕ
  | .halt => 0
  | .goto _ => (Fintype.card M.Λ + 1) * (Fintype.card M.σ + 1)
  | .load _ q => Fintype.card M.σ * (Fintype.card M.σ + 1) + stmtGateBound M cap q
  | .push _ _ q => stmtGateBound M cap q
  | .peek _ _ q => mapTopCost M + stmtGateBound M cap q
  | .pop _ _ q => mapTopCost M + stmtGateBound M cap q
  | .branch _ q1 q2 =>
      (Fintype.card M.σ + 1) + stmtGateBound M cap q1 + stmtGateBound M cap q2 + muxCfgCost M cap

lemma runStmt_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lab : M.Λ) (base : ℕ)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (cap : ℕ) (gs : List Gate) (lw : LocWires M cap) :
    (runStmt inpA lab base q cap gs lw).1.length ≤ gs.length + stmtGateBound M cap q := by
  induction q generalizing base gs lw with
  | halt => simp [runStmt, stmtGateBound]
  | goto f =>
      simp only [runStmt, stmtGateBound]
      have h := assignAll_length_le gs lw.state (fun s => some (f s)) (enum (Option M.Λ))
      have henum : (enum (Option M.Λ)).length = Fintype.card M.Λ + 1 := by
        rw [enum_length, card_opt_lab]
      simp only [henum] at h
      omega
  | load a q ih =>
      simp only [runStmt, stmtGateBound]
      have h := assignAll_length_le gs lw.state a (enum M.σ)
      have henum : (enum M.σ).length = Fintype.card M.σ := enum_length _
      have ih' := ih base (assignAll gs lw.state a (enum M.σ)).1
        { lw with state := (assignAll gs lw.state a (enum M.σ)).2 }
      simp only [henum] at h
      omega
  | push k _ q ih =>
      simpa [runStmt, stmtGateBound] using ih (base + 1) gs
        { lw with cell := setStack k lw.cell (shiftPush (lw.cell k)
            (pushTopWire lab (Fin.ofNat (pushBound M) base) k lw.state)) }
  | peek k g q ih =>
      simp only [runStmt, stmtGateBound]
      have h := mapTop_length_le inpA k gs lw.state (headWire lw.cell k) g
      have ih' := ih base (mapTop inpA k gs lw.state (headWire lw.cell k) g).1
        { lw with state := (mapTop inpA k gs lw.state (headWire lw.cell k) g).2 }
      omega
  | pop k g q ih =>
      simp only [runStmt, stmtGateBound]
      have h := mapTop_length_le inpA k gs lw.state (headWire lw.cell k) g
      have ih' := ih base (mapTop inpA k gs lw.state (headWire lw.cell k) g).1
        { state := (mapTop inpA k gs lw.state (headWire lw.cell k) g).2
          cell := setStack k lw.cell (shiftPop (lw.cell k)) }
      omega
  | branch c q1 q2 ih1 ih2 =>
      simp only [runStmt, stmtGateBound]
      have hcond := lookupOne_length_le gs lw.state c
      have ihA := ih1 base (lookupOne gs lw.state c).1 lw
      have ihB := ih2 (base + pushCount q1)
        (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw
      have hmux := muxCfg_length cap
        (runStmt inpA lab (base + pushCount q1) q2 cap
          (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw).1
        (lookupOne gs lw.state c).2
        (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).2
        (runStmt inpA lab (base + pushCount q1) q2 cap
          (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw).2
      calc
        (muxCfg cap
            (runStmt inpA lab (base + pushCount q1) q2 cap
              (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw).1
            (lookupOne gs lw.state c).2
            (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).2
            (runStmt inpA lab (base + pushCount q1) q2 cap
              (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw).2).1.length =
          (runStmt inpA lab (base + pushCount q1) q2 cap
            (runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1 lw).1.length +
            muxCfgCost M cap := hmux
        _ ≤ ((runStmt inpA lab base q1 cap (lookupOne gs lw.state c).1 lw).1.length +
            stmtGateBound M cap q2) + muxCfgCost M cap := by
          gcongr
        _ ≤ (((lookupOne gs lw.state c).1.length + stmtGateBound M cap q1) +
            stmtGateBound M cap q2) + muxCfgCost M cap := by
          gcongr
        _ ≤ ((gs.length + Fintype.card M.σ + 1 + stmtGateBound M cap q1) +
            stmtGateBound M cap q2) + muxCfgCost M cap := by
          gcongr
        _ = gs.length + ((Fintype.card M.σ + 1) + stmtGateBound M cap q1 +
            stmtGateBound M cap q2 + muxCfgCost M cap) := by
          omega

def localCost (M : FinTM2) : ℕ :=
  mapTopCost M + (Fintype.card M.Λ + 1) * (Fintype.card M.σ + 1) +
    Fintype.card M.σ * (Fintype.card M.σ + 1) + (Fintype.card M.σ + 1)

def muxConst (M : FinTM2) : ℕ :=
  4 * ((Fintype.card M.Λ + 1) + Fintype.card M.σ)

def muxLin (M : FinTM2) : ℕ :=
  4 * (Fintype.card M.K * (Fintype.card (Tok M) + 1))

lemma muxCfgCost_split (M : FinTM2) (cap : ℕ) :
    muxCfgCost M cap = muxConst M + muxLin M * cap := by
  simp only [muxCfgCost, muxConst, muxLin, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]

lemma le_succ_mul {n a c : ℕ} (ha : a ≤ n * c) : a ≤ (n + 1) * c := by
  refine le_trans ha ?_
  rw [Nat.succ_mul]
  exact Nat.le_add_right _ _

lemma add_le_succ_mul {n a b c : ℕ} (ha : a ≤ c) (hb : b ≤ n * c) : a + b ≤ (n + 1) * c := by
  refine le_trans (Nat.add_le_add ha hb) ?_
  rw [← Nat.add_comm, ← Nat.succ_mul]

lemma stmtGateBound_node (M : FinTM2) (cap : ℕ) (q : TM2.Stmt M.Γ M.Λ M.σ) :
    stmtGateBound M cap q ≤ stmtNodes q * (localCost M + muxCfgCost M cap) := by
  let c := localCost M + muxCfgCost M cap
  have hgoto : (Fintype.card M.Λ + 1) * (Fintype.card M.σ + 1) ≤ c := by
    let term := (Fintype.card M.Λ + 1) * (Fintype.card M.σ + 1)
    have h1 : term ≤ mapTopCost M + term := Nat.le_add_left term (mapTopCost M)
    have h2 : mapTopCost M + term ≤ localCost M := by
      simp only [localCost, term]
      exact Nat.le_trans (Nat.le_add_right (mapTopCost M + term)
          (Fintype.card M.σ * (Fintype.card M.σ + 1)))
        (Nat.le_add_right _ (Fintype.card M.σ + 1))
    exact le_trans (le_trans h1 h2) (by
      simp only [c]; exact Nat.le_add_right (localCost M) (muxCfgCost M cap))
  have hload : Fintype.card M.σ * (Fintype.card M.σ + 1) ≤ c := by
    let term := Fintype.card M.σ * (Fintype.card M.σ + 1)
    let pre := mapTopCost M + (Fintype.card M.Λ + 1) * (Fintype.card M.σ + 1)
    have h1 : term ≤ pre + term := Nat.le_add_left term pre
    have h2 : pre + term ≤ localCost M := by
      simp only [localCost, term, pre]
      exact Nat.le_add_right (pre + term) (Fintype.card M.σ + 1)
    exact le_trans (le_trans h1 h2) (by
      simp only [c]; exact Nat.le_add_right (localCost M) (muxCfgCost M cap))
  have hmap : mapTopCost M ≤ c := by
    have h1 : mapTopCost M ≤ localCost M := by
      simp only [localCost]
      exact Nat.le_trans (Nat.le_add_right (mapTopCost M) _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact le_trans h1 (by simp only [c]; exact Nat.le_add_right (localCost M) (muxCfgCost M cap))
  have hbranch : Fintype.card M.σ + 1 + muxCfgCost M cap ≤ c := by
    have hstate : Fintype.card M.σ + 1 ≤ localCost M := by
      simp only [localCost]
      exact Nat.le_add_left (Fintype.card M.σ + 1) _
    exact le_trans (Nat.add_le_add hstate (Nat.le_refl (muxCfgCost M cap)))
      (by simp only [c]; exact Nat.add_le_add_right (Nat.le_add_right (localCost M) 0) _)
  induction q with
  | halt => simp [stmtGateBound, stmtNodes]
  | goto _ =>
      simpa [stmtGateBound, stmtNodes, c] using hgoto
  | load _ q ih =>
      simp only [stmtGateBound, stmtNodes]
      exact add_le_succ_mul (c := c) hload ih
  | push _ _ q ih =>
      simp only [stmtGateBound, stmtNodes]
      exact le_succ_mul (c := c) ih
  | peek _ _ q ih =>
      simp only [stmtGateBound, stmtNodes]
      exact add_le_succ_mul (c := c) hmap ih
  | pop _ _ q ih =>
      simp only [stmtGateBound, stmtNodes]
      exact add_le_succ_mul (c := c) hmap ih
  | branch _ q1 q2 ih1 ih2 =>
      simp only [stmtGateBound, stmtNodes]
      have hsub : stmtGateBound M cap q1 + stmtGateBound M cap q2 ≤
          (stmtNodes q1 + stmtNodes q2) * c := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (by simpa [c] using ih1) (by simpa [c] using ih2)
      have hsum : Fintype.card M.σ + 1 + stmtGateBound M cap q1 + stmtGateBound M cap q2 +
          muxCfgCost M cap ≤ (stmtNodes q1 + stmtNodes q2) * c + c := by
        have hre : (Fintype.card M.σ + 1 + muxCfgCost M cap) +
            (stmtGateBound M cap q1 + stmtGateBound M cap q2) ≤
              c + (stmtNodes q1 + stmtNodes q2) * c :=
          Nat.add_le_add hbranch hsub
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hre
      have hfactor : (stmtNodes q1 + stmtNodes q2) * c + c =
          (stmtNodes q1 + stmtNodes q2 + 1) * c := by
        rw [← Nat.succ_mul]
      rw [hfactor] at hsum
      simpa [c, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum

def programNodes (M : FinTM2) : ℕ :=
  ((enum M.Λ).map fun lab => stmtNodes (M.m lab)).sum

lemma sum_stmt_le (M : FinTM2) (cap : ℕ) (labs : List M.Λ) :
    (labs.map fun lab => stmtGateBound M cap (M.m lab)).sum ≤
      (labs.map fun lab => stmtNodes (M.m lab)).sum * (localCost M + muxCfgCost M cap) := by
  induction labs with
  | nil => simp
  | cons lab labs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hnode := stmtGateBound_node M cap (M.m lab)
      refine le_trans (Nat.add_le_add hnode ih) ?_
      rw [← Nat.add_mul]

/-- One full machine step, including the label mux. Linear in `cap`. -/
def stepGateBound (M : FinTM2) (cap : ℕ) : ℕ :=
  programNodes M * (localCost M + muxCfgCost M cap) + Fintype.card M.Λ * muxCfgCost M cap

def stepCoeff (M : FinTM2) : ℕ :=
  (programNodes M + Fintype.card M.Λ) * (localCost M + muxConst M + muxLin M)

lemma affine_le (x y cap : ℕ) : x + y * cap ≤ (x + y) * (cap + 1) := by
  have hx : x ≤ x * (cap + 1) := by
    rw [Nat.mul_succ]
    exact Nat.le_add_left x (x * cap)
  have hy : y * cap ≤ y * (cap + 1) := by
    rw [Nat.mul_succ]
    exact Nat.le_add_right _ _
  have hsum := Nat.add_le_add hx hy
  rw [Nat.add_mul]
  exact hsum

lemma stepGateBound_le (M : FinTM2) (cap : ℕ) :
    stepGateBound M cap ≤ stepCoeff M * (cap + 1) := by
  rw [stepGateBound, stepCoeff, muxCfgCost_split]
  set x := localCost M + muxConst M
  set y := muxLin M
  set n := programNodes M
  set k := Fintype.card M.Λ
  have hmain := affine_le x y cap
  have hmux : muxConst M + y * cap ≤ (x + y) * (cap + 1) := by
    have hle : muxConst M + y * cap ≤ localCost M + (muxConst M + y * cap) :=
      Nat.le_add_left _ _
    rw [← Nat.add_assoc] at hle
    simpa [x] using le_trans hle hmain
  have hmul := Nat.mul_le_mul_left n hmain
  have hmulk := Nat.mul_le_mul_left k hmux
  have hsum := Nat.add_le_add hmul hmulk
  rw [← Nat.add_mul] at hsum
  simpa [x, Nat.add_assoc, Nat.mul_assoc] using hsum

def runLabels {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (lw : LocWires M cap) : List M.Λ → List Gate × List (M.Λ × ConfigWires M cap)
  | [] => (gs, [])
  | lab :: labs =>
      let r := runStmt inpA lab 0 (M.m lab) cap gs lw
      let rest := runLabels inpA cap r.1 lw labs
      (rest.1, (lab, r.2) :: rest.2)

def muxAll {M : FinTM2} (cap : ℕ) (gs : List Gate) (sel : M.Λ → ℕ) (acc : ConfigWires M cap) :
    List (M.Λ × ConfigWires M cap) → List Gate × ConfigWires M cap
  | [] => (gs, acc)
  | p :: ps =>
      let m := muxCfg cap gs (sel p.1) p.2 acc
      muxAll cap m.1 sel m.2 ps

lemma runLabels_length {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (lw : LocWires M cap) (labs : List M.Λ) :
    (runLabels inpA cap gs lw labs).1.length ≤
      gs.length + (labs.map fun lab => stmtGateBound M cap (M.m lab)).sum := by
  induction labs generalizing gs with
  | nil => simp [runLabels]
  | cons lab labs ih =>
      simp only [runLabels, List.map_cons, List.sum_cons]
      have h := runStmt_length_le inpA lab 0 (M.m lab) cap gs lw
      have ih' := ih (runStmt inpA lab 0 (M.m lab) cap gs lw).1
      exact le_trans ih' (le_trans (Nat.add_le_add_right h _) (by
        rw [Nat.add_assoc]))

lemma muxAll_length {M : FinTM2} (cap : ℕ) (gs : List Gate) (sel : M.Λ → ℕ)
    (acc : ConfigWires M cap) (ps : List (M.Λ × ConfigWires M cap)) :
    (muxAll cap gs sel acc ps).1.length ≤ gs.length + ps.length * muxCfgCost M cap := by
  induction ps generalizing gs acc with
  | nil => simp [muxAll]
  | cons p ps ih =>
      simp only [muxAll, List.length_cons]
      have h := muxCfg_length cap gs (sel p.1) p.2 acc
      have ih' := ih (muxCfg cap gs (sel p.1) p.2 acc).1 (muxCfg cap gs (sel p.1) p.2 acc).2
      rw [h, Nat.add_assoc] at ih'
      refine le_trans ih' ?_
      rw [Nat.succ_mul, Nat.add_comm (muxCfgCost M cap)]

/-- One pinned step: run every label from the same wires, then mux by the label one-hot.
The `none` label keeps the incoming configuration, so a halted machine stutters. -/
def stepCircuit {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (cw : ConfigWires M cap) : List Gate × ConfigWires M cap :=
  let ran := runLabels inpA cap gs { state := cw.state, cell := cw.cell } (enum M.Λ)
  muxAll cap ran.1 (fun lab => cw.label (some lab)) cw ran.2

lemma stepCircuit_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (cw : ConfigWires M cap) :
    (stepCircuit inpA cap gs cw).1.length ≤ gs.length + stepGateBound M cap := by
  simp only [stepCircuit, stepGateBound]
  have hrun := runLabels_length inpA cap gs { state := cw.state, cell := cw.cell } (enum M.Λ)
  have hmux := muxAll_length cap (runLabels inpA cap gs { state := cw.state, cell := cw.cell }
    (enum M.Λ)).1 (fun lab => cw.label (some lab)) cw
    (runLabels inpA cap gs { state := cw.state, cell := cw.cell } (enum M.Λ)).2
  have hsum := sum_stmt_le M cap (enum M.Λ)
  have hlen : (enum M.Λ).length = Fintype.card M.Λ := enum_length _
  have hpair :
      ((runLabels inpA cap gs { state := cw.state, cell := cw.cell } (enum M.Λ)).2).length =
      (enum M.Λ).length := by
    clear hrun hmux hsum
    induction enum M.Λ generalizing gs with
    | nil => simp [runLabels]
    | cons lab labs ih =>
        simp only [runLabels, List.length_cons]
        simpa using
          ih (runStmt inpA lab 0 (M.m lab) cap gs { state := cw.state, cell := cw.cell }).1
  refine le_trans hmux ?_
  refine le_trans (Nat.add_le_add_right hrun _) ?_
  rw [Nat.add_assoc]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right hsum _) _) ?_
  rw [hpair, hlen, programNodes]

def rollout {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (n cap : ℕ) :
    ℕ → List Gate × ConfigWires M cap
  | 0 => (initGates n, initWires M n cap)
  | t + 1 =>
      let prev := rollout inpA n cap t
      stepCircuit inpA cap prev.1 prev.2

lemma rollout_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (n cap t : ℕ) :
    (rollout inpA n cap t).1.length ≤ (initGates n).length + t * stepGateBound M cap := by
  induction t with
  | zero => simp [rollout]
  | succ t ih =>
      simp only [rollout]
      have hstep := stepCircuit_length_le inpA cap (rollout inpA n cap t).1 (rollout inpA n cap t).2
      refine le_trans hstep (le_trans (Nat.add_le_add_right ih _) ?_)
      rw [Nat.succ_mul, Nat.add_assoc]

def timePoly (p : Polynomial ℕ) : Polynomial ℕ := p.comp (Polynomial.C 3 * Polynomial.X)

/-- A tableau of `T` pinned steps is bounded by a polynomial in the input length.
The per-step cost is `stepGateBound`, which depends on the tape capacity and the machine,
not on the input bits or the time index. -/
theorem circuit_size_bound (M : FinTM2) (p : Polynomial ℕ) (inpA : M.Γ M.k₀ ≃ Bool) :
    ∃ q : Polynomial ℕ, ∀ n : ℕ,
      let T := p.eval (3 * n)
      let cap := 3 * n + pushAlongMax M * T + 1
      (rollout inpA n cap T).1.length ≤ q.eval n := by
  let coeff : ℕ := stepCoeff M
  let t := timePoly p
  let capPoly : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C (pushAlongMax M) * t + Polynomial.C 1
  refine ⟨Polynomial.C coeff * t * (capPoly + 1) + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 2, ?_⟩
  intro n
  let T := p.eval (3 * n)
  let cap := 3 * n + pushAlongMax M * T + 1
  have hT : T = t.eval n := by
    simp [T, t, timePoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X]
  have hcap : cap = capPoly.eval n := by
    simp [cap, capPoly, hT, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]
  have hroll := rollout_length_le inpA n cap T
  have hstep : stepGateBound M cap ≤ coeff * (cap + 1) := stepGateBound_le M cap
  have hmul : T * stepGateBound M cap ≤ coeff * T * (cap + 1) := by
    have := Nat.mul_le_mul_left T hstep
    simpa [Nat.mul_assoc, Nat.mul_left_comm] using this
  have hinit : (initGates n).length = 2 * n + 2 := initGates_length n
  calc
    (rollout inpA n cap T).1.length ≤ (initGates n).length + T * stepGateBound M cap := hroll
    _ ≤ coeff * T * (cap + 1) + (2 * n + 2) := by
      rw [hinit, Nat.add_comm]
      exact Nat.add_le_add_right hmul _
    _ = (Polynomial.C coeff * t * (capPoly + 1) + Polynomial.C 2 * Polynomial.X +
          Polynomial.C 2).eval n := by
      simp [hT, hcap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Nat.mul_assoc]
      omega

lemma pushCount_bound (M : FinTM2) (lab : M.Λ) : pushCount (M.m lab) ≤ pushBound M := by
  simpa [pushBound] using le_trans (pushCount_le_maxPush M lab) (Nat.le_succ (maxPush M))

lemma ConfigWires.Represents.toLoc {M : FinTM2} {m cap : ℕ} {inp : Fin m → Bool} {gs : List Gate}
    {cw : ConfigWires M cap} {lbl : Option M.Λ} {st : M.σ} {stk : M.K → List (Tok M)}
    (h : ConfigWires.Represents inp gs cw lbl st stk) :
    LocWires.Represents inp gs { state := cw.state, cell := cw.cell } st stk where
  valid_state := h.valid_state
  valid_cell := h.valid_cell
  state_oh := h.state_oh
  cell_oh := h.cell_oh

lemma runLabels_append {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (lw : LocWires M cap) (labs : List M.Λ) :
    ∃ extra, (runLabels inpA cap gs lw labs).1 = gs ++ extra := by
  induction labs generalizing gs with
  | nil => exact ⟨[], by simp [runLabels]⟩
  | cons lab labs ih =>
      obtain ⟨e1, h1⟩ := runStmt_append inpA lab 0 (M.m lab) cap gs lw
      obtain ⟨e2, h2⟩ := ih (runStmt inpA lab 0 (M.m lab) cap gs lw).1
      simp only [runLabels]
      exact ⟨e1 ++ e2, by rw [h2, h1]; simp [List.append_assoc]⟩

lemma runLabels_map {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (cap : ℕ) (gs : List Gate)
    (lw : LocWires M cap) (labs : List M.Λ) :
    ((runLabels inpA cap gs lw labs).2.map Prod.fst) = labs := by
  induction labs generalizing gs with
  | nil => simp [runLabels]
  | cons lab labs ih =>
      simp only [runLabels, List.map_cons]
      exact congrArg (fun t => lab :: t)
        (ih (runStmt inpA lab 0 (M.m lab) cap gs lw).1)

lemma runLabels_represents {M : FinTM2} {m cap : ℕ} (inp : Fin m → Bool)
    (inpA : M.Γ M.k₀ ≃ Bool) (gs : List Gate) (lw : LocWires M cap) (st : M.σ)
    (stk : M.K → List (Tok M)) (hrails : BoolRails inp gs)
    (hrep : LocWires.Represents inp gs lw st stk)
    (hlen : ∀ k, (stk k).length + pushAlongMax M ≤ cap) (labs : List M.Λ) :
    let r := runLabels inpA cap gs lw labs
    BoolRails inp r.1 ∧
      ∀ lab cw, (lab, cw) ∈ r.2 →
        ConfigWires.Represents inp r.1 cw (exec inpA lab 0 (M.m lab) st stk).1
          (exec inpA lab 0 (M.m lab) st stk).2.1 (exec inpA lab 0 (M.m lab) st stk).2.2 := by
  induction labs generalizing gs with
  | nil => simp [runLabels, hrails]
  | cons lab labs ih =>
      simp only [runLabels]
      have hlen1 : ∀ k, (stk k).length + pushAlong (M.m lab) ≤ cap := by
        intro k
        exact le_trans (Nat.add_le_add_left (pushAlong_le_max M lab) _) (hlen k)
      have hbase : 0 + pushCount (M.m lab) ≤ pushBound M := by
        simpa using pushCount_bound M lab
      have hr := runStmt_represents inp inpA lab 0 (M.m lab) gs lw st stk hrails hrep hlen1 hbase
      obtain ⟨e1, h1⟩ := runStmt_append inpA lab 0 (M.m lab) cap gs lw
      have hrep' : LocWires.Represents inp
          (runStmt inpA lab 0 (M.m lab) cap gs lw).1 lw st stk := by
        rw [h1]; exact hrep.mono
      have hrails' : BoolRails inp (runStmt inpA lab 0 (M.m lab) cap gs lw).1 := by
        rw [h1]; exact hrails.mono
      have ih' := ih (runStmt inpA lab 0 (M.m lab) cap gs lw).1 hrails' hrep'
      refine ⟨ih'.1, ?_⟩
      intro lab' cw hmem
      rcases List.mem_cons.1 hmem with hhead | htail
      · cases hhead
        obtain ⟨e2, h2⟩ :=
          runLabels_append inpA cap (runStmt inpA lab 0 (M.m lab) cap gs lw).1 lw labs
        have hmono := hr.2.mono (extra := e2)
        simpa [h2] using hmono
      · exact ih'.2 lab' cw htail

def containsLab {M : FinTM2} (lab : M.Λ) : List M.Λ → Bool
  | [] => false
  | a :: as => if lab = a then true else containsLab lab as

lemma containsLab_append_self {M : FinTM2} (lab : M.Λ) (seen : List M.Λ) :
    containsLab lab (seen ++ [lab]) = true := by
  induction seen with
  | nil => simp [containsLab]
  | cons a as ih =>
      simp only [List.cons_append, containsLab]
      by_cases h : lab = a
      · simp [h]
      · simp [h, ih]

lemma containsLab_append_ne {M : FinTM2} {lab lab0 : M.Λ} (seen : List M.Λ) (hne : lab0 ≠ lab) :
    containsLab lab0 (seen ++ [lab]) = containsLab lab0 seen := by
  induction seen with
  | nil => simp [containsLab, hne]
  | cons a as ih =>
      simp only [List.cons_append, containsLab]
      by_cases h : lab0 = a
      · simp [h]
      · simp [h, ih]

structure TokCfg (M : FinTM2) where
  label : Option M.Λ
  state : M.σ
  stk : M.K → List (Tok M)

/-- The configuration after the true label has been seen, otherwise the incoming one. -/
def afterSeen {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lbl : Option M.Λ) (st : M.σ)
    (stk : M.K → List (Tok M)) (seen : List M.Λ) : TokCfg M :=
  match lbl with
  | none => ⟨none, st, stk⟩
  | some lab =>
      bif containsLab lab seen then
        let e := exec inpA lab 0 (M.m lab) st stk
        ⟨e.1, e.2.1, e.2.2⟩
      else ⟨some lab, st, stk⟩

lemma muxAll_append {M : FinTM2} (cap : ℕ) (gs : List Gate) (sel : M.Λ → ℕ)
    (acc : ConfigWires M cap) (ps : List (M.Λ × ConfigWires M cap)) :
    ∃ extra, (muxAll cap gs sel acc ps).1 = gs ++ extra := by
  induction ps generalizing gs acc with
  | nil => exact ⟨[], by simp [muxAll]⟩
  | cons p ps ih =>
      obtain ⟨e1, h1⟩ := muxCfg_append cap gs (sel p.1) p.2 acc
      obtain ⟨e2, h2⟩ := ih (muxCfg cap gs (sel p.1) p.2 acc).1 (muxCfg cap gs (sel p.1) p.2 acc).2
      simp only [muxAll]
      exact ⟨e1 ++ e2, by rw [h2, h1]; simp [List.append_assoc]⟩

lemma muxAll_represents {M : FinTM2} {m cap : ℕ} (inp : Fin m → Bool)
    (inpA : M.Γ M.k₀ ≃ Bool) (gs : List Gate) (sel : M.Λ → ℕ) (acc : ConfigWires M cap)
    (ps : List (M.Λ × ConfigWires M cap)) (lbl : Option M.Λ) (st : M.σ)
    (stk : M.K → List (Tok M)) (seen : List M.Λ)
    (hacc : ConfigWires.Represents inp gs acc (afterSeen inpA lbl st stk seen).label
      (afterSeen inpA lbl st stk seen).state (afterSeen inpA lbl st stk seen).stk)
    (hcw : ∀ lab cw, (lab, cw) ∈ ps →
      ConfigWires.Represents inp gs cw (exec inpA lab 0 (M.m lab) st stk).1
        (exec inpA lab 0 (M.m lab) st stk).2.1 (exec inpA lab 0 (M.m lab) st stk).2.2)
    (hsel : ∀ lab, evalAt inp gs (sel lab) = decide (some lab = lbl))
    (hselLt : ∀ lab, sel lab < gs.length) :
    let r := muxAll cap gs sel acc ps
    ConfigWires.Represents inp r.1 r.2
      (afterSeen inpA lbl st stk (seen ++ ps.map Prod.fst)).label
      (afterSeen inpA lbl st stk (seen ++ ps.map Prod.fst)).state
      (afterSeen inpA lbl st stk (seen ++ ps.map Prod.fst)).stk := by
  induction ps generalizing gs acc seen with
  | nil => simpa [muxAll, afterSeen] using hacc
  | cons p ps ih =>
      obtain ⟨e1, h1⟩ := muxCfg_append cap gs (sel p.1) p.2 acc
      have hbit := hsel p.1
      have hcw1 := hcw p.1 p.2 (List.mem_cons.2 (Or.inl rfl))
      have hrestCw : ∀ lab cw, (lab, cw) ∈ ps →
          ConfigWires.Represents inp (muxCfg cap gs (sel p.1) p.2 acc).1 cw
            (exec inpA lab 0 (M.m lab) st stk).1 (exec inpA lab 0 (M.m lab) st stk).2.1
            (exec inpA lab 0 (M.m lab) st stk).2.2 := by
        intro lab cw hmem
        simpa [h1] using (hcw lab cw (List.mem_cons_of_mem _ hmem)).mono (extra := e1)
      have hsel' : ∀ lab, evalAt inp (muxCfg cap gs (sel p.1) p.2 acc).1 (sel lab) =
          decide (some lab = lbl) := by
        intro lab
        rw [h1, evalAt_append inp gs e1 (sel lab) (hselLt lab), hsel lab]
      have hlt' : ∀ lab, sel lab < (muxCfg cap gs (sel p.1) p.2 acc).1.length := by
        intro lab
        rw [h1, List.length_append]
        exact Nat.lt_add_right _ (hselLt lab)
      by_cases hhit : some p.1 = lbl
      · have hb : evalAt inp gs (sel p.1) = true := by simp [hbit, hhit]
        have hmux := muxCfg_represents (b := true) hb (hselLt p.1) hcw1 hacc
        have hacc' : ConfigWires.Represents inp (muxCfg cap gs (sel p.1) p.2 acc).1
            (muxCfg cap gs (sel p.1) p.2 acc).2
            (afterSeen inpA lbl st stk (seen ++ [p.1])).label
            (afterSeen inpA lbl st stk (seen ++ [p.1])).state
            (afterSeen inpA lbl st stk (seen ++ [p.1])).stk := by
          have hlab : lbl = some p.1 := hhit.symm
          simp only [cond_true] at hmux
          have heq : afterSeen inpA lbl st stk (seen ++ [p.1]) =
              ⟨(exec inpA p.1 0 (M.m p.1) st stk).1, (exec inpA p.1 0 (M.m p.1) st stk).2.1,
                (exec inpA p.1 0 (M.m p.1) st stk).2.2⟩ := by
            simp [afterSeen, hlab, containsLab_append_self]
          simpa [heq] using hmux
        have ih' := ih (muxCfg cap gs (sel p.1) p.2 acc).1
          (muxCfg cap gs (sel p.1) p.2 acc).2 (seen ++ [p.1]) hacc' hrestCw hsel' hlt'
        simpa [muxAll, List.map_cons, List.append_assoc, List.cons_append] using ih'
      · have hb : evalAt inp gs (sel p.1) = false := by simp [hbit, hhit]
        have hmux := muxCfg_represents (b := false) hb (hselLt p.1) hcw1 hacc
        have hacc' : ConfigWires.Represents inp (muxCfg cap gs (sel p.1) p.2 acc).1
            (muxCfg cap gs (sel p.1) p.2 acc).2
            (afterSeen inpA lbl st stk (seen ++ [p.1])).label
            (afterSeen inpA lbl st stk (seen ++ [p.1])).state
            (afterSeen inpA lbl st stk (seen ++ [p.1])).stk := by
          simp only [cond_false] at hmux
          have heq : afterSeen inpA lbl st stk (seen ++ [p.1]) =
              afterSeen inpA lbl st stk seen := by
            cases lbl with
            | none => simp [afterSeen]
            | some lab0 =>
                have hne : lab0 ≠ p.1 := by
                  intro h; exact hhit (congrArg some h.symm)
                simp [afterSeen, containsLab_append_ne _ hne]
          simpa [heq] using hmux
        have ih' := ih (muxCfg cap gs (sel p.1) p.2 acc).1
          (muxCfg cap gs (sel p.1) p.2 acc).2 (seen ++ [p.1]) hacc' hrestCw hsel' hlt'
        simpa [muxAll, List.map_cons, List.append_assoc, List.cons_append] using ih'

/-- One machine step on token stacks. A halted label stays put. -/
def tokStep {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lbl : Option M.Λ) (st : M.σ)
    (stk : M.K → List (Tok M)) : TokCfg M :=
  match lbl with
  | none => ⟨none, st, stk⟩
  | some lab =>
      let e := exec inpA lab 0 (M.m lab) st stk
      ⟨e.1, e.2.1, e.2.2⟩

lemma containsLab_of_mem {M : FinTM2} {lab : M.Λ} {l : List M.Λ} (h : lab ∈ l) :
    containsLab lab l = true := by
  induction l with
  | nil => cases h
  | cons a as ih =>
      simp only [containsLab]
      rcases List.mem_cons.1 h with rfl | hmem
      · simp
      · by_cases heq : lab = a
        · simp [heq]
        · simpa [heq] using ih hmem

lemma afterSeen_enum {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (lbl : Option M.Λ) (st : M.σ)
    (stk : M.K → List (Tok M)) :
    afterSeen inpA lbl st stk (enum M.Λ) = tokStep inpA lbl st stk := by
  cases lbl with
  | none => simp [afterSeen, tokStep]
  | some lab => simp [afterSeen, tokStep, containsLab_of_mem (mem_enum lab)]

theorem step_represents {M : FinTM2} {m cap : ℕ} (inp : Fin m → Bool)
    (inpA : M.Γ M.k₀ ≃ Bool) (gs : List Gate) (cw : ConfigWires M cap)
    (lbl : Option M.Λ) (st : M.σ) (stk : M.K → List (Tok M))
    (hrails : BoolRails inp gs) (hrep : ConfigWires.Represents inp gs cw lbl st stk)
    (hlen : ∀ k, (stk k).length + pushAlongMax M ≤ cap) :
    let r := stepCircuit inpA cap gs cw
    BoolRails inp r.1 ∧
      ConfigWires.Represents inp r.1 r.2 (tokStep inpA lbl st stk).label
        (tokStep inpA lbl st stk).state (tokStep inpA lbl st stk).stk := by
  let lw : LocWires M cap := { state := cw.state, cell := cw.cell }
  have hloc : LocWires.Represents inp gs lw st stk := hrep.toLoc
  have hrun := runLabels_represents inp inpA gs lw st stk hrails hloc hlen (enum M.Λ)
  obtain ⟨eRun, hRun⟩ := runLabels_append inpA cap gs lw (enum M.Λ)
  have hacc : ConfigWires.Represents inp (runLabels inpA cap gs lw (enum M.Λ)).1 cw
      (afterSeen inpA lbl st stk []).label (afterSeen inpA lbl st stk []).state
      (afterSeen inpA lbl st stk []).stk := by
    have hsame : afterSeen inpA lbl st stk [] = ⟨lbl, st, stk⟩ := by
      cases lbl <;> simp [afterSeen, containsLab]
    rw [hRun, hsame]
    exact hrep.mono
  have hcw : ∀ lab cw', (lab, cw') ∈ (runLabels inpA cap gs lw (enum M.Λ)).2 →
      ConfigWires.Represents inp (runLabels inpA cap gs lw (enum M.Λ)).1 cw'
        (exec inpA lab 0 (M.m lab) st stk).1 (exec inpA lab 0 (M.m lab) st stk).2.1
        (exec inpA lab 0 (M.m lab) st stk).2.2 := hrun.2
  have hsel : ∀ lab, evalAt inp (runLabels inpA cap gs lw (enum M.Λ)).1 (cw.label (some lab)) =
      decide (some lab = lbl) := by
    intro lab
    rw [hRun, evalAt_append inp gs eRun _ (hrep.valid_label (some lab)), hrep.label_oh (some lab)]
  have hlt : ∀ lab, cw.label (some lab) < (runLabels inpA cap gs lw (enum M.Λ)).1.length := by
    intro lab
    rw [hRun, List.length_append]
    exact Nat.lt_add_right _ (hrep.valid_label (some lab))
  have hmux := muxAll_represents inp inpA (runLabels inpA cap gs lw (enum M.Λ)).1
    (fun lab => cw.label (some lab)) cw (runLabels inpA cap gs lw (enum M.Λ)).2
    lbl st stk [] hacc hcw hsel hlt
  have hlabs := runLabels_map inpA cap gs lw (enum M.Λ)
  have hrails' : BoolRails inp (stepCircuit inpA cap gs cw).1 := by
    obtain ⟨extra, hx⟩ := muxAll_append cap (runLabels inpA cap gs lw (enum M.Λ)).1
      (fun lab => cw.label (some lab)) cw (runLabels inpA cap gs lw (enum M.Λ)).2
    have hrunRails : BoolRails inp (runLabels inpA cap gs lw (enum M.Λ)).1 := hrun.1
    rw [stepCircuit, hx]
    exact hrunRails.mono
  refine ⟨hrails', ?_⟩
  simpa [stepCircuit, hlabs, afterSeen_enum] using hmux

def stepTok {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (c : TokCfg M) : TokCfg M :=
  tokStep inpA c.label c.state c.stk

def initTok (M : FinTM2) (x : List Bool) : TokCfg M where
  label := some M.main
  state := M.initialState
  stk := initToks M x

lemma stepTok_len {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (c : TokCfg M) (k : M.K) :
    ((stepTok inpA c).stk k).length ≤ (c.stk k).length + pushAlongMax M := by
  cases hlab : c.label with
  | none => simp [stepTok, tokStep, hlab]
  | some lab =>
      simp only [stepTok, tokStep, hlab]
      exact le_trans (exec_len inpA lab 0 (M.m lab) c.state c.stk k)
        (Nat.add_le_add_left (pushAlong_le_max M lab) _)

lemma iterTok_len {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (x : List Bool) (t : ℕ) (k : M.K) :
    (((stepTok inpA)^[t] (initTok M x)).stk k).length ≤
      (initToks M x k).length + pushAlongMax M * t := by
  induction t with
  | zero => simp [initTok]
  | succ t ih =>
      have hstep := stepTok_len inpA ((stepTok inpA)^[t] (initTok M x)) k
      simp only [Function.iterate_succ_apply'] at hstep ⊢
      have h := le_trans hstep (Nat.add_le_add_right ih _)
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using h

lemma initToks_length (M : FinTM2) (x : List Bool) (k : M.K) :
    (initToks M x k).length ≤ 3 * x.length := by
  simp only [initToks]
  by_cases hk : k = M.k₀
  · simp [hk, List.length_map, bitEncode_listBool_length]
  · simp [hk]

def machineStutter (M : FinTM2) (c : M.Cfg) : M.Cfg := (M.step c).getD c

lemma step_none {M : FinTM2} {c : M.Cfg} (h : c.l = none) : M.step c = none := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => rfl
  | some _ => simp at h

lemma step_some {M : FinTM2} {c : M.Cfg} {lab : M.Λ} (h : c.l = some lab) :
    M.step c = some (stepAux (M.m lab) c.var c.stk) := by
  rcases c with ⟨l, v, s⟩
  cases l with
  | none => simp at h
  | some lab' =>
      have : lab' = lab := by simpa using h
      subst this
      rfl

def Decodes {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (c : TokCfg M) (real : M.Cfg) : Prop :=
  c.label = real.l ∧ c.state = real.var ∧ ∀ k, decodeList inpA k (c.stk k) = some (real.stk k)

lemma decode_input_bit {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (b : Bool) :
    decode inpA M.k₀ (Tok.input b) = some (inpA.invFun b) := by
  simp [decode]

lemma decodeList_inputs {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (l : List Bool) :
    decodeList inpA M.k₀ (l.map Tok.input) = some (l.map inpA.invFun) := by
  induction l with
  | nil => simp [decodeList]
  | cons b bs ih => simp [decodeList, decode_input_bit, ih]

lemma decodes_init {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (x : List Bool) :
    Decodes inpA (initTok M x) (initList M ((bitEncode x).map inpA.invFun)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k
  by_cases hk : k = M.k₀
  · subst hk
    simp [initTok, initToks, initList, decodeList_inputs]
  · simp [initTok, initToks, initList, decodeList, hk]

lemma decodes_step {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) {c : TokCfg M} {real : M.Cfg}
    (h : Decodes inpA c real) :
    Decodes inpA (stepTok inpA c) (machineStutter M real) := by
  cases hlab : c.label with
  | none =>
      have hreal : real.l = none := by rw [← h.1, hlab]
      have hstay : machineStutter M real = real := by
        rw [machineStutter, step_none hreal]
        rfl
      have htok : stepTok inpA c = c := by
        rcases c with ⟨label, state, stk⟩
        have : label = none := by simpa using hlab
        subst this
        rfl
      simpa [hstay, htok] using h
  | some lab =>
      have hstate : c.state = real.var := h.2.1
      have hreal : real.l = some lab := by rw [← h.1, hlab]
      have hag := exec_agrees inpA lab 0 (M.m lab) c.state c.stk real.stk
        (fun i _hi => by simp) (by simpa using pushCount_bound M lab) h.2.2
      have hmach : machineStutter M real = stepAux (M.m lab) real.var real.stk := by
        rw [machineStutter, step_some hreal]
        rfl
      simp only [stepTok, tokStep, hlab, hmach, hstate] at hag ⊢
      exact ⟨hag.1, hag.2.1, hag.2.2⟩

lemma decodes_iterate {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (x : List Bool) (t : ℕ) :
    Decodes inpA ((stepTok inpA)^[t] (initTok M x))
      ((machineStutter M)^[t] (initList M ((bitEncode x).map inpA.invFun))) := by
  induction t with
  | zero => simpa using decodes_init inpA x
  | succ t ih =>
      simpa [Function.iterate_succ_apply'] using decodes_step inpA ih

lemma stutter_halt {M : FinTM2} {c : M.Cfg} (h : c.l = none) : machineStutter M c = c := by
  rw [machineStutter, step_none h]
  rfl

lemma stutter_iter_halt {M : FinTM2} {c : M.Cfg} (k : ℕ) (h : c.l = none) :
    (machineStutter M)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, stutter_halt h]

lemma bind_stutter {M : FinTM2} (s : ℕ) (c0 c : M.Cfg)
    (h : (flip Option.bind M.step)^[s] c0 = some c) :
    (machineStutter M)^[s] c0 = c := by
  induction s generalizing c with
  | zero =>
      simpa using h
  | succ s ih =>
      rw [Function.iterate_succ_apply'] at h
      set mid := (flip Option.bind M.step)^[s] c0
      rw [show flip Option.bind M.step mid = Option.bind mid M.step from rfl] at h
      cases hmid : mid with
      | none =>
          rw [hmid] at h
          simp [Option.bind] at h
      | some c1 =>
          rw [hmid] at h
          simp only [Option.bind] at h
          have hc1 := ih c1 (by simpa [mid] using hmid)
          rw [Function.iterate_succ_apply', hc1, machineStutter, h]
          rfl

lemma stutter_pad {M : FinTM2} {s k : ℕ} {c0 c : M.Cfg}
    (h : (machineStutter M)^[s] c0 = c) (hc : c.l = none) :
    (machineStutter M)^[s + k] c0 = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h]
  exact stutter_iter_halt k hc

lemma decode_at_zero {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) {k : M.K}
    {toks : List (Tok M)} {real : List (M.Γ k)} {g : M.Γ k}
    (h : decodeList inpA k toks = some real) (h0 : real[0]? = some g) :
    ∃ t, toks[0]? = some t ∧ decode inpA k t = some g := by
  cases toks with
  | nil =>
      simp [decodeList] at h
      simp [h] at h0
  | cons t ts =>
      rcases decodeList_cons_inv inpA h with ⟨g', rest, hg, -, hr⟩
      subst hr
      refine ⟨t, rfl, ?_⟩
      simpa [List.getElem?_cons_zero, hg] using h0

def outBit {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool) :
    Option (Tok M) → Bool
  | none => false
  | some t => match decode inpA M.k₁ t with
      | none => false
      | some g => outA g

lemma rollout_represents {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) {n cap T : ℕ}
    (hcap : 3 * n + pushAlongMax M * T ≤ cap) (inp : Fin n → Bool) (t : ℕ) (ht : t ≤ T) :
    let c := (stepTok inpA)^[t] (initTok M (List.ofFn inp))
    BoolRails inp (rollout inpA n cap t).1 ∧
      ConfigWires.Represents inp (rollout inpA n cap t).1 (rollout inpA n cap t).2
        c.label c.state c.stk := by
  induction t with
  | zero =>
      simpa [rollout, initTok] using And.intro (rails_init inp) (init_represents (M := M) inp)
  | succ t ih =>
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have ih' := ih ht'
      have hlen : ∀ k,
          (((stepTok inpA)^[t] (initTok M (List.ofFn inp))).stk k).length +
            pushAlongMax M ≤ cap := by
        intro k
        have hgrow := iterTok_len inpA (List.ofFn inp) t k
        have h3 : (initToks M (List.ofFn inp) k).length ≤ 3 * n := by
          simpa [List.length_ofFn] using initToks_length M (List.ofFn inp) k
        have h1 :
            (((stepTok inpA)^[t] (initTok M (List.ofFn inp))).stk k).length ≤
              3 * n + pushAlongMax M * t :=
          le_trans hgrow (Nat.add_le_add_right h3 _)
        have h2 :
            (((stepTok inpA)^[t] (initTok M (List.ofFn inp))).stk k).length +
                pushAlongMax M ≤
              3 * n + pushAlongMax M * t + pushAlongMax M :=
          Nat.add_le_add_right h1 _
        have hmul :
            3 * n + pushAlongMax M * t + pushAlongMax M =
              3 * n + pushAlongMax M * (t + 1) := by
          rw [Nat.mul_succ, Nat.add_assoc]
        have hT : 3 * n + pushAlongMax M * (t + 1) ≤ 3 * n + pushAlongMax M * T :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
        exact le_trans (le_trans (by simpa [hmul] using h2) hT) hcap
      have hstep := step_represents inp inpA (rollout inpA n cap t).1 (rollout inpA n cap t).2
        ((stepTok inpA)^[t] (initTok M (List.ofFn inp))).label
        ((stepTok inpA)^[t] (initTok M (List.ofFn inp))).state
        ((stepTok inpA)^[t] (initTok M (List.ofFn inp))).stk ih'.1 ih'.2 hlen
      simpa [rollout, Function.iterate_succ_apply', stepTok] using hstep

lemma outBit_of_decode {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (outA : M.Γ M.k₁ ≃ Bool)
    {t : Tok M} {g : M.Γ M.k₁} (h : decode inpA M.k₁ t = some g) :
    outBit inpA outA (some t) = outA g := by
  simp [outBit, h]

/-- Polynomial-size circuit families. The input of length `n` is the bit list itself. -/
def InPPoly (L : List Bool → Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n : ℕ, ∃ gs : List Gate, ∃ out : ℕ,
    out < gs.length ∧
    gs.length ≤ q.eval n ∧
    ∀ inp : Fin n → Bool, evalAt inp gs out = L (List.ofFn inp)

/-- Every polynomial-time language has polynomial-size circuits. -/
theorem P_subset_InPPoly : P ⊆ { L | InPPoly L } := by
  intro L hL
  change IsPolyTime L at hL
  unfold IsPolyTime IsPolyTimeWithEncoding at hL
  obtain ⟨H⟩ := hL
  obtain ⟨q, hq⟩ := circuit_size_bound H.tm H.time H.inputAlphabet
  let extra : ℕ := Fintype.card (Option (Tok H.tm)) + 1
  refine ⟨q + Polynomial.C extra, ?_⟩
  intro n
  let T : ℕ := H.time.eval (3 * n)
  let cap : ℕ := 3 * n + pushAlongMax H.tm * T + 1
  let ran := rollout H.inputAlphabet n cap T
  have h0 : 0 < cap := by
    dsimp [cap]
    exact Nat.succ_pos _
  let i0 : Fin cap := ⟨0, h0⟩
  let cell : Option (Tok H.tm) → ℕ := ran.2.cell H.tm.k₁ i0
  let look := lookupOne ran.1 cell (outBit H.inputAlphabet H.outputAlphabet)
  refine ⟨look.1, look.2,
    lookupOne_wire_lt ran.1 cell (outBit H.inputAlphabet H.outputAlphabet), ?_, ?_⟩
  · have hroll : ran.1.length ≤ q.eval n := by
      simpa [ran, T, cap] using hq n
    have hlook := lookupOne_length_le ran.1 cell (outBit H.inputAlphabet H.outputAlphabet)
    calc
      look.1.length ≤ ran.1.length + Fintype.card (Option (Tok H.tm)) + 1 := by
        simpa [look] using hlook
      _ = ran.1.length + extra := by
        simp only [extra]
        exact Nat.add_assoc _ _ _
      _ ≤ q.eval n + extra := Nat.add_le_add_right hroll _
      _ = (q + Polynomial.C extra).eval n := by simp [Polynomial.eval_add]
  · intro inp
    let x := List.ofFn inp
    let inpA := H.inputAlphabet
    let outA := H.outputAlphabet
    have hlenx : (bitEncode x).length = 3 * n := by
      simpa [x, List.length_ofFn] using bitEncode_listBool_length x
    let ev := H.outputsFun x
    have hsteps : ev.steps ≤ T := by
      change ev.steps ≤ H.time.eval (3 * n)
      rw [← hlenx]
      exact ev.steps_le_m
    let real0 := initList H.tm ((bitEncode x).map inpA.invFun)
    let haltCfg := haltList H.tm ((bitEncode (L x)).map outA.invFun)
    have hbind : (flip Option.bind H.tm.step)^[ev.steps] real0 = some haltCfg :=
      ev.evals_in_steps
    have hst := bind_stutter ev.steps real0 haltCfg hbind
    have hnone : haltCfg.l = none := by simp [haltCfg, haltList]
    have hpad := stutter_pad hst (k := T - ev.steps) hnone
    have hsum : ev.steps + (T - ev.steps) = T := Nat.add_sub_of_le hsteps
    have hfinal : (machineStutter H.tm)^[T] real0 = haltCfg := by simp [hsum] at hpad; exact hpad
    have hdec := decodes_iterate inpA x T
    have hdec' : Decodes inpA ((stepTok inpA)^[T] (initTok H.tm x)) haltCfg := by
      rw [← hfinal]
      exact hdec
    have hcapLe : 3 * n + pushAlongMax H.tm * T ≤ cap := by
      simp only [cap]
      exact Nat.le_succ _
    obtain ⟨-, hrep⟩ := rollout_represents inpA hcapLe inp T le_rfl
    have hlook := lookupOne_eval inp ran.1 cell (outBit inpA outA)
      (getElem? (((stepTok inpA)^[T] (initTok H.tm x)).stk H.tm.k₁) 0)
      (hrep.cell_oh H.tm.k₁ i0) (fun t => hrep.valid_cell H.tm.k₁ i0 t)
    have heq : evalAt inp look.1 look.2 =
        outBit inpA outA
          (getElem? (((stepTok inpA)^[T] (initTok H.tm x)).stk H.tm.k₁) 0) := by
      simpa [look, cell] using hlook
    rw [heq]
    have hstack := hdec'.2.2 H.tm.k₁
    have hk1 : haltCfg.stk H.tm.k₁ = [outA.invFun (L x)] := by
      simp [haltCfg, haltList, show bitEncode (L x) = [L x] by rfl]
    have hhead : (haltCfg.stk H.tm.k₁)[0]? = some (outA.invFun (L x)) := by
      simp [hk1]
    rcases decode_at_zero inpA hstack hhead with ⟨tok, htok, hdecT⟩
    rw [htok, outBit_of_decode inpA outA hdecT]
    exact outA.apply_symm_apply (L x)


/-! ## Bridge `Pin.Gate` → `CircuitGate` -/

def Gate.toCircuit : Gate → CircuitGate
  | .const b => .const b
  | .input i => .input i
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma evalOne_toCircuit {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) (g : Gate) :
    circuitEvalOne inp acc g.toCircuit = evalOne inp acc g := by
  cases g <;> rfl

lemma valuesAux_toCircuit {n : ℕ} (inp : Fin n → Bool) :
    ∀ (acc : List Bool) (gs : List Gate),
      circuitValuesAux inp acc (gs.map Gate.toCircuit) = valuesAux inp acc gs := by
  intro acc gs
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.map_cons, circuitValuesAux, valuesAux, evalOne_toCircuit]
      exact ih _

lemma evalAt_toCircuit {n : ℕ} (inp : Fin n → Bool) (gs : List Gate) (i : ℕ) :
    circuitEvalAt inp (gs.map Gate.toCircuit) i = evalAt inp gs i := by
  simp only [circuitEvalAt, circuitValues, evalAt, values, valuesAux_toCircuit]

/-- Transport of the pinned simulation onto the repository's `InPPoly`. -/
public theorem p_subset_InPPoly : ComplexityTheory.P ⊆ ComplexityTheory.InPPoly := by
  intro L hL
  rcases Pin.P_subset_InPPoly hL with ⟨q, hq⟩
  refine ⟨q, fun n => ?_⟩
  rcases hq n with ⟨gs, out, hout, hlen, heval⟩
  refine ⟨gs.map Gate.toCircuit, out, ?_, ?_, ?_⟩
  · simpa [List.length_map] using hout
  · simpa [List.length_map] using hlen
  · intro inp
    rw [evalAt_toCircuit]
    exact heval inp

/-! ## Fixed-advice pair decider compilation (for $BPP \subseteq \mathsf{P/poly}$) -/

lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) = [true, true, true, b, true, false] ++ delimit (bitEncode t) := by
  rw [bitEncode_bool_cons]
  rfl

lemma delimit_bitEncode_length (x : List Bool) :
    (delimit (bitEncode x)).length = 6 * x.length + 1 := by
  rw [length_delimit, bitEncode_listBool_length]
  omega

lemma delimit_bitEncode_at (x : List Bool) (q : ℕ) (hq : q < x.length) :
    (delimit (bitEncode x))[6 * q]? = some true ∧
    (delimit (bitEncode x))[6 * q + 1]? = some true ∧
    (delimit (bitEncode x))[6 * q + 2]? = some true ∧
    (delimit (bitEncode x))[6 * q + 3]? = some (x[q]'hq) ∧
    (delimit (bitEncode x))[6 * q + 4]? = some true ∧
    (delimit (bitEncode x))[6 * q + 5]? = some false := by
  induction x generalizing q with
  | nil => simp at hq
  | cons b t ih =>
      rw [delimit_bitEncode_cons]
      cases q with
      | zero => simp
      | succ q =>
          have hq' : q < t.length := by simpa using hq
          rcases ih q hq' with ⟨h0, h1, h2, h3, h4, h5⟩
          have hlen : ([true, true, true, b, true, false] : List Bool).length = 6 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · have e : 6 * (q + 1) = 6 + 6 * q := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h0
          · have e : 6 * (q + 1) + 1 = 6 + (6 * q + 1) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h1
          · have e : 6 * (q + 1) + 2 = 6 + (6 * q + 2) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h2
          · have e : 6 * (q + 1) + 3 = 6 + (6 * q + 3) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen, List.getElem_cons_succ] using h3
          · have e : 6 * (q + 1) + 4 = 6 + (6 * q + 4) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h4
          · have e : 6 * (q + 1) + 5 = 6 + (6 * q + 5) := by omega
            rw [e, List.getElem?_append_right (by simp [hlen])]
            simpa [hlen] using h5

lemma delimit_bitEncode_end (x : List Bool) :
    (delimit (bitEncode x))[6 * x.length]? = some false := by
  induction x with
  | nil => rfl
  | cons b t ih =>
      rw [delimit_bitEncode_cons]
      have hlen : ([true, true, true, b, true, false] : List Bool).length = 6 := rfl
      have e : 6 * (b :: t).length = 6 + 6 * t.length := by simp; omega
      rw [e, List.getElem?_append_right (by simp [hlen])]
      simpa [hlen] using ih

def initCellWirePair {M : FinTM2} (n m : ℕ) (r : Fin m → Bool)
    (k : M.K) (i : ℕ) (t : Option (Tok M)) : ℕ :=
  if k = M.k₀ then
    if _h1 : i < 6 * n then
      if i % 6 = 3 then
        if t = some (Tok.input true) then bitW (i / 6)
        else if t = some (Tok.input false) then notBitW (i / 6)
        else falseW
      else if i % 6 = 5 then
        if t = some (Tok.input false) then trueW else falseW
      else
        if t = some (Tok.input true) then trueW else falseW
    else if _h2 : i = 6 * n then
      if t = some (Tok.input false) then trueW else falseW
    else if _htail : i < 6 * n + 1 + 3 * m then
      let j := i - (6 * n + 1)
      if j % 3 = 0 then
        if t = some (Tok.input true) then trueW else falseW
      else if j % 3 = 1 then
        if t = some (Tok.input (r ⟨j / 3, by omega⟩)) then trueW else falseW
      else
        if t = some (Tok.input false) then trueW else falseW
    else
      if t = none then trueW else falseW
  else
    if t = none then trueW else falseW

lemma initCellWirePair_lt {M : FinTM2} (n m : ℕ) (r : Fin m → Bool)
    (k : M.K) (i : ℕ) (t : Option (Tok M)) :
    initCellWirePair n m r k i t < (initGates n).length := by
  have hlen : (initGates n).length = 2 * n + 2 := initGates_length n
  unfold initCellWirePair
  dsimp only
  split_ifs <;> simp only [trueW, falseW, bitW, notBitW, hlen] <;> omega

def initToksRaw (M : FinTM2) (w : List Bool) (k : M.K) : List (Tok M) :=
  if k = M.k₀ then w.map Tok.input else []

def initTokRaw (M : FinTM2) (w : List Bool) : TokCfg M where
  label := some M.main
  state := M.initialState
  stk := initToksRaw M w

lemma initToksRaw_getElem? (M : FinTM2) (w : List Bool) (k : M.K) (i : ℕ) :
    getElem? (initToksRaw M w k) i =
      if k = M.k₀ then Option.map Tok.input (getElem? w i) else none := by
  simp only [initToksRaw]
  by_cases hk : k = M.k₀
  · simp [hk, List.getElem?_map]
  · simp [hk]

lemma initToksRaw_length (M : FinTM2) (w : List Bool) (k : M.K) :
    (initToksRaw M w k).length ≤ w.length := by
  simp only [initToksRaw]
  split_ifs <;> simp

lemma iterTokRaw_len {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (w : List Bool) (t : ℕ) (k : M.K) :
    (((stepTok inpA)^[t] (initTokRaw M w)).stk k).length ≤
      (initToksRaw M w k).length + pushAlongMax M * t := by
  induction t with
  | zero => simp [initTokRaw]
  | succ t ih =>
      have hstep := stepTok_len inpA ((stepTok inpA)^[t] (initTokRaw M w)) k
      simp only [Function.iterate_succ_apply'] at hstep ⊢
      have h := le_trans hstep (Nat.add_le_add_right ih _)
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using h

lemma decodes_initRaw {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (w : List Bool) :
    Decodes inpA (initTokRaw M w) (initList M (w.map inpA.invFun)) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k
  by_cases hk : k = M.k₀
  · subst hk
    simp [initTokRaw, initToksRaw, initList, decodeList_inputs]
  · simp [initTokRaw, initToksRaw, initList, decodeList, hk]

lemma decodes_iterateRaw {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (w : List Bool) (t : ℕ) :
    Decodes inpA ((stepTok inpA)^[t] (initTokRaw M w))
      ((machineStutter M)^[t] (initList M (w.map inpA.invFun))) := by
  induction t with
  | zero => simpa using decodes_initRaw inpA w
  | succ t ih =>
      simpa [Function.iterate_succ_apply'] using decodes_step inpA ih

lemma initCellWirePair_oh {M : FinTM2} {n m : ℕ} (inp : Fin n → Bool) (r : Fin m → Bool)
    (k : M.K) (i : ℕ) :
    OneHotAt inp (initGates n) (initCellWirePair n m r k i)
      (getElem? (initToksRaw M (bitEncode (List.ofFn inp, List.ofFn r)) k) i) := by
  intro t
  rw [initToksRaw_getElem?]
  have hpairEnc : bitEncode (List.ofFn inp, List.ofFn r) =
      delimit (bitEncode (List.ofFn inp)) ++ bitEncode (List.ofFn r) := rfl
  have hdLen : (delimit (bitEncode (List.ofFn inp))).length = 6 * n + 1 := by
    rw [delimit_bitEncode_length, List.length_ofFn]
  have hrLen : (bitEncode (List.ofFn r)).length = 3 * m := by
    rw [bitEncode_listBool_length, List.length_ofFn]
  by_cases hk : k = M.k₀
  · rw [if_pos hk]
    unfold initCellWirePair
    rw [if_pos hk]
    by_cases h1 : i < 6 * n
    · rw [dif_pos h1]
      have hq : i / 6 < (List.ofFn inp).length := by rw [List.length_ofFn]; omega
      have hat := delimit_bitEncode_at (List.ofFn inp) (i / 6) hq
      have hget : (List.ofFn inp)[i / 6]'hq = inp ⟨i / 6, by omega⟩ := by
        simp [List.getElem_ofFn]
      have happ : getElem? (bitEncode (List.ofFn inp, List.ofFn r)) i =
          (delimit (bitEncode (List.ofFn inp)))[i]? := by
        rw [hpairEnc, List.getElem?_append_left (by omega)]
      rw [happ]
      by_cases hm3 : i % 6 = 3
      · rw [if_pos hm3]
        have henc : (delimit (bitEncode (List.ofFn inp)))[i]? = some (inp ⟨i / 6, by omega⟩) := by
          have hiEq : i = 6 * (i / 6) + 3 := by omega
          conv_lhs => rw [hiEq]
          rw [hat.2.2.2.1, hget]
        rw [henc, Option.map_some]
        have hbitv := eval_init_bit inp (le_refl n) ⟨i / 6, by omega⟩
        have hnot := eval_init_not inp (le_refl n) ⟨i / 6, by omega⟩
        cases hb : inp ⟨i / 6, by omega⟩
        · by_cases ht : t = some (Tok.input true)
          · rw [if_pos ht, hbitv, hb, ht]; simp
          · by_cases hf : t = some (Tok.input false)
            · rw [if_neg ht, if_pos hf, hnot, hb, hf]; simp
            · rw [if_neg ht, if_neg hf, eval_init_false]; simp [hf]
        · by_cases ht : t = some (Tok.input true)
          · rw [if_pos ht, hbitv, hb, ht]; simp
          · by_cases hf : t = some (Tok.input false)
            · rw [if_neg ht, if_pos hf, hnot, hb, hf]; simp
            · rw [if_neg ht, if_neg hf, eval_init_false]; simp [ht]
      · rw [if_neg hm3]
        by_cases hm5 : i % 6 = 5
        · rw [if_pos hm5]
          have hiEq : i = 6 * (i / 6) + 5 := by omega
          rw [hiEq, hat.2.2.2.2.2, Option.map_some]
          exact flag_eval inp (some (Tok.input false)) t
        · rw [if_neg hm5]
          have henc : (delimit (bitEncode (List.ofFn inp)))[i]? = some true := by
            have hrem : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 4 := by omega
            rcases hrem with r0 | r1 | r2 | r4
            · rw [show i = 6 * (i / 6) by omega]; exact hat.1
            · rw [show i = 6 * (i / 6) + 1 by omega]; exact hat.2.1
            · rw [show i = 6 * (i / 6) + 2 by omega]; exact hat.2.2.1
            · rw [show i = 6 * (i / 6) + 4 by omega]; exact hat.2.2.2.2.1
          rw [henc, Option.map_some]
          exact flag_eval inp (some (Tok.input true)) t
    · rw [dif_neg h1]
      by_cases h2 : i = 6 * n
      · rw [dif_pos h2]
        have henc : getElem? (bitEncode (List.ofFn inp, List.ofFn r)) i = some false := by
          rw [hpairEnc, List.getElem?_append_left (by omega), h2]
          simpa [List.length_ofFn] using delimit_bitEncode_end (List.ofFn inp)
        rw [henc, Option.map_some]
        exact flag_eval inp (some (Tok.input false)) t
      · rw [dif_neg h2]
        by_cases h3 : i < 6 * n + 1 + 3 * m
        · rw [dif_pos h3]
          dsimp only
          set j := i - (6 * n + 1)
          have hj_lt : j < 3 * m := by omega
          have hq : j / 3 < (List.ofFn r).length := by rw [List.length_ofFn]; omega
          have hat := bitEncode_at (List.ofFn r) (j / 3) hq
          have hget : (List.ofFn r)[j / 3]'hq = r ⟨j / 3, by omega⟩ := by
            simp [List.getElem_ofFn]
          have happ : getElem? (bitEncode (List.ofFn inp, List.ofFn r)) i =
              (bitEncode (List.ofFn r))[j]? := by
            rw [hpairEnc, List.getElem?_append_right (by omega), hdLen]
          rw [happ]
          by_cases hm0 : j % 3 = 0
          · rw [if_pos hm0]
            rw [show j = 3 * (j / 3) by omega, hat.1, Option.map_some]
            exact flag_eval inp (some (Tok.input true)) t
          · rw [if_neg hm0]
            by_cases hm1 : j % 3 = 1
            · rw [if_pos hm1]
              have henc : (bitEncode (List.ofFn r))[j]? = some (r ⟨j / 3, by omega⟩) := by
                have hjEq : j = 3 * (j / 3) + 1 := by omega
                conv_lhs => rw [hjEq]
                rw [hat.2.1, hget]
              rw [henc, Option.map_some]
              exact flag_eval inp (some (Tok.input (r ⟨j / 3, by omega⟩))) t
            · rw [if_neg hm1]
              have henc : (bitEncode (List.ofFn r))[j]? = some false := by
                rw [show j = 3 * (j / 3) + 2 by omega]; exact hat.2.2
              rw [henc, Option.map_some]
              exact flag_eval inp (some (Tok.input false)) t
        · rw [dif_neg h3]
          have hnone : getElem? (bitEncode (List.ofFn inp, List.ofFn r)) i = none := by
            rw [List.getElem?_eq_none_iff, hpairEnc, List.length_append, hdLen, hrLen]
            omega
          rw [hnone, Option.map_none]
          exact flag_eval inp none t
  · rw [if_neg hk]
    unfold initCellWirePair
    rw [if_neg hk]
    exact flag_eval inp none t

def initWiresPair (M : FinTM2) (n m : ℕ) (r : Fin m → Bool) (cap : ℕ) : ConfigWires M cap :=
  initHeadWires M cap fun k i t => initCellWirePair n m r k i.val t

theorem initPair_represents {M : FinTM2} {n m cap : ℕ} (inp : Fin n → Bool) (r : Fin m → Bool) :
    ConfigWires.Represents inp (initGates n) (initWiresPair M n m r cap)
      (some M.main) M.initialState (initToksRaw M (bitEncode (List.ofFn inp, List.ofFn r))) where
  valid_label x := by
    simp only [initWiresPair, initHeadWires, initLabelWire]
    by_cases hx : x = some M.main
    · simp [hx, trueW, initGates_length]
    · simp [hx, falseW, initGates_length]
  valid_state s := by
    simp only [initWiresPair, initHeadWires, initStateWire]
    by_cases hs : s = M.initialState
    · simp [hs, trueW, initGates_length]
    · simp [hs, falseW, initGates_length]
  valid_cell k i t := by
    simp only [initWiresPair, initHeadWires]
    exact initCellWirePair_lt n m r k i.val t
  label_oh := by
    simpa [initWiresPair, initHeadWires] using initLabel_oh (M := M) inp
  state_oh := by
    simpa [initWiresPair, initHeadWires] using initState_oh (M := M) inp
  cell_oh k i := by
    simpa [initWiresPair, initHeadWires] using initCellWirePair_oh (M := M) inp r k i.val

def rolloutPair {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (n m : ℕ) (r : Fin m → Bool) (cap : ℕ) :
    ℕ → List Gate × ConfigWires M cap
  | 0 => (initGates n, initWiresPair M n m r cap)
  | t + 1 =>
      let prev := rolloutPair inpA n m r cap t
      stepCircuit inpA cap prev.1 prev.2

lemma rolloutPair_length_le {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) (n m : ℕ)
    (r : Fin m → Bool) (cap t : ℕ) :
    (rolloutPair inpA n m r cap t).1.length ≤ (initGates n).length + t * stepGateBound M cap := by
  induction t with
  | zero => simp [rolloutPair]
  | succ t ih =>
      simp only [rolloutPair]
      have hstep :=
        stepCircuit_length_le inpA cap (rolloutPair inpA n m r cap t).1
          (rolloutPair inpA n m r cap t).2
      refine le_trans hstep (le_trans (Nat.add_le_add_right ih _) ?_)
      rw [Nat.succ_mul, Nat.add_assoc]

lemma rolloutPair_represents {M : FinTM2} (inpA : M.Γ M.k₀ ≃ Bool) {n m cap T : ℕ}
    (hcap : 6 * n + 1 + 3 * m + pushAlongMax M * T ≤ cap)
    (inp : Fin n → Bool) (r : Fin m → Bool) (t : ℕ) (ht : t ≤ T) :
    let w := bitEncode (List.ofFn inp, List.ofFn r)
    let c := (stepTok inpA)^[t] (initTokRaw M w)
    BoolRails inp (rolloutPair inpA n m r cap t).1 ∧
      ConfigWires.Represents inp (rolloutPair inpA n m r cap t).1 (rolloutPair inpA n m r cap t).2
        c.label c.state c.stk := by
  induction t with
  | zero =>
      simpa [rolloutPair, initTokRaw] using
        And.intro (rails_init inp) (initPair_represents (M := M) inp r)
  | succ t ih =>
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have ih' := ih ht'
      set w := bitEncode (List.ofFn inp, List.ofFn r)
      have hwLen : w.length = 6 * n + 1 + 3 * m := by
        change (delimit (bitEncode (List.ofFn inp)) ++ bitEncode (List.ofFn r)).length = _
        rw [List.length_append, delimit_bitEncode_length, bitEncode_listBool_length,
          List.length_ofFn, List.length_ofFn]
      have hlen : ∀ k,
          (((stepTok inpA)^[t] (initTokRaw M w)).stk k).length + pushAlongMax M ≤ cap := by
        intro k
        have hgrow := iterTokRaw_len inpA w t k
        have hinit : (initToksRaw M w k).length ≤ 6 * n + 1 + 3 * m := by
          rw [← hwLen]; exact initToksRaw_length M w k
        have hT : 6 * n + 1 + 3 * m + pushAlongMax M * (t + 1) ≤
            6 * n + 1 + 3 * m + pushAlongMax M * T :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
        have hmul : pushAlongMax M * t + pushAlongMax M = pushAlongMax M * (t + 1) := by
          rw [Nat.mul_succ]
        omega
      have hstep := step_represents inp inpA (rolloutPair inpA n m r cap t).1
        (rolloutPair inpA n m r cap t).2
        ((stepTok inpA)^[t] (initTokRaw M w)).label
        ((stepTok inpA)^[t] (initTokRaw M w)).state
        ((stepTok inpA)^[t] (initTokRaw M w)).stk ih'.1 ih'.2 hlen
      simpa [rolloutPair, Function.iterate_succ_apply', stepTok] using hstep

/-- Compile a polynomial-time two-argument decider `R(x, r)` with fixed advice
`r : Fin (p.eval n) → Bool` into a polynomial-size `CircuitGate` family whose size bound is
independent of `r`. -/
public theorem p_pair_fixed_advice {R : (List Bool × List Bool) → Bool}
    (hR : IsPolyTime R) (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ (n : ℕ) (r : Fin (p.eval n) → Bool),
      ∃ gs : List CircuitGate, ∃ out : ℕ,
        out < gs.length ∧
        gs.length ≤ q.eval n ∧
        ∀ inp : Fin n → Bool,
          circuitEvalAt inp gs out = R (List.ofFn inp, List.ofFn r) := by
  unfold IsPolyTime IsPolyTimeWithEncoding at hR
  obtain ⟨H⟩ := hR
  let inpLenPoly : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p
  let tPoly : Polynomial ℕ := H.time.comp inpLenPoly
  let capPoly : Polynomial ℕ :=
    inpLenPoly + Polynomial.C (pushAlongMax H.tm) * tPoly + Polynomial.C 1
  let coeff : ℕ := stepCoeff H.tm
  let extra : ℕ := Fintype.card (Option (Tok H.tm)) + 1
  let q : Polynomial ℕ :=
    Polynomial.C coeff * tPoly * (capPoly + 1) + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 2 + Polynomial.C extra
  refine ⟨q, fun n r => ?_⟩
  let m : ℕ := p.eval n
  let L0 : ℕ := 6 * n + 1 + 3 * m
  let T : ℕ := H.time.eval L0
  let cap : ℕ := L0 + pushAlongMax H.tm * T + 1
  let ran := rolloutPair H.inputAlphabet n m r cap T
  have h0 : 0 < cap := Nat.succ_pos _
  let i0 : Fin cap := ⟨0, h0⟩
  let cell : Option (Tok H.tm) → ℕ := ran.2.cell H.tm.k₁ i0
  let look := lookupOne ran.1 cell (outBit H.inputAlphabet H.outputAlphabet)
  refine ⟨look.1.map Gate.toCircuit, look.2, ?_, ?_, ?_⟩
  · simpa [List.length_map] using
      lookupOne_wire_lt ran.1 cell (outBit H.inputAlphabet H.outputAlphabet)
  · rw [List.length_map]
    have hL0 : inpLenPoly.eval n = L0 := by
      simp [inpLenPoly, L0, m]
    have hT : tPoly.eval n = T := by
      simp [tPoly, T, Polynomial.eval_comp, hL0]
    have hcap : capPoly.eval n = cap := by
      simp [capPoly, cap, hL0, hT]
    have hroll : ran.1.length ≤ coeff * T * (cap + 1) + (2 * n + 2) := by
      have hr := rolloutPair_length_le H.inputAlphabet n m r cap T
      have hstep : stepGateBound H.tm cap ≤ coeff * (cap + 1) := stepGateBound_le H.tm cap
      have hmul : T * stepGateBound H.tm cap ≤ coeff * T * (cap + 1) := by
        have := Nat.mul_le_mul_left T hstep
        simpa [Nat.mul_assoc, Nat.mul_left_comm] using this
      have hinit : (initGates n).length = 2 * n + 2 := initGates_length n
      calc ran.1.length
          ≤ (initGates n).length + T * stepGateBound H.tm cap := hr
        _ ≤ coeff * T * (cap + 1) + (2 * n + 2) := by rw [hinit]; omega
    have hlook := lookupOne_length_le ran.1 cell (outBit H.inputAlphabet H.outputAlphabet)
    have hqEval : q.eval n = coeff * T * (cap + 1) + 2 * n + 2 + extra := by
      simp [q, hT, hcap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hqEval]
    change look.1.length ≤ _
    dsimp only [look, extra] at hlook ⊢
    omega
  · intro inp
    rw [evalAt_toCircuit]
    let x := List.ofFn inp
    let rv := List.ofFn r
    let w := bitEncode (x, rv)
    let inpA := H.inputAlphabet
    let outA := H.outputAlphabet
    have hwLen : w.length = L0 := by
      change (delimit (bitEncode x) ++ bitEncode rv).length = 6 * n + 1 + 3 * m
      rw [List.length_append, delimit_bitEncode_length, bitEncode_listBool_length]
      simp [x, rv, m]
    let ev := H.outputsFun (x, rv)
    have hsteps : ev.steps ≤ T := by
      change ev.steps ≤ H.time.eval L0
      rw [← hwLen]
      exact ev.steps_le_m
    let real0 := initList H.tm (w.map inpA.invFun)
    let haltCfg := haltList H.tm ((bitEncode (R (x, rv))).map outA.invFun)
    have hbind : (flip Option.bind H.tm.step)^[ev.steps] real0 = some haltCfg :=
      ev.evals_in_steps
    have hst := bind_stutter ev.steps real0 haltCfg hbind
    have hnone : haltCfg.l = none := by simp [haltCfg, haltList]
    have hpad := stutter_pad hst (k := T - ev.steps) hnone
    have hsum : ev.steps + (T - ev.steps) = T := Nat.add_sub_of_le hsteps
    have hfinal : (machineStutter H.tm)^[T] real0 = haltCfg := by simp [hsum] at hpad; exact hpad
    have hdec := decodes_iterateRaw inpA w T
    have hdec' : Decodes inpA ((stepTok inpA)^[T] (initTokRaw H.tm w)) haltCfg := by
      rw [← hfinal]
      exact hdec
    have hcapLe : 6 * n + 1 + 3 * m + pushAlongMax H.tm * T ≤ cap := by
      simp only [cap, L0]
      exact Nat.le_succ _
    obtain ⟨-, hrep⟩ := rolloutPair_represents inpA hcapLe inp r T le_rfl
    have hlook := lookupOne_eval inp ran.1 cell (outBit inpA outA)
      (getElem? (((stepTok inpA)^[T] (initTokRaw H.tm w)).stk H.tm.k₁) 0)
      (hrep.cell_oh H.tm.k₁ i0) (fun t => hrep.valid_cell H.tm.k₁ i0 t)
    have heq : evalAt inp look.1 look.2 =
        outBit inpA outA
          (getElem? (((stepTok inpA)^[T] (initTokRaw H.tm w)).stk H.tm.k₁) 0) := by
      simpa [look, cell] using hlook
    rw [heq]
    have hstack := hdec'.2.2 H.tm.k₁
    have hk1 : haltCfg.stk H.tm.k₁ = [outA.invFun (R (x, rv))] := by
      simp [haltCfg, haltList, show bitEncode (R (x, rv)) = [R (x, rv)] by rfl]
    have hhead : (haltCfg.stk H.tm.k₁)[0]? = some (outA.invFun (R (x, rv))) := by
      simp [hk1]
    rcases decode_at_zero inpA hstack hhead with ⟨tok, htok, hdecT⟩
    rw [htok, outBit_of_decode inpA outA hdecT]
    exact outA.apply_symm_apply (R (x, rv))

end Pin
