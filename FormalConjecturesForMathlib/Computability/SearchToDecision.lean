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

public import FormalConjecturesForMathlib.Computability.TM2Subroutine
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Search-to-Decision Reduction (`P = NP` Implies Worst-Case Inversion of Poly-Time Functions)

This file proves the classical search-to-decision / worst-case one-way-function inversion theorem
for `Turing.TM2ComputableInPolyTime` and `ComplexityTheory.NP` / `ComplexityTheory.IsPolyTime`
(Arora–Barak §2.6; Goldreich Vol. 1):

If every language in `NP` is in `P` (`∀ L : DecisionProblem, L ∈ NP → IsPolyTime L`), then for
every polynomial-time computable function `f : List Bool → List Bool`
(`Nonempty (TM2ComputableInPolyTime id id f)`), there exists a polynomial-time inverter
`invert : ℕ × List Bool × List Bool → List Bool` (with unary preimage length `n` in `r4Enc`) such
that `f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x)` for all `n : ℕ` and
`x : Fin n → Bool`.

## Proof architecture

1. **Prefix-extension language (`prefixLang`)**:
   Encode a query `(n, y, pref)` as `encodeQuery n y pref := replicate n true ++ [false] ++ delimit y ++ pref`,
   and define `prefixLang f q := ∃ w, w.length ≤ q.length ∧ verifR f (q, w)`.
2. **Transcoding `FinTM2`s**:
   - `decodePairTM`: strips `BitstringEncoding` on `List Bool × List Bool` to
     `encPair (q, w) = q.map some ++ [none] ++ w.map some`.
   - `encodeListBoolTM`: expands raw `List Bool` into `BitstringEncoding.bitEncode`.
   - `r4EncToQueryTM`: converts `r4Enc (n, y, pref)` directly into `encodeQuery n y pref`.
3. **Polynomial-time verifier (`prefixLang_mem_NP`)**:
   Embeds the black-box machine `hf.tm` for `f` via `FinTM2.evalsToInTime_embed` inside
   `verifRawTM`, then composes with `decodePairTM` via `TM2ComputableInPolyTime.comp`.
4. **Adaptive prefix-search inverter (`search_to_decision_r4_h2`)**:
   Composes `r4EncToQueryTM`, `encodeListBoolTM`, and the polynomial-time decider for
   `prefixLang f` into a single oracle machine `oracleTM`, then embeds `oracleTM.tm` inside an
   `n`-round adaptive loop that recovers `w` one bit at a time via `FinTM2.evalsToInTime_embed`.
-/

@[expose] public section

open BitstringEncoding Computability StateTransition Turing

namespace ComplexityTheory

section QueryEncoding

/-- The unary-length triple encoding `ℕ × List Bool × List Bool → List (Option Bool)` used in
search-to-decision inversion. -/
def r4Enc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

/-- Delimited pair encoding `List Bool × List Bool → List (Option Bool)` separated by `none`. -/
def encPair (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ [none] ++ p.2.map some

/-- Self-delimiting bitstring encoding of a prefix-extension query `(n, y, pref)`. -/
def encodeQuery (n : ℕ) (y pref : List Bool) : List Bool :=
  List.replicate n true ++ [false] ++ delimit y ++ pref

/-- Parse a unary prefix `true^n ++ [false]` from a bitstring. -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- Decode a prefix-extension query `(n, y, pref)` from a bitstring. -/
def decodeQuery (q : List Bool) : Option (ℕ × List Bool × List Bool) :=
  (parseUnary q).bind fun p =>
    (undelimit p.2).map fun r => (p.1, r.1, r.2)

lemma parseUnary_replicate (n : ℕ) (rest : List Bool) :
    parseUnary (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, parseUnary, ih]

lemma parseUnary_fst_le_length {q : List Bool} {n : ℕ} {rest : List Bool}
    (h : parseUnary q = some (n, rest)) : n ≤ q.length := by
  induction q generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b q ih =>
      cases b with
      | false =>
          simp [parseUnary] at h
          rcases h with ⟨rfl, _⟩
          omega
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hEq⟩
          injection hEq with h1 _
          have := ih hm
          simp only [List.length_cons]
          omega

lemma decodeQuery_encodeQuery (n : ℕ) (y pref : List Bool) :
    decodeQuery (encodeQuery n y pref) = some (n, y, pref) := by
  unfold decodeQuery encodeQuery
  have h1 : List.replicate n true ++ [false] ++ delimit y ++ pref =
      List.replicate n true ++ false :: (delimit y ++ pref) := by
    simp [List.append_assoc]
  rw [h1, parseUnary_replicate]
  simp [undelimit_delimit]

lemma length_encodeQuery (n : ℕ) (y pref : List Bool) :
    (encodeQuery n y pref).length = n + 2 * y.length + pref.length + 2 := by
  simp only [encodeQuery, List.length_append, List.length_replicate, List.length_singleton,
    length_delimit]
  omega

/-- The NP verifier relation for the prefix-extension language of `f`. -/
def verifR (f : List Bool → List Bool) (p : List Bool × List Bool) : Bool :=
  match decodeQuery p.1 with
  | none => false
  | some (n, y, pref) =>
      decide (p.2.length = n) && decide (pref <+: p.2) && decide (f p.2 = y)

/-- The prefix-extension decision problem associated with `f`. -/
noncomputable def prefixLang (f : List Bool → List Bool) : DecisionProblem :=
  fun q => by
    classical
    exact decide (∃ w : List Bool, w.length ≤ q.length ∧ verifR f (q, w) = true)

lemma prefixLang_iff (f : List Bool → List Bool) (q : List Bool) :
    prefixLang f q = true ↔ ∃ w : List Bool, w.length ≤ q.length ∧ verifR f (q, w) = true := by
  classical
  simp [prefixLang]

lemma prefixLang_encodeQuery_iff (f : List Bool → List Bool) (n : ℕ) (y pref : List Bool) :
    prefixLang f (encodeQuery n y pref) = true ↔
      ∃ w : List Bool, w.length = n ∧ pref <+: w ∧ f w = y := by
  rw [prefixLang_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    simp only [verifR, decodeQuery_encodeQuery, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨w, hw.1.1, hw.1.2, hw.2⟩
  · rintro ⟨w, hlen, hpref, hfw⟩
    refine ⟨w, ?_, ?_⟩
    · rw [length_encodeQuery]; omega
    · simp [verifR, decodeQuery_encodeQuery, hlen, hpref, hfw]

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

lemma length_bitEncode_listBool (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [bitEncode_listBool_cons]
      simp only [List.length_cons, ih]
      omega

lemma bitEncode_pair_eq (q w : List Bool) :
    bitEncode (q, w) = delimit (bitEncode q) ++ bitEncode w := rfl

lemma length_bitEncode_pair (q w : List Bool) :
    (bitEncode (q, w)).length = 6 * q.length + 3 * w.length + 1 := by
  rw [bitEncode_pair_eq, List.length_append, length_delimit, length_bitEncode_listBool,
    length_bitEncode_listBool]
  omega

end QueryEncoding

section Transcoders

/-! ### Helper `FinTM2` Transcoders -/

private lemma update_mkStk_inl {K_H : Type} [DecidableEq K_H] {Γ_H : K_H → Type} {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : K_H) (l : List (Γ_H k)) :
    Function.update (mkStk S_H S_M) (Sum.inl k) l =
      mkStk (Function.update S_H k l) S_M := by
  funext x
  cases x with
  | inl k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]
  | inr k' => simp [mkStk, Function.update]

private def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h1 : EvalsToInTime f a (some b) m) (h2 : EvalsToInTime f b c n) :
    EvalsToInTime f a c (m + n) :=
  evalsToInTime_mono (h1.trans _ _ _ _ _ _ h2) (by omega)

/-! #### 1. `decodePairTM`: `bitEncode (q, w)` ↦ `encPair (q, w)` -/

private inductive DPStack | inp | scr | out deriving DecidableEq
private inductive DPLabel | readQ | readW | rev deriving DecidableEq

private instance : Fintype DPStack where
  elems := {.inp, .scr, .out}
  complete := by intro x; cases x <;> simp

private instance : Fintype DPLabel where
  elems := {.readQ, .readW, .rev}
  complete := by intro x; cases x <;> simp

private abbrev DPΓ : DPStack → Type
  | .inp => Bool
  | .scr => Option Bool
  | .out => Option Bool

private def mkDPStk (a : List Bool) (b c : List (Option Bool)) : ∀ k : DPStack, List (DPΓ k)
  | .inp => a
  | .scr => b
  | .out => c

private lemma upd_DP_inp (a a' : List Bool) (b c : List (Option Bool)) :
    Function.update (mkDPStk a b c) .inp a' = mkDPStk a' b c := by
  funext k; cases k <;> rfl

private lemma upd_DP_scr (a : List Bool) (b b' c : List (Option Bool)) :
    Function.update (mkDPStk a b c) .scr b' = mkDPStk a b' c := by
  funext k; cases k <;> rfl

private lemma upd_DP_out (a : List Bool) (b c c' : List (Option Bool)) :
    Function.update (mkDPStk a b c) .out c' = mkDPStk a b c' := by
  funext k; cases k <;> rfl

/-- Polynomial-time `FinTM2` transcoding `bitEncode (q, w)` into `encPair (q, w)`. -/
private noncomputable def decodePairTM :
    TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool) encPair id := by
  let tm2 : FinTM2 :=
    { K := DPStack
      k₀ := .inp
      k₁ := .out
      Γ := DPΓ
      Λ := DPLabel
      main := .readQ
      σ := Option (Option Bool)
      initialState := none
      m := fun l => match l with
        | .readQ =>
            .pop .inp (fun _ o => some o)
              (.branch (fun v => v == some (some true))
                (.pop .inp (fun v _ => v)
                  (.pop .inp (fun v _ => v)
                    (.pop .inp (fun _ o => some o)
                      (.pop .inp (fun v _ => v)
                        (.pop .inp (fun v _ => v)
                          (.push .scr (fun v => some ((v.getD none).getD false))
                            (.load (fun _ => none) (.goto fun _ => .readQ))))))))
                (.push .scr (fun _ => none)
                  (.load (fun _ => none) (.goto fun _ => .readW))))
        | .readW =>
            .pop .inp (fun _ o => some o)
              (.branch (fun v => (v.getD none).isSome)
                (.pop .inp (fun _ o => some o)
                  (.pop .inp (fun v _ => v)
                    (.push .scr (fun v => some ((v.getD none).getD false))
                      (.load (fun _ => none) (.goto fun _ => .readW)))))
                (.load (fun _ => none) (.goto fun _ => .rev)))
        | .rev =>
            .pop .scr (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push .out (fun v => v.getD none)
                  (.load (fun _ => none) (.goto fun _ => .rev)))
                (.load (fun _ => none) .halt)) }
  have hreadQ : ∀ (q rest : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm2.step
        ⟨some DPLabel.readQ, none, mkDPStk (delimit (bitEncode q) ++ rest) acc []⟩
        (some ⟨some DPLabel.readW, none, mkDPStk rest (none :: q.reverse.map some ++ acc) []⟩)
        (q.length + 1) := by
    intro q
    induction q with
    | nil =>
        intro rest acc
        have hstep : tm2.step ⟨some DPLabel.readQ, none, mkDPStk (delimit (bitEncode ([] : List Bool)) ++ rest) acc []⟩ =
            some ⟨some DPLabel.readW, none, mkDPStk rest (none :: acc) []⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.readQ) _ _) = _
          dsimp only [tm2, TM2.stepAux, mkDPStk, bitEncode_listBool_nil, delimit,
            List.cons_append, List.nil_append, List.head?_cons, List.tail_cons]
          congr 1
          simp only [show ((some (some false) : Option (Option Bool)) == some (some true)) = false from rfl,
            cond_false]
          congr 1
          erw [upd_DP_inp, upd_DP_scr]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b q ih =>
        intro rest acc
        have hstep : tm2.step
            ⟨some DPLabel.readQ, none, mkDPStk (delimit (bitEncode (b :: q)) ++ rest) acc []⟩ =
            some ⟨some DPLabel.readQ, none,
              mkDPStk (delimit (bitEncode q) ++ rest) (some b :: acc) []⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.readQ) _ _) = _
          have hdel : delimit (bitEncode (b :: q)) ++ rest =
              true :: true :: true :: b :: true :: false :: (delimit (bitEncode q) ++ rest) := rfl
          rw [hdel]
          dsimp only [tm2, TM2.stepAux, mkDPStk, List.head?_cons, List.tail_cons]
          simp only [beq_self_eq_true, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [upd_DP_inp, upd_DP_inp, upd_DP_inp, upd_DP_inp, upd_DP_inp, upd_DP_inp, upd_DP_scr]
          rfl
        have hrest := ih rest (some b :: acc)
        have hEq : none :: q.reverse.map some ++ some b :: acc =
            none :: (b :: q).reverse.map some ++ acc := by
          simp [List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hreadW : ∀ (w : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm2.step
        ⟨some DPLabel.readW, none, mkDPStk (bitEncode w) acc []⟩
        (some ⟨some DPLabel.rev, none, mkDPStk [] (w.reverse.map some ++ acc) []⟩)
        (w.length + 1) := by
    intro w
    induction w with
    | nil =>
        intro acc
        have hstep : tm2.step ⟨some DPLabel.readW, none, mkDPStk (bitEncode ([] : List Bool)) acc []⟩ =
            some ⟨some DPLabel.rev, none, mkDPStk [] acc []⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.readW) _ _) = _
          dsimp only [tm2, TM2.stepAux, mkDPStk, bitEncode_listBool_nil, List.head?_nil,
            List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_DP_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro acc
        have hstep : tm2.step ⟨some DPLabel.readW, none, mkDPStk (bitEncode (b :: w)) acc []⟩ =
            some ⟨some DPLabel.readW, none, mkDPStk (bitEncode w) (some b :: acc) []⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.readW) _ _) = _
          rw [bitEncode_listBool_cons]
          dsimp only [tm2, TM2.stepAux, mkDPStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [upd_DP_inp, upd_DP_inp, upd_DP_inp, upd_DP_scr]
          rfl
        have hrest := ih (some b :: acc)
        have hEq : w.reverse.map some ++ some b :: acc =
            (b :: w).reverse.map some ++ acc := by
          simp [List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev : ∀ (xs acc : List (Option Bool)),
      EvalsToInTime tm2.step
        ⟨some DPLabel.rev, none, mkDPStk [] xs acc⟩
        (some ⟨none, none, mkDPStk [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm2.step ⟨some DPLabel.rev, none, mkDPStk [] [] acc⟩ =
            some ⟨none, none, mkDPStk [] [] acc⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.rev) _ _) = _
          dsimp only [tm2, TM2.stepAux, mkDPStk, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_DP_scr]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm2.step ⟨some DPLabel.rev, none, mkDPStk [] (x :: xs) acc⟩ =
            some ⟨some DPLabel.rev, none, mkDPStk [] xs (x :: acc)⟩ := by
          change some (TM2.stepAux (tm2.m DPLabel.rev) _ _) = _
          dsimp only [tm2, TM2.stepAux, mkDPStk, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [upd_DP_scr, upd_DP_out]
          rfl
        have hrest := ih (x :: acc)
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm2
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl (Option Bool)
      time := Polynomial.X + Polynomial.C 4
      outputsFun := fun ⟨q, w⟩ => by
        have hinit : initList tm2 (List.map (Equiv.refl Bool).invFun (bitEncode (q, w))) =
            ⟨some DPLabel.readQ, none, mkDPStk (delimit (bitEncode q) ++ bitEncode w) [] []⟩ := by
          unfold initList
          congr 1
          funext k
          cases k <;> simp [tm2, mkDPStk, bitEncode_pair_eq]
        have hhalt : haltList tm2 (List.map (Equiv.refl (Option Bool)).invFun (encPair (q, w))) =
            ⟨none, none, mkDPStk [] [] (encPair (q, w))⟩ := by
          unfold haltList
          congr 1
          funext k
          cases k <;> simp [tm2, mkDPStk]
        have h1 := hreadQ q (bitEncode w) []
        have h2 := hreadW w (none :: q.reverse.map some ++ [])
        have h3 := hrev (w.reverse.map some ++ (none :: q.reverse.map some ++ [])) []
        have hchain := evalsToInTime_trans (evalsToInTime_trans h1 h2) h3
        have hout_eq :
            (w.reverse.map some ++ (none :: q.reverse.map some ++ [])).reverse ++ [] =
              encPair (q, w) := by
          simp [encPair, List.map_reverse, List.append_assoc]
        rw [hout_eq, ← hinit, ← hhalt] at hchain
        have hbound :
            q.length + 1 + (w.length + 1) +
              ((w.reverse.map some ++ (none :: q.reverse.map some ++ [])).length + 1) ≤
            (Polynomial.X + Polynomial.C 4).eval (bitEncode (q, w)).length := by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
            length_bitEncode_pair, List.length_append, List.length_cons, List.length_map,
            List.length_reverse, List.length_nil]
          omega
        exact evalsToInTime_mono hchain hbound }

/-! #### 2. `encodeListBoolTM`: `id : List Bool → List Bool` with output encoding `bitEncode` -/

private inductive EBStack | inp | scr | out deriving DecidableEq
private inductive EBLabel | expand | rev deriving DecidableEq

private instance : Fintype EBStack where
  elems := {.inp, .scr, .out}
  complete := by intro x; cases x <;> simp

private instance : Fintype EBLabel where
  elems := {.expand, .rev}
  complete := by intro x; cases x <;> simp

private def mkEBStk (a b c : List Bool) : ∀ _ : EBStack, List Bool
  | .inp => a
  | .scr => b
  | .out => c

private lemma upd_EB_inp (a a' b c : List Bool) :
    Function.update (mkEBStk a b c) .inp a' = mkEBStk a' b c := by
  funext k; cases k <;> rfl

private lemma upd_EB_scr (a b b' c : List Bool) :
    Function.update (mkEBStk a b c) .scr b' = mkEBStk a b' c := by
  funext k; cases k <;> rfl

private lemma upd_EB_out (a b c c' : List Bool) :
    Function.update (mkEBStk a b c) .out c' = mkEBStk a b c' := by
  funext k; cases k <;> rfl

/-- Polynomial-time `FinTM2` expanding a raw `List Bool` into `BitstringEncoding.bitEncode`. -/
private noncomputable def encodeListBoolTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) bitEncode id := by
  let tm : FinTM2 :=
    { K := EBStack
      k₀ := .inp
      k₁ := .out
      Γ := fun _ => Bool
      Λ := EBLabel
      main := .expand
      σ := Option Bool
      initialState := none
      m := fun l => match l with
        | .expand =>
            .pop .inp (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push .scr (fun _ => true)
                  (.push .scr (fun v => v.getD false)
                    (.push .scr (fun _ => false)
                      (.load (fun _ => none) (.goto fun _ => .expand)))))
                (.load (fun _ => none) (.goto fun _ => .rev)))
        | .rev =>
            .pop .scr (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push .out (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => .rev)))
                (.load (fun _ => none) .halt)) }
  have hexp : ∀ (l acc : List Bool),
      EvalsToInTime tm.step
        ⟨some EBLabel.expand, none, mkEBStk l acc []⟩
        (some ⟨some EBLabel.rev, none, mkEBStk [] ((bitEncode l).reverse ++ acc) []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some EBLabel.expand, none, mkEBStk [] acc []⟩ =
            some ⟨some EBLabel.rev, none, mkEBStk [] acc []⟩ := by
          change some (TM2.stepAux (tm.m EBLabel.expand) _ _) = _
          dsimp only [tm, TM2.stepAux, mkEBStk, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_EB_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro acc
        have hstep : tm.step ⟨some EBLabel.expand, none, mkEBStk (b :: l) acc []⟩ =
            some ⟨some EBLabel.expand, none, mkEBStk l (false :: b :: true :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m EBLabel.expand) _ _) = _
          dsimp only [tm, TM2.stepAux, mkEBStk, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [upd_EB_inp, upd_EB_scr, upd_EB_scr, upd_EB_scr]
          rfl
        have hrest := ih (false :: b :: true :: acc)
        have hEq : (bitEncode l).reverse ++ false :: b :: true :: acc =
            (bitEncode (b :: l)).reverse ++ acc := by
          rw [bitEncode_listBool_cons]
          simp [List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some EBLabel.rev, none, mkEBStk [] xs acc⟩
        (some ⟨none, none, mkEBStk [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some EBLabel.rev, none, mkEBStk [] [] acc⟩ =
            some ⟨none, none, mkEBStk [] [] acc⟩ := by
          change some (TM2.stepAux (tm.m EBLabel.rev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkEBStk, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_EB_scr]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step ⟨some EBLabel.rev, none, mkEBStk [] (x :: xs) acc⟩ =
            some ⟨some EBLabel.rev, none, mkEBStk [] xs (x :: acc)⟩ := by
          change some (TM2.stepAux (tm.m EBLabel.rev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkEBStk, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [upd_EB_scr, upd_EB_out]
          rfl
        have hrest := ih (x :: acc)
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
      outputsFun := fun l => by
        have hinit : initList tm (List.map (Equiv.refl Bool).invFun l) =
            ⟨some EBLabel.expand, none, mkEBStk l [] []⟩ := by
          unfold initList
          congr 1
          funext k
          cases k <;> simp [tm, mkEBStk]
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode l)) =
            ⟨none, none, mkEBStk [] [] (bitEncode l)⟩ := by
          unfold haltList
          congr 1
          funext k
          cases k <;> simp [tm, mkEBStk]
        have h1 := hexp l []
        have h2 := hrev ((bitEncode l).reverse ++ []) []
        have hchain := evalsToInTime_trans h1 h2
        simp only [List.append_nil, List.reverse_reverse] at hchain
        rw [← hinit, ← hhalt] at hchain
        have hbound :
            l.length + 1 + ((bitEncode l).reverse.length + 1) ≤
            (Polynomial.C 4 * Polynomial.X + Polynomial.C 2).eval l.length := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            List.length_reverse, length_bitEncode_listBool]
          omega
        exact evalsToInTime_mono hchain hbound }

/-! #### 3. `r4EncToQueryTM`: `r4Enc (n, y, pref)` ↦ `encodeQuery n y pref` -/

private inductive RQStack | inp | scr | out deriving DecidableEq
private inductive RQLabel | cpN | cpY | cpP | rev deriving DecidableEq

private instance : Fintype RQStack where
  elems := {.inp, .scr, .out}
  complete := by intro x; cases x <;> simp

private instance : Fintype RQLabel where
  elems := {.cpN, .cpY, .cpP, .rev}
  complete := by intro x; cases x <;> simp

private abbrev RQΓ : RQStack → Type
  | .inp => Option Bool
  | .scr => Bool
  | .out => Bool

private def mkRQStk (a : List (Option Bool)) (b c : List Bool) : ∀ k : RQStack, List (RQΓ k)
  | .inp => a
  | .scr => b
  | .out => c

private lemma upd_RQ_inp (a a' : List (Option Bool)) (b c : List Bool) :
    Function.update (mkRQStk a b c) .inp a' = mkRQStk a' b c := by
  funext k; cases k <;> rfl

private lemma upd_RQ_scr (a : List (Option Bool)) (b b' c : List Bool) :
    Function.update (mkRQStk a b c) .scr b' = mkRQStk a b' c := by
  funext k; cases k <;> rfl

private lemma upd_RQ_out (a : List (Option Bool)) (b c c' : List Bool) :
    Function.update (mkRQStk a b c) .out c' = mkRQStk a b c' := by
  funext k; cases k <;> rfl

/-- Polynomial-time `FinTM2` translating `r4Enc (n, y, pref)` into `encodeQuery n y pref`. -/
private noncomputable def r4EncToQueryTM :
    TM2ComputableInPolyTime r4Enc id (fun p : ℕ × List Bool × List Bool => encodeQuery p.1 p.2.1 p.2.2) := by
  let tm : FinTM2 :=
    { K := RQStack
      k₀ := .inp
      k₁ := .out
      Γ := RQΓ
      Λ := RQLabel
      main := .cpN
      σ := Option (Option Bool)
      initialState := none
      m := fun l => match l with
        | .cpN =>
            .pop .inp (fun _ o => o)
              (.branch (fun v => (v.getD none).isSome)
                (.push .scr (fun _ => true)
                  (.load (fun _ => none) (.goto fun _ => .cpN)))
                (.push .scr (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => .cpY))))
        | .cpY =>
            .pop .inp (fun _ o => o)
              (.branch (fun v => (v.getD none).isSome)
                (.push .scr (fun _ => true)
                  (.push .scr (fun v => (v.getD none).getD false)
                    (.load (fun _ => none) (.goto fun _ => .cpY))))
                (.push .scr (fun _ => false)
                  (.load (fun _ => none) (.goto fun _ => .cpP))))
        | .cpP =>
            .pop .inp (fun _ o => o)
              (.branch (fun v => (v.getD none).isSome)
                (.push .scr (fun v => (v.getD none).getD false)
                  (.load (fun _ => none) (.goto fun _ => .cpP)))
                (.load (fun _ => none) (.goto fun _ => .rev)))
        | .rev =>
            .pop .scr (fun _ o => some o)
              (.branch (fun v => (v.getD none).isSome)
                (.push .out (fun v => (v.getD none).getD false)
                  (.load (fun _ => none) (.goto fun _ => .rev)))
                (.load (fun _ => none) .halt)) }
  have hcpN : ∀ (n : ℕ) (rest : List (Option Bool)) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some RQLabel.cpN, none, mkRQStk (List.replicate n (some true) ++ none :: rest) acc []⟩
        (some ⟨some RQLabel.cpY, none, mkRQStk rest (false :: List.replicate n true ++ acc) []⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro rest acc
        have hstep : tm.step ⟨some RQLabel.cpN, none, mkRQStk (none :: rest) acc []⟩ =
            some ⟨some RQLabel.cpY, none, mkRQStk rest (false :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpN) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_RQ_inp, upd_RQ_scr]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some RQLabel.cpN, none, mkRQStk (some true :: (List.replicate n (some true) ++ none :: rest)) acc []⟩ =
            some ⟨some RQLabel.cpN, none,
              mkRQStk (List.replicate n (some true) ++ none :: rest) (true :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpN) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [upd_RQ_inp, upd_RQ_scr]
          rfl
        have hrest := ih rest (true :: acc)
        have hEq : false :: List.replicate n true ++ true :: acc =
            false :: List.replicate (n + 1) true ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hcpY : ∀ (y : List Bool) (rest : List (Option Bool)) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some RQLabel.cpY, none, mkRQStk (y.map some ++ none :: rest) acc []⟩
        (some ⟨some RQLabel.cpP, none, mkRQStk rest ((delimit y).reverse ++ acc) []⟩)
        (y.length + 1) := by
    intro y
    induction y with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some RQLabel.cpY, none, mkRQStk (none :: rest) acc []⟩ =
            some ⟨some RQLabel.cpP, none, mkRQStk rest (false :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_RQ_inp, upd_RQ_scr]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some RQLabel.cpY, none, mkRQStk (some b :: (y.map some ++ none :: rest)) acc []⟩ =
            some ⟨some RQLabel.cpY, none,
              mkRQStk (y.map some ++ none :: rest) (b :: true :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpY) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [upd_RQ_inp, upd_RQ_scr, upd_RQ_scr]
          rfl
        have hrest := ih rest (b :: true :: acc)
        have hEq : (delimit y).reverse ++ b :: true :: acc =
            (delimit (b :: y)).reverse ++ acc := by
          simp [delimit, List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hcpP : ∀ (p : List Bool) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some RQLabel.cpP, none, mkRQStk (p.map some) acc []⟩
        (some ⟨some RQLabel.rev, none, mkRQStk [] (p.reverse ++ acc) []⟩)
        (p.length + 1) := by
    intro p
    induction p with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some RQLabel.cpP, none, mkRQStk [] acc []⟩ =
            some ⟨some RQLabel.rev, none, mkRQStk [] acc []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpP) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_nil, List.tail_nil]
          simp only [Option.getD_none, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_RQ_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b p ih =>
        intro acc
        have hstep : tm.step ⟨some RQLabel.cpP, none, mkRQStk (some b :: p.map some) acc []⟩ =
            some ⟨some RQLabel.cpP, none, mkRQStk (p.map some) (b :: acc) []⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.cpP) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [upd_RQ_inp, upd_RQ_scr]
          rfl
        have hrest := ih (b :: acc)
        have hEq : p.reverse ++ b :: acc = (b :: p).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some RQLabel.rev, none, mkRQStk [] xs acc⟩
        (some ⟨none, none, mkRQStk [] [] (xs.reverse ++ acc)⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some RQLabel.rev, none, mkRQStk [] [] acc⟩ =
            some ⟨none, none, mkRQStk [] [] acc⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.rev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [upd_RQ_scr]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step ⟨some RQLabel.rev, none, mkRQStk [] (x :: xs) acc⟩ =
            some ⟨some RQLabel.rev, none, mkRQStk [] xs (x :: acc)⟩ := by
          change some (TM2.stepAux (tm.m RQLabel.rev) _ _) = _
          dsimp only [tm, TM2.stepAux, mkRQStk, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [upd_RQ_scr, upd_RQ_out]
          rfl
        have hrest := ih (x :: acc)
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hstep hrest
  exact
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4
      outputsFun := fun ⟨n, y, pref⟩ => by
        have hinit : initList tm (List.map (Equiv.refl (Option Bool)).invFun (r4Enc (n, y, pref))) =
            ⟨some RQLabel.cpN, none,
              mkRQStk (List.replicate n (some true) ++ none :: (y.map some ++ none :: pref.map some))
                [] []⟩ := by
          unfold initList
          congr 1
          funext k
          cases k <;> simp [tm, mkRQStk, r4Enc, List.append_assoc]
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (encodeQuery n y pref)) =
            ⟨none, none, mkRQStk [] [] (encodeQuery n y pref)⟩ := by
          unfold haltList
          congr 1
          funext k
          cases k <;> simp [tm, mkRQStk]
        have h1 := hcpN n (y.map some ++ none :: pref.map some) []
        have h2 := hcpY y (pref.map some) (false :: List.replicate n true ++ [])
        have h3 := hcpP pref ((delimit y).reverse ++ (false :: List.replicate n true ++ []))
        have h4 := hrev (pref.reverse ++ ((delimit y).reverse ++ (false :: List.replicate n true ++ []))) []
        have hchain := evalsToInTime_trans (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4
        have hout_eq :
            (pref.reverse ++ ((delimit y).reverse ++ (false :: List.replicate n true ++ []))).reverse ++ [] =
              encodeQuery n y pref := by
          simp [encodeQuery, List.reverse_replicate, List.append_assoc]
        rw [hout_eq, ← hinit, ← hhalt] at hchain
        have hbound :
            n + 1 + (y.length + 1) + (pref.length + 1) +
              ((pref.reverse ++ ((delimit y).reverse ++ (false :: List.replicate n true ++ []))).length + 1) ≤
            (Polynomial.C 3 * Polynomial.X + Polynomial.C 4).eval (r4Enc (n, y, pref)).length := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r4Enc, List.length_append, List.length_replicate,
            List.length_map, List.length_reverse, List.length_cons, List.length_nil,
            length_delimit]
          omega
        exact evalsToInTime_mono hchain hbound }

end Transcoders

section Verifier

/-! ### Section 3: Polynomial-Time Verifier `verifR f` and `prefixLang f ∈ NP` -/

private lemma parseUnary_length_le {q : List Bool} {n : ℕ} {rest : List Bool}
    (h : parseUnary q = some (n, rest)) : n + rest.length ≤ q.length := by
  induction q generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b q ih =>
      cases b with
      | false =>
          simp [parseUnary] at h
          rcases h with ⟨rfl, rfl⟩
          simp
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hEq⟩
          injection hEq with h1 h2
          subst h1; subst h2
          have := ih hm
          simp only [List.length_cons]
          omega

private lemma undelimit_length_le {s y pref : List Bool}
    (h : undelimit s = some (y, pref)) : y.length + pref.length ≤ s.length := by
  match s with
  | [] => simp [undelimit] at h
  | [true] => simp [undelimit] at h
  | false :: rest =>
      simp [undelimit] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | true :: b :: rest =>
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨y', p'⟩, h', hEq⟩
      injection hEq with h1 h2
      subst h1; subst h2
      have := undelimit_length_le h'
      simp only [List.length_cons]
      omega
termination_by s.length

private inductive VStack
  | inp | out | nStk | yRev | pRev | wRev | tmp
  deriving DecidableEq

private instance : Fintype VStack where
  elems := {.inp, .out, .nStk, .yRev, .pRev, .wRev, .tmp}
  complete := by intro x; cases x <;> simp

private abbrev VΓ : VStack → Type
  | .inp => Option Bool
  | .out => Bool
  | .nStk => Bool
  | .yRev => Bool
  | .pRev => Bool
  | .wRev => Bool
  | .tmp => Bool

private def mkVStk (inp : List (Option Bool)) (out nStk yRev pRev wRev tmp : List Bool) :
    ∀ k : VStack, List (VΓ k)
  | .inp => inp
  | .out => out
  | .nStk => nStk
  | .yRev => yRev
  | .pRev => pRev
  | .wRev => wRev
  | .tmp => tmp

private lemma upd_V_inp (a a' : List (Option Bool)) (b c d e f g : List Bool) :
    Function.update (mkVStk a b c d e f g) .inp a' = mkVStk a' b c d e f g := by
  funext k; cases k <;> rfl

private lemma upd_V_out (a : List (Option Bool)) (b b' c d e f g : List Bool) :
    Function.update (mkVStk a b c d e f g) .out b' = mkVStk a b' c d e f g := by
  funext k; cases k <;> rfl

private lemma upd_V_nStk (a : List (Option Bool)) (b c c' d e f g : List Bool) :
    Function.update (mkVStk a b c d e f g) .nStk c' = mkVStk a b c' d e f g := by
  funext k; cases k <;> rfl

private lemma upd_V_yRev (a : List (Option Bool)) (b c d d' e f g : List Bool) :
    Function.update (mkVStk a b c d e f g) .yRev d' = mkVStk a b c d' e f g := by
  funext k; cases k <;> rfl

private lemma upd_V_pRev (a : List (Option Bool)) (b c d e e' f g : List Bool) :
    Function.update (mkVStk a b c d e f g) .pRev e' = mkVStk a b c d e' f g := by
  funext k; cases k <;> rfl

private lemma upd_V_wRev (a : List (Option Bool)) (b c d e f f' g : List Bool) :
    Function.update (mkVStk a b c d e f g) .wRev f' = mkVStk a b c d e f' g := by
  funext k; cases k <;> rfl

private lemma upd_V_tmp (a : List (Option Bool)) (b c d e f g g' : List Bool) :
    Function.update (mkVStk a b c d e f g) .tmp g' = mkVStk a b c d e f g' := by
  funext k; cases k <;> rfl

private inductive VLabel
  | parseU | parseY | parseP | readW | revP | revW | chkPref | chkLen | revY | cmpY
  | clrInp | clrN | clrY | clrP | clrW | clrTmp | clrMk0 | clrMk1
  deriving DecidableEq

private instance : Fintype VLabel where
  elems := {.parseU, .parseY, .parseP, .readW, .revP, .revW, .chkPref, .chkLen, .revY, .cmpY,
    .clrInp, .clrN, .clrY, .clrP, .clrW, .clrTmp, .clrMk0, .clrMk1}
  complete := by intro x; cases x <;> simp

private abbrev VState := Option (Option Bool) × Option Bool × Option Bool
private abbrev v0 : VState := (none, none, none)

/-- Polynomial-time `FinTM2` computing `verifR f` on `encPair`-encoded inputs `(q, w)` by
embedding `hf.tm` as a subroutine via `FinTM2.evalsToInTime_embed`. -/
private noncomputable def verifRawTM {f : List Bool → List Bool}
    (hf : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) :
    TM2ComputableInPolyTime encPair bitEncode (verifR f) := by
  let M : FinTM2 := hf.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := VStack ⊕ M.K
      k₀ := Sum.inl VStack.inp
      k₁ := Sum.inl VStack.out
      Γ := Sum.elim VΓ M.Γ
      Λ := VLabel ⊕ M.Λ
      main := Sum.inl VLabel.parseU
      σ := VState × M.σ
      initialState := (v0, M.initialState)
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      m := fun l => match l with
        | Sum.inr lm => FinTM2.embedStmt (Γ_H := VΓ) (fun _ => VLabel.revY) (M.m lm)
        | Sum.inl .parseU =>
            .pop (.inl .inp) (fun s o => ((o, none, none), s.2))
              (.branch (fun s => s.1.1 == some (some true))
                (.push (.inl .nStk) (fun _ => true)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .parseU)))
                (.branch (fun s => s.1.1 == some (some false))
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .parseY))
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp))))
        | Sum.inl .parseY =>
            .pop (.inl .inp) (fun s o => ((o, none, none), s.2))
              (.branch (fun s => s.1.1 == some (some false))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .parseP))
                (.branch (fun s => s.1.1 == some (some true))
                  (.pop (.inl .inp) (fun s o => ((o, none, none), s.2))
                    (.branch (fun s => (s.1.1.getD none).isSome)
                      (.push (.inl .yRev) (fun s => (s.1.1.getD none).getD false)
                        (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .parseY)))
                      (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp))))
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp))))
        | Sum.inl .parseP =>
            .pop (.inl .inp) (fun s o => ((o, none, none), s.2))
              (.branch (fun s => (s.1.1.getD none).isSome)
                (.push (.inl .pRev) (fun s => (s.1.1.getD none).getD false)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .parseP)))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .readW)))
        | Sum.inl .readW =>
            .pop (.inl .inp) (fun s o => ((o, none, none), s.2))
              (.branch (fun s => (s.1.1.getD none).isSome)
                (.push (.inl .wRev) (fun s => (s.1.1.getD none).getD false)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .readW)))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .revP)))
        | Sum.inl .revP =>
            .pop (.inl .pRev) (fun s o => ((none, o, none), s.2))
              (.branch (fun s => s.1.2.1.isSome)
                (.push (.inl .tmp) (fun s => s.1.2.1.getD false)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .revP)))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .revW)))
        | Sum.inl .revW =>
            .pop (.inl .wRev) (fun s o => ((none, o, none), s.2))
              (.branch (fun s => s.1.2.1.isSome)
                (.push (.inl .pRev) (fun s => s.1.2.1.getD false)
                  (.push (.inr M.k₀) (fun s => hf.inputAlphabet.invFun (s.1.2.1.getD false))
                    (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .revW))))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .chkPref)))
        | Sum.inl .chkPref =>
            .pop (.inl .tmp) (fun s o => ((none, o, none), s.2))
              (.branch (fun s => s.1.2.1.isSome)
                (.pop (.inl .pRev) (fun s o => ((s.1.1, s.1.2.1, o), s.2))
                  (.pop (.inl .nStk) (fun s o => ((some o, s.1.2.1, s.1.2.2), s.2))
                    (.branch (fun s => s.1.2.2.isSome && (s.1.1.getD none).isSome && (s.1.2.1 == s.1.2.2))
                      (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .chkPref))
                      (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp)))))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .chkLen)))
        | Sum.inl .chkLen =>
            .pop (.inl .pRev) (fun s o => ((none, o, none), s.2))
              (.pop (.inl .nStk) (fun s o => ((none, s.1.2.1, o), s.2))
                (.branch (fun s => s.1.2.1.isNone && s.1.2.2.isNone)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inr M.main))
                  (.branch (fun s => s.1.2.1.isSome && s.1.2.2.isSome)
                    (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .chkLen))
                    (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp)))))
        | Sum.inl .revY =>
            .pop (.inl .yRev) (fun s o => ((none, o, none), s.2))
              (.branch (fun s => s.1.2.1.isSome)
                (.push (.inl .tmp) (fun s => s.1.2.1.getD false)
                  (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .revY)))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .cmpY)))
        | Sum.inl .cmpY =>
            .pop (.inl .tmp) (fun s o => ((none, o, none), s.2))
              (.pop (.inr M.k₁) (fun s o => ((none, s.1.2.1, o.map hf.outputAlphabet), s.2))
                (.branch (fun s => s.1.2.1.isNone && s.1.2.2.isNone)
                  (.push (.inl .out) (fun _ => true)
                    (.load (fun s => (v0, s.2)) .halt))
                  (.branch (fun s => s.1.2.1.isSome && s.1.2.2.isSome && (s.1.2.1 == s.1.2.2))
                    (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .cmpY))
                    (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp)))))
        | Sum.inl .clrInp =>
            .pop (.inl .inp) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrInp))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrN)))
        | Sum.inl .clrN =>
            .pop (.inl .nStk) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrN))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrY)))
        | Sum.inl .clrY =>
            .pop (.inl .yRev) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrY))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrP)))
        | Sum.inl .clrP =>
            .pop (.inl .pRev) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrP))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrW)))
        | Sum.inl .clrW =>
            .pop (.inl .wRev) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrW))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrTmp)))
        | Sum.inl .clrTmp =>
            .pop (.inl .tmp) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrTmp))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrMk0)))
        | Sum.inl .clrMk0 =>
            .pop (.inr M.k₀) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrMk0))
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrMk1)))
        | Sum.inl .clrMk1 =>
            .pop (.inr M.k₁) (fun s o => ((none, some o.isSome, none), s.2))
              (.branch (fun s => s.1.2.1 == some true)
                (.load (fun s => (v0, s.2)) (.goto fun _ => .inl .clrMk1))
                (.push (.inl .out) (fun _ => false)
                  (.load (fun s => (v0, s.2)) .halt))) }
  -- Cleanup chain from `clrInp` to `haltList tm [false]`
  have hclrInp : ∀ (a : List (Option Bool)) (c d e f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState), mkStk (mkVStk a [] c d e f1 g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] c d e f1 g) S_M⟩)
        (a.length + 1) := by
    intro a; induction a with
    | nil =>
        intro c d e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState), mkStk (mkVStk [] [] c d e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] c d e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrInp)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro c d e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState), mkStk (mkVStk (x :: xs) [] c d e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState), mkStk (mkVStk xs [] c d e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrInp)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (ih c d e f1 g S_M)
  have hclrN : ∀ (c d e f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] c d e f1 g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] d e f1 g) S_M⟩)
        (c.length + 1) := by
    intro c; induction c with
    | nil =>
        intro d e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] [] d e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] d e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro d e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] (x :: xs) d e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrN), (v0, M.initialState), mkStk (mkVStk [] [] xs d e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
        exact evalsToInTime_step hs (ih d e f1 g S_M)
  have hclrY : ∀ (d e f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] d e f1 g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] e f1 g) S_M⟩)
        (d.length + 1) := by
    intro d; induction d with
    | nil =>
        intro e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] [] e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_yRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro e f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] (x :: xs) e f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrY), (v0, M.initialState), mkStk (mkVStk [] [] [] xs e f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_yRev]
        exact evalsToInTime_step hs (ih e f1 g S_M)
  have hclrP : ∀ (e f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] e f1 g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] f1 g) S_M⟩)
        (e.length + 1) := by
    intro e; induction e with
    | nil =>
        intro f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_pRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro f1 g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] (x :: xs) f1 g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrP), (v0, M.initialState), mkStk (mkVStk [] [] [] [] xs f1 g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_pRev]
        exact evalsToInTime_step hs (ih f1 g S_M)
  have hclrW : ∀ (f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] f1 g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] g) S_M⟩)
        (f1.length + 1) := by
    intro f1; induction f1 with
    | nil =>
        intro g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_wRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro g S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] (x :: xs) g) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrW), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] xs g) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_wRev]
        exact evalsToInTime_step hs (ih g S_M)
  have hclrTmp : ∀ (g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] g) S_M⟩
        (some ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] []) S_M⟩)
        (g.length + 1) := by
    intro g; induction g with
    | nil =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] []) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] []) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrTmp)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_tmp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] (x :: xs)) S_M⟩ =
            some ⟨some (Sum.inl VLabel.clrTmp), (v0, M.initialState), mkStk (mkVStk [] [] [] [] [] [] xs) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrTmp)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, beq_self_eq_true, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_tmp]
        exact evalsToInTime_step hs (ih S_M)
  have hclrMk0 : ∀ (xs : List (M.Γ M.k₀)) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState),
          mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ xs)⟩
        (some ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
          mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ [])⟩ =
            some ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrMk0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.isSome_none,
            show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp [Function.update_idem]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ (x :: xs))⟩ =
            some ⟨some (Sum.inl VLabel.clrMk0), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₀ xs)⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrMk0)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.isSome_some,
            beq_self_eq_true, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp [Function.update_idem]
        exact evalsToInTime_step hs (ih S_M)
  have hclrMk1 : ∀ (xs : List (M.Γ M.k₁)) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
          mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₁ xs)⟩
        (some ⟨none, (v0, M.initialState),
          mkStk (mkVStk [] [false] [] [] [] [] []) (Function.update S_M M.k₁ [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₁ [])⟩ =
            some ⟨none, (v0, M.initialState),
              mkStk (mkVStk [] [false] [] [] [] [] []) (Function.update S_M M.k₁ [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrMk1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.isSome_none,
            show ((some false : Option Bool) == some true) = false from rfl, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl, upd_V_out]
          dsimp only [mkStk, mkVStk]
          simp [Function.update_idem]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₁ (x :: xs))⟩ =
            some ⟨some (Sum.inl VLabel.clrMk1), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] []) (Function.update S_M M.k₁ xs)⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.clrMk1)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, Sum.elim]
          simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.isSome_some,
            beq_self_eq_true, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inr]
          simp [Function.update_idem]
        exact evalsToInTime_step hs (ih S_M)
  have hclrAll : ∀ (a : List (Option Bool)) (c d e f1 g : List Bool) (S_M : ∀ k, List (M.Γ k)),
      (∀ k, k ≠ M.k₀ → k ≠ M.k₁ → S_M k = []) →
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState), mkStk (mkVStk a [] c d e f1 g) S_M⟩
        (some ⟨none, (v0, M.initialState), mkStk (mkVStk [] [false] [] [] [] [] []) (fun _ => [])⟩)
        (a.length + c.length + d.length + e.length + f1.length + g.length +
          (S_M M.k₀).length + (S_M M.k₁).length + 8) := by
    intro a c d e f1 g S_M hSM
    have h1 := hclrInp a c d e f1 g S_M
    have h2 := hclrN c d e f1 g S_M
    have h3 := hclrY d e f1 g S_M
    have h4 := hclrP e f1 g S_M
    have h5 := hclrW f1 g S_M
    have h6 := hclrTmp g S_M
    have h7 := hclrMk0 (S_M M.k₀) S_M
    rw [Function.update_eq_self] at h7
    let S_M' := Function.update S_M M.k₀ []
    have h8 := hclrMk1 (S_M' M.k₁) S_M'
    rw [Function.update_eq_self] at h8
    have hfin : Function.update S_M' M.k₁ [] = fun _ => [] := by
      funext k
      by_cases h1k : k = M.k₁
      · subst h1k; simp
      · by_cases h0k : k = M.k₀
        · subst h0k; simp [S_M', h1k]
        · simp [S_M', h1k, h0k, hSM k h0k h1k]
    rw [hfin] at h8
    have hchain :=
      evalsToInTime_trans
        (evalsToInTime_trans
          (evalsToInTime_trans
            (evalsToInTime_trans
              (evalsToInTime_trans
                (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4) h5) h6) h7) h8
    have hlen1 : (S_M' M.k₁).length ≤ (S_M M.k₁).length := by
      by_cases h01 : M.k₁ = M.k₀
      · dsimp only [S_M']
        rw [h01, Function.update_self]
        simp
      · dsimp only [S_M']
        rw [Function.update_of_ne h01]
    exact evalsToInTime_mono hchain (by omega)
  -- Phase 1: `parseU`
  have hparseU : ∀ (q w acc : List Bool),
      match parseUnary q with
      | some (n, rest) =>
          EvalsToInTime tm.step
            ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
              mkStk (mkVStk (q.map some ++ none :: w.map some) [] acc [] [] [] []) (fun _ => [])⟩
            (some ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
              mkStk (mkVStk (rest.map some ++ none :: w.map some) [] (List.replicate n true ++ acc) [] [] [] [])
                (fun _ => [])⟩)
            (q.length + 1)
      | none =>
          EvalsToInTime tm.step
            ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
              mkStk (mkVStk (q.map some ++ none :: w.map some) [] acc [] [] [] []) (fun _ => [])⟩
            (some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk (w.map some) [] (List.replicate q.length true ++ acc) [] [] [] []) (fun _ => [])⟩)
            (q.length + 1) := by
    intro q; induction q with
    | nil =>
        intro w acc
        simp only [parseUnary, List.map_nil, List.nil_append, List.length_nil, List.replicate_zero]
        have hs : tm.step ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
              mkStk (mkVStk (none :: w.map some) [] acc [] [] [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk (w.map some) [] acc [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseU)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [show ((some none : Option (Option Bool)) == some (some true)) = false from rfl,
            show ((some none : Option (Option Bool)) == some (some false)) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b q ih =>
        intro w acc
        cases b with
        | false =>
            simp only [parseUnary, List.map_cons, List.cons_append, List.replicate_zero, List.nil_append]
            have hs : tm.step ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
                  mkStk (mkVStk (some false :: (q.map some ++ none :: w.map some)) [] acc [] [] [] [])
                    (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (q.map some ++ none :: w.map some) [] acc [] [] [] []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseU)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
              simp only [show ((some (some false) : Option (Option Bool)) == some (some true)) = false from rfl,
                beq_self_eq_true, cond_false, cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | true =>
            have hs : tm.step ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
                  mkStk (mkVStk (some true :: (q.map some ++ none :: w.map some)) [] acc [] [] [] [])
                    (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
                  mkStk (mkVStk (q.map some ++ none :: w.map some) [] (true :: acc) [] [] [] [])
                    (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseU)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
              simp only [beq_self_eq_true, cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp, update_mkStk_inl, upd_V_nStk]
              rfl
            have hih := ih w (true :: acc)
            cases hp : parseUnary q with
            | none =>
                simp only [hp] at hih
                simp only [parseUnary, hp, Option.map_none, List.map_cons, List.cons_append,
                  List.length_cons]
                have hEq : List.replicate q.length true ++ true :: acc =
                    List.replicate (q.length + 1) true ++ acc := by
                  simp [List.replicate_succ', List.append_assoc]
                rw [hEq] at hih
                exact evalsToInTime_step hs hih
            | some nr =>
                rcases nr with ⟨n, rest⟩
                simp only [hp] at hih
                simp only [parseUnary, hp, Option.map_some, List.map_cons, List.cons_append,
                  List.length_cons]
                have hEq : List.replicate n true ++ true :: acc =
                    List.replicate (n + 1) true ++ acc := by
                  simp [List.replicate_succ', List.append_assoc]
                rw [hEq] at hih
                exact evalsToInTime_step hs hih
  -- Phase 2: `parseY` (strong induction on `rest.length`)
  have hparseY : ∀ (k : ℕ) (rest : List Bool), rest.length ≤ k →
      ∀ (w nStk acc : List Bool),
        match undelimit rest with
        | some (y, pref) =>
            EvalsToInTime tm.step
              ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                mkStk (mkVStk (rest.map some ++ none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩
              (some ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
                mkStk (mkVStk (pref.map some ++ none :: w.map some) [] nStk (y.reverse ++ acc) [] [] [])
                  (fun _ => [])⟩)
              (rest.length + 1)
        | none =>
            Σ' (rem : List (Option Bool)) (y' : List Bool),
              PLift (rem.length + y'.length ≤ rest.length + w.length + acc.length + 1) ×
              EvalsToInTime tm.step
                ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (rest.map some ++ none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩
                (some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk rem [] nStk y' [] [] []) (fun _ => [])⟩)
                (rest.length + 1) := by
    intro k; induction k with
    | zero =>
        intro rest hlen w nStk acc
        have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp only [undelimit]
        refine ⟨w.map some, acc, ⟨by simp⟩, ?_⟩
        have hs : tm.step ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
              mkStk (mkVStk (none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk (w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [show ((some none : Option (Option Bool)) == some (some false)) = false from rfl,
            show ((some none : Option (Option Bool)) == some (some true)) = false from rfl, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro rest hlen w nStk acc
        match rest with
        | [] =>
            simp only [undelimit]
            refine ⟨w.map some, acc, ⟨by simp⟩, ?_⟩
            have hs : tm.step ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk (w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
              simp only [show ((some none : Option (Option Bool)) == some (some false)) = false from rfl,
                show ((some none : Option (Option Bool)) == some (some true)) = false from rfl, cond_false]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
        | false :: r =>
            simp only [undelimit, List.map_cons, List.cons_append, List.reverse_nil, List.nil_append]
            have hs : tm.step ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (some false :: (r.map some ++ none :: w.map some)) [] nStk acc [] [] [])
                    (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
                  mkStk (mkVStk (r.map some ++ none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
              simp only [beq_self_eq_true, cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | [true] =>
            simp only [undelimit]
            refine ⟨w.map some, acc, ⟨by simp; omega⟩, ?_⟩
            have hs : tm.step ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (some true :: none :: w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk (w.map some) [] nStk acc [] [] []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_inp]
              dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_cons, List.tail_cons,
                show ((some (some true) : Option (Option Bool)) == some (some false)) = false from rfl,
                beq_self_eq_true, cond_false, cond_true, Option.getD_some, Option.isSome_none]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | true :: b :: r =>
            have hs : tm.step ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (some true :: some b :: (r.map some ++ none :: w.map some)) [] nStk acc [] [] [])
                    (fun _ => [])⟩ =
                some ⟨some (Sum.inl VLabel.parseY), (v0, M.initialState),
                  mkStk (mkVStk (r.map some ++ none :: w.map some) [] nStk (b :: acc) [] [] [])
                    (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_inp]
              dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_cons, List.tail_cons,
                show ((some (some true) : Option (Option Bool)) == some (some false)) = false from rfl,
                beq_self_eq_true, cond_false, cond_true, Option.getD_some, Option.isSome_some]
              congr 1; congr 1
              erw [update_mkStk_inl, upd_V_inp, update_mkStk_inl, upd_V_yRev]
              rfl
            have hrlen : r.length ≤ k := by simp only [List.length_cons] at hlen; omega
            have hih := ih r hrlen w nStk (b :: acc)
            cases hu : undelimit r with
            | none =>
                simp only [hu] at hih
                rcases hih with ⟨rem, y', ⟨hbd⟩, hev⟩
                simp only [undelimit, hu, Option.map_none, List.map_cons, List.cons_append, List.length_cons]
                refine ⟨rem, y', ⟨by simp only [List.length_cons] at hbd; omega⟩, ?_⟩
                exact evalsToInTime_mono (evalsToInTime_step hs hev) (by omega)
            | some yp =>
                rcases yp with ⟨y, pref⟩
                simp only [hu] at hih
                simp only [undelimit, hu, Option.map_some, List.map_cons, List.cons_append, List.length_cons]
                have hEq : y.reverse ++ b :: acc = (b :: y).reverse ++ acc := by simp
                rw [hEq] at hih
                exact evalsToInTime_mono (evalsToInTime_step hs hih) (by omega)
  -- Phase 3: `parseP`
  have hparseP : ∀ (pref w nStk yRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
          mkStk (mkVStk (pref.map some ++ none :: w.map some) [] nStk yRev acc [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
          mkStk (mkVStk (w.map some) [] nStk yRev (pref.reverse ++ acc) [] []) (fun _ => [])⟩)
        (pref.length + 1) := by
    intro pref; induction pref with
    | nil =>
        intro w nStk yRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
              mkStk (mkVStk (none :: w.map some) [] nStk yRev acc [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
              mkStk (mkVStk (w.map some) [] nStk yRev acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b p ih =>
        intro w nStk yRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
              mkStk (mkVStk (some b :: (p.map some ++ none :: w.map some)) [] nStk yRev acc [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.parseP), (v0, M.initialState),
              mkStk (mkVStk (p.map some ++ none :: w.map some) [] nStk yRev (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.parseP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp, update_mkStk_inl, upd_V_pRev]; rfl
        have hrest := ih w nStk yRev (b :: acc)
        have hEq : p.reverse ++ b :: acc = (b :: p).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Phase 4: `readW`
  have hreadW : ∀ (w nStk yRev pRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
          mkStk (mkVStk (w.map some) [] nStk yRev pRev acc []) (fun _ => [])⟩
        (some ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
          mkStk (mkVStk [] [] nStk yRev pRev (w.reverse ++ acc) []) (fun _ => [])⟩)
        (w.length + 1) := by
    intro w; induction w with
    | nil =>
        intro nStk yRev pRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev pRev acc []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev pRev acc []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.readW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_none, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b w ih =>
        intro nStk yRev pRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
              mkStk (mkVStk (some b :: w.map some) [] nStk yRev pRev acc []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.readW), (v0, M.initialState),
              mkStk (mkVStk (w.map some) [] nStk yRev pRev (b :: acc) []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.readW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_inp, update_mkStk_inl, upd_V_wRev]; rfl
        have hrest := ih nStk yRev pRev (b :: acc)
        have hEq : w.reverse ++ b :: acc = (b :: w).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Phase 5: `revP`
  have hrevP : ∀ (xs nStk yRev wRev acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
          mkStk (mkVStk [] [] nStk yRev xs wRev acc) (fun _ => [])⟩
        (some ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
          mkStk (mkVStk [] [] nStk yRev [] wRev (xs.reverse ++ acc)) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro nStk yRev wRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev [] wRev acc) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev [] wRev acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_pRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro nStk yRev wRev acc
        have hs : tm.step ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev (x :: xs) wRev acc) (fun _ => [])⟩ =
            some ⟨some (Sum.inl VLabel.revP), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev xs wRev (x :: acc)) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revP)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_pRev, update_mkStk_inl, upd_V_tmp]; rfl
        have hrest := ih nStk yRev wRev (x :: acc)
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Phase 6: `revW`
  have hrevW : ∀ (xs nStk yRev acc tmp : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
          mkStk (mkVStk [] [] nStk yRev acc xs tmp) (initList M (acc.map hf.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
          mkStk (mkVStk [] [] nStk yRev (xs.reverse ++ acc) [] tmp)
            (initList M ((xs.reverse ++ acc).map hf.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro nStk yRev acc tmp
        have hs : tm.step ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev acc [] tmp) (initList M (acc.map hf.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev acc [] tmp) (initList M (acc.map hf.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_wRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro nStk yRev acc tmp
        have hs : tm.step ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev acc (x :: xs) tmp) (initList M (acc.map hf.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl VLabel.revW), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev (x :: acc) xs tmp)
                (initList M ((x :: acc).map hf.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revW)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_V_wRev, update_mkStk_inl, upd_V_pRev, update_mkStk_inr]
          dsimp only [mkStk, mkVStk]
          congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih nStk yRev (x :: acc) tmp
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Phase 7: `chkPref`
  have hchkPref : ∀ (pref w nStk yRev : List Bool) (S_M : ∀ k, List (M.Γ k)),
      if _ : pref <+: w ∧ pref.length ≤ nStk.length then
        EvalsToInTime tm.step
          ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
            mkStk (mkVStk [] [] nStk yRev w [] pref) S_M⟩
          (some ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
            mkStk (mkVStk [] [] (nStk.drop pref.length) yRev (w.drop pref.length) [] []) S_M⟩)
          (pref.length + 1)
      else
        Σ' (n' w' p' : List Bool),
          PLift (n'.length ≤ nStk.length ∧ w'.length ≤ w.length ∧ p'.length ≤ pref.length) ×
          EvalsToInTime tm.step
            ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev w [] pref) S_M⟩
            (some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk [] [] n' yRev w' [] p') S_M⟩)
            (pref.length + 1) := by
    intro pref; induction pref with
    | nil =>
        intro w nStk yRev S_M
        simp only [List.nil_prefix, List.length_nil, Nat.zero_le, and_self, ↓reduceDIte, List.drop_zero]
        have hs : tm.step ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev w [] []) S_M⟩ =
            some ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev w [] []) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkPref)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_tmp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b p ih =>
        intro w nStk yRev S_M
        cases w with
        | nil =>
            have hnot : ¬ ((b :: p) <+: [] ∧ (b :: p).length ≤ nStk.length) := by simp
            rw [dif_neg hnot]
            refine ⟨nStk.tail, [], p, ⟨by simp, by simp, by simp⟩, ?_⟩
            have hs : tm.step ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
                  mkStk (mkVStk [] [] nStk yRev [] [] (b :: p)) S_M⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk [] [] nStk.tail yRev [] [] p) S_M⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkPref)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
                Option.isSome_some, Option.isSome_none, Bool.false_and, cond_true, cond_false]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | cons bw wt =>
            cases nStk with
            | nil =>
                have hnot : ¬ ((b :: p) <+: (bw :: wt) ∧ (b :: p).length ≤ ([] : List Bool).length) := by simp
                rw [dif_neg hnot]
                refine ⟨[], wt, p, ⟨by simp, by simp, by simp⟩, ?_⟩
                have hs : tm.step ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
                      mkStk (mkVStk [] [] [] yRev (bw :: wt) [] (b :: p)) S_M⟩ =
                    some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                      mkStk (mkVStk [] [] [] yRev wt [] p) S_M⟩ := by
                  change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkPref)) _ _) = _
                  dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
                  erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
                  erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
                  simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
                    Option.isSome_some, Option.getD_some, Option.isSome_none,
                    Bool.and_false, Bool.false_and, cond_true, cond_false]
                  congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
                exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
            | cons nb nt =>
                by_cases hbb : b = bw
                · subst hbb
                  have hs : tm.step ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
                        mkStk (mkVStk [] [] (nb :: nt) yRev (b :: wt) [] (b :: p)) S_M⟩ =
                      some ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
                        mkStk (mkVStk [] [] nt yRev wt [] p) S_M⟩ := by
                    change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkPref)) _ _) = _
                    dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
                    erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
                    erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
                    simp only [List.head?_cons, List.tail_cons, Option.isSome_some,
                      Option.getD_some, beq_self_eq_true, Bool.and_self, cond_true]
                    congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
                  have hih := ih wt nt yRev S_M
                  by_cases hcond : p <+: wt ∧ p.length ≤ nt.length
                  · have hcond' : (b :: p) <+: (b :: wt) ∧ (b :: p).length ≤ (nb :: nt).length := by
                      simp [hcond]
                    rw [dif_pos hcond']
                    rw [dif_pos hcond] at hih
                    have hd1 : (nb :: nt).drop (b :: p).length = nt.drop p.length := by simp
                    have hd2 : (b :: wt).drop (b :: p).length = wt.drop p.length := by simp
                    rw [hd1, hd2]
                    exact evalsToInTime_step hs hih
                  · have hcond' : ¬ ((b :: p) <+: (b :: wt) ∧ (b :: p).length ≤ (nb :: nt).length) := by
                      simpa using hcond
                    rw [dif_neg hcond']
                    rw [dif_neg hcond] at hih
                    rcases hih with ⟨n', w', p', ⟨hn', hw', hp'⟩, hev⟩
                    exact ⟨n', w', p', ⟨by simp; omega, by simp; omega, by simp; omega⟩,
                      evalsToInTime_step hs hev⟩
                · have hnot : ¬ ((b :: p) <+: (bw :: wt) ∧ (b :: p).length ≤ (nb :: nt).length) := by
                    simp [hbb]
                  rw [dif_neg hnot]
                  refine ⟨nt, wt, p, ⟨by simp, by simp, by simp⟩, ?_⟩
                  have hbeq : ((some b : Option Bool) == some bw) = false := by
                    cases b <;> cases bw <;> simp_all
                  have hs : tm.step ⟨some (Sum.inl VLabel.chkPref), (v0, M.initialState),
                        mkStk (mkVStk [] [] (nb :: nt) yRev (bw :: wt) [] (b :: p)) S_M⟩ =
                      some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                        mkStk (mkVStk [] [] nt yRev wt [] p) S_M⟩ := by
                    change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkPref)) _ _) = _
                    dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
                    erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
                    erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
                    simp only [List.head?_cons, List.tail_cons, Option.isSome_some,
                      Option.getD_some, hbeq, Bool.and_false, cond_true, cond_false]
                    congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
                  exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
  -- Phase 8: `chkLen`
  have hchkLen : ∀ (w nStk yRev : List Bool) (S_M : ∀ k, List (M.Γ k)),
      if w.length = nStk.length then
        EvalsToInTime tm.step
          ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
            mkStk (mkVStk [] [] nStk yRev w [] []) S_M⟩
          (some ⟨some (Sum.inr M.main), (v0, M.initialState),
            mkStk (mkVStk [] [] [] yRev [] [] []) S_M⟩)
          (w.length + 1)
      else
        Σ' (n' w' : List Bool),
          PLift (n'.length ≤ nStk.length ∧ w'.length ≤ w.length) ×
          EvalsToInTime tm.step
            ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
              mkStk (mkVStk [] [] nStk yRev w [] []) S_M⟩
            (some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk [] [] n' yRev w' [] []) S_M⟩)
            (w.length + 1) := by
    intro w; induction w with
    | nil =>
        intro nStk yRev S_M
        cases nStk with
        | nil =>
            simp only [↓reduceIte, List.length_nil]
            have hs : tm.step ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] yRev [] [] []) S_M⟩ =
                some ⟨some (Sum.inr M.main), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] yRev [] [] []) S_M⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkLen)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_nil, List.tail_nil, Option.isNone_none, Bool.and_self, cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
        | cons nb nt =>
            simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one, ↓reduceIte]
            refine ⟨nt, [], ⟨by simp, by simp⟩, ?_⟩
            have hs : tm.step ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
                  mkStk (mkVStk [] [] (nb :: nt) yRev [] [] []) S_M⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk [] [] nt yRev [] [] []) S_M⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkLen)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
                Option.isNone_none, Option.isNone_some, Option.isSome_none,
                Bool.and_false, Bool.false_and, cond_false]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons bw wt ih =>
        intro nStk yRev S_M
        cases nStk with
        | nil =>
            simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero, ↓reduceIte]
            refine ⟨[], wt, ⟨by simp, by simp⟩, ?_⟩
            have hs : tm.step ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] yRev (bw :: wt) [] []) S_M⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] yRev wt [] []) S_M⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkLen)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
                Option.isNone_some, Option.isSome_none, Bool.false_and, Bool.and_false, cond_false]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by omega)
        | cons nb nt =>
            have hs : tm.step ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
                  mkStk (mkVStk [] [] (nb :: nt) yRev (bw :: wt) [] []) S_M⟩ =
                some ⟨some (Sum.inl VLabel.chkLen), (v0, M.initialState),
                  mkStk (mkVStk [] [] nt yRev wt [] []) S_M⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.chkLen)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_pRev]; dsimp only [mkStk, mkVStk, Sum.elim]
              simp only [List.head?_cons, List.tail_cons, Option.isNone_some, Option.isSome_some,
                Bool.and_self, cond_false, cond_true]
              congr 1; congr 1; erw [update_mkStk_inl, upd_V_nStk]
            have hih := ih nt yRev S_M
            by_cases hlen : wt.length = nt.length
            · have hlen' : (bw :: wt).length = (nb :: nt).length := by simp [hlen]
              rw [if_pos hlen']
              rw [if_pos hlen] at hih
              exact evalsToInTime_step hs hih
            · have hlen' : (bw :: wt).length ≠ (nb :: nt).length := by simp [hlen]
              rw [if_neg hlen']
              rw [if_neg hlen] at hih
              rcases hih with ⟨n', w', ⟨hn', hw'⟩, hev⟩
              exact ⟨n', w', ⟨by simp; omega, by simp; omega⟩, evalsToInTime_step hs hev⟩
  -- Phase 9: `revY`
  have hrevY : ∀ (xs acc : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl VLabel.revY), (v0, M.initialState),
          mkStk (mkVStk [] [] [] xs [] [] acc) S_M⟩
        (some ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
          mkStk (mkVStk [] [] [] [] [] [] (xs.reverse ++ acc)) S_M⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.revY), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] acc) S_M⟩ =
            some ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] acc) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_yRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc S_M
        have hs : tm.step ⟨some (Sum.inl VLabel.revY), (v0, M.initialState),
              mkStk (mkVStk [] [] [] (x :: xs) [] [] acc) S_M⟩ =
            some ⟨some (Sum.inl VLabel.revY), (v0, M.initialState),
              mkStk (mkVStk [] [] [] xs [] [] (x :: acc)) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl VLabel.revY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; erw [update_mkStk_inl, upd_V_yRev, update_mkStk_inl, upd_V_tmp]; rfl
        have hrest := ih (x :: acc) S_M
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Phase 10: `cmpY`
  have hcmpY : ∀ (y z : List Bool),
      if z = y then
        EvalsToInTime tm.step
          ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
            mkStk (mkVStk [] [] [] [] [] [] y) (haltList M (z.map hf.outputAlphabet.invFun)).stk⟩
          (some ⟨none, (v0, M.initialState),
            mkStk (mkVStk [] [true] [] [] [] [] []) (fun _ => [])⟩)
          (y.length + 1)
      else
        Σ' (y' z' : List Bool),
          PLift (y'.length ≤ y.length ∧ z'.length ≤ z.length) ×
          EvalsToInTime tm.step
            ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] y) (haltList M (z.map hf.outputAlphabet.invFun)).stk⟩
            (some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
              mkStk (mkVStk [] [] [] [] [] [] y') (haltList M (z'.map hf.outputAlphabet.invFun)).stk⟩)
            (y.length + 1) := by
    intro y; induction y with
    | nil =>
        intro z
        cases z with
        | nil =>
            simp only [↓reduceIte, List.length_nil]
            have hhd : (haltList M ([].map hf.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
            have hs : tm.step ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] [] [] [] []) (haltList M ([].map hf.outputAlphabet.invFun)).stk⟩ =
                some ⟨none, (v0, M.initialState),
                  mkStk (mkVStk [] [true] [] [] [] [] []) (fun _ => [])⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.cmpY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
              rw [hhd]
              simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isNone_none,
                Bool.and_self, cond_true]
              congr 1; congr 1
              erw [update_mkStk_inr, update_mkStk_inl, upd_V_out]
              dsimp only [mkStk, mkVStk]
              congr 1
              funext k
              by_cases hk : k = M.k₁
              · subst hk; simp
              · simp [haltList, hk]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
        | cons bz zt =>
            simp only [List.cons_ne_nil, ↓reduceIte]
            refine ⟨[], zt, ⟨by simp, by simp⟩, ?_⟩
            have hhd : (haltList M ((bz :: zt).map hf.outputAlphabet.invFun)).stk M.k₁ =
                hf.outputAlphabet.invFun bz :: zt.map hf.outputAlphabet.invFun := by simp [haltList]
            have hs : tm.step ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] [] [] [] []) (haltList M ((bz :: zt).map hf.outputAlphabet.invFun)).stk⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] [] [] [] []) (haltList M (zt.map hf.outputAlphabet.invFun)).stk⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.cmpY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
              rw [hhd]
              simp only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
                Option.map_some, Option.isNone_none, Option.isNone_some, Option.isSome_none,
                Bool.and_false, Bool.false_and, cond_false]
              congr 1; congr 1
              erw [update_mkStk_inr]
              congr 1
              funext k
              by_cases hk : k = M.k₁
              · subst hk; simp [haltList]
              · simp [haltList, hk]
            exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons by1 yt ih =>
        intro z
        cases z with
        | nil =>
            rw [if_neg (by simp)]
            refine ⟨yt, [], ⟨by simp, by simp⟩, ?_⟩
            have hhd : (haltList M ([].map hf.outputAlphabet.invFun)).stk M.k₁ = [] := by simp [haltList]
            have hs : tm.step ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] [] [] [] (by1 :: yt)) (haltList M ([].map hf.outputAlphabet.invFun)).stk⟩ =
                some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                  mkStk (mkVStk [] [] [] [] [] [] yt) (haltList M ([].map hf.outputAlphabet.invFun)).stk⟩ := by
              change some (TM2.stepAux (tm.m (Sum.inl VLabel.cmpY)) _ _) = _
              dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
              erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
              rw [hhd]
              simp only [List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil,
                Option.map_none, Option.isNone_some, Option.isSome_none, Bool.false_and,
                Bool.and_false, cond_false]
              congr 1; congr 1
              erw [update_mkStk_inr]
              congr 1
              funext k
              by_cases hk : k = M.k₁
              · subst hk; simp [haltList]
              · simp [haltList, hk]
            exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
        | cons bz zt =>
            have hhd : (haltList M ((bz :: zt).map hf.outputAlphabet.invFun)).stk M.k₁ =
                hf.outputAlphabet.invFun bz :: zt.map hf.outputAlphabet.invFun := by simp [haltList]
            have hinv : hf.outputAlphabet (hf.outputAlphabet.invFun bz) = bz :=
              hf.outputAlphabet.right_inv bz
            by_cases hbb : by1 = bz
            · subst hbb
              have hs : tm.step ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                    mkStk (mkVStk [] [] [] [] [] [] (by1 :: yt))
                      (haltList M ((by1 :: zt).map hf.outputAlphabet.invFun)).stk⟩ =
                  some ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                    mkStk (mkVStk [] [] [] [] [] [] yt)
                      (haltList M (zt.map hf.outputAlphabet.invFun)).stk⟩ := by
                change some (TM2.stepAux (tm.m (Sum.inl VLabel.cmpY)) _ _) = _
                dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
                erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
                rw [hhd]
                simp only [List.head?_cons, List.tail_cons, Option.map_some, hinv,
                  Option.isNone_some, Option.isSome_some, beq_self_eq_true,
                  Bool.and_self, cond_false, cond_true]
                congr 1; congr 1
                erw [update_mkStk_inr]
                congr 1
                funext k
                by_cases hk : k = M.k₁
                · subst hk; simp [haltList]
                · simp [haltList, hk]
              have hih := ih zt
              by_cases hzt : zt = yt
              · have heq : by1 :: zt = by1 :: yt := by rw [hzt]
                rw [if_pos heq]
                rw [if_pos hzt] at hih
                exact evalsToInTime_step hs hih
              · have hne : by1 :: zt ≠ by1 :: yt := by simp [hzt]
                rw [if_neg hne]
                rw [if_neg hzt] at hih
                rcases hih with ⟨y', z', ⟨hy', hz'⟩, hev⟩
                exact ⟨y', z', ⟨by simp; omega, by simp; omega⟩, evalsToInTime_step hs hev⟩
            · have hne : bz :: zt ≠ by1 :: yt := by intro h; injection h with h1 _; exact hbb h1.symm
              rw [if_neg hne]
              refine ⟨yt, zt, ⟨by simp, by simp⟩, ?_⟩
              have hbeq : ((some by1 : Option Bool) == some bz) = false := by
                cases by1 <;> cases bz <;> simp_all
              have hs : tm.step ⟨some (Sum.inl VLabel.cmpY), (v0, M.initialState),
                    mkStk (mkVStk [] [] [] [] [] [] (by1 :: yt))
                      (haltList M ((bz :: zt).map hf.outputAlphabet.invFun)).stk⟩ =
                  some ⟨some (Sum.inl VLabel.clrInp), (v0, M.initialState),
                    mkStk (mkVStk [] [] [] [] [] [] yt)
                      (haltList M (zt.map hf.outputAlphabet.invFun)).stk⟩ := by
                change some (TM2.stepAux (tm.m (Sum.inl VLabel.cmpY)) _ _) = _
                dsimp only [tm, TM2.stepAux, mkStk, mkVStk, Sum.elim]
                erw [update_mkStk_inl, upd_V_tmp]; dsimp only [mkStk, mkVStk, Sum.elim]
                rw [hhd]
                simp only [List.head?_cons, List.tail_cons, Option.map_some, hinv,
                  Option.isNone_some, Option.isSome_some, hbeq, Bool.and_false,
                  cond_false]
                congr 1; congr 1
                erw [update_mkStk_inr]
                congr 1
                funext k
                by_cases hk : k = M.k₁
                · subst hk; simp [haltList]
                · simp [haltList, hk]
              exact evalsToInTime_mono (evalsToInTime_step hs (EvalsToInTime.refl _ _)) (by simp)
  -- Assemble polynomial time bound and correctness
  let T : Polynomial ℕ :=
    Polynomial.C 15 * Polynomial.X + Polynomial.C 30 + hf.time + Polynomial.C 2 * hf.outputPoly
  exact
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := fun ⟨q, w⟩ => by
        let N := (encPair (q, w)).length
        have hN : N = q.length + w.length + 1 := by
          simp [N, encPair, List.length_append, List.length_map]
          omega
        have hTval : T.eval N = 15 * N + 30 + hf.time.eval N + 2 * hf.outputPoly.eval N := by
          simp [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
        have hinit : initList tm (List.map (Equiv.refl (Option Bool)).invFun (encPair (q, w))) =
            ⟨some (Sum.inl VLabel.parseU), (v0, M.initialState),
              mkStk (mkVStk (q.map some ++ none :: w.map some) [] [] [] [] [] []) (fun _ => [])⟩ := by
          unfold initList
          congr 1
          funext k
          cases k with
          | inl kv => (cases kv <;> simp [tm, mkStk, mkVStk, encPair, List.append_assoc]); rfl
          | inr km => simp [tm, mkStk]
        have hhalt : ∀ b : Bool,
            haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode b)) =
              ⟨none, (v0, M.initialState),
                mkStk (mkVStk [] [b] [] [] [] [] []) (fun _ => [])⟩ := by
          intro b
          unfold haltList
          congr 1
          funext k
          cases k with
          | inl kv => (cases kv <;> simp [tm, mkStk, mkVStk, bitEncode, toEncoding]); rfl
          | inr km => simp [tm, mkStk]
        have hpU := hparseU q w []
        cases hU : parseUnary q with
        | none =>
            simp only [hU] at hpU
            have hVR : verifR f (q, w) = false := by simp [verifR, decodeQuery, hU]
            have hcl := hclrAll (w.map some) (List.replicate q.length true ++ []) [] [] [] []
              (fun _ => []) (fun _ _ _ => rfl)
            have hchain := evalsToInTime_trans hpU hcl
            rw [← hinit, ← hhalt false] at hchain
            rw [hVR]
            refine evalsToInTime_mono hchain ?_
            change _ ≤ T.eval N
            rw [hTval]
            simp only [List.length_map, List.length_append, List.length_replicate, List.length_nil]
            omega
        | some nr =>
            rcases nr with ⟨n, rest⟩
            simp only [hU] at hpU
            have hUlen := parseUnary_length_le hU
            have hpY := hparseY rest.length rest le_rfl w (List.replicate n true ++ []) []
            cases hY : undelimit rest with
            | none =>
                simp only [hY] at hpY
                rcases hpY with ⟨rem, y', ⟨hbd⟩, hevY⟩
                have hVR : verifR f (q, w) = false := by simp [verifR, decodeQuery, hU, hY]
                have hcl := hclrAll rem (List.replicate n true ++ []) y' [] [] []
                  (fun _ => []) (fun _ _ _ => rfl)
                have hchain := evalsToInTime_trans (evalsToInTime_trans hpU hevY) hcl
                rw [← hinit, ← hhalt false] at hchain
                rw [hVR]
                refine evalsToInTime_mono hchain ?_
                change _ ≤ T.eval N
                rw [hTval]
                simp only [List.length_append, List.length_replicate, List.length_nil] at hbd ⊢
                omega
            | some yp =>
                rcases yp with ⟨y, pref⟩
                simp only [hY] at hpY
                have hYlen := undelimit_length_le hY
                have hdecQ : decodeQuery q = some (n, y, pref) := by
                  simp [decodeQuery, hU, hY]
                have hpP := hparseP pref w (List.replicate n true ++ []) (y.reverse ++ []) []
                have hrW := hreadW w (List.replicate n true ++ []) (y.reverse ++ []) (pref.reverse ++ []) []
                have hrP := hrevP (pref.reverse ++ []) (List.replicate n true ++ []) (y.reverse ++ []) (w.reverse ++ []) []
                have hrW2 := hrevW (w.reverse ++ []) (List.replicate n true ++ []) (y.reverse ++ []) [] ((pref.reverse ++ []).reverse ++ [])
                have hinit_empty : (initList M ([].map hf.inputAlphabet.invFun)).stk = fun _ => [] := by
                  funext k; unfold initList; dsimp only; split_ifs with hk
                  · cases hk; rfl
                  · rfl
                rw [hinit_empty] at hrW2
                simp only [List.append_nil, List.reverse_reverse] at hpU hpY hpP hrW hrP hrW2
                have hpre := evalsToInTime_trans
                  (evalsToInTime_trans
                    (evalsToInTime_trans
                      (evalsToInTime_trans (evalsToInTime_trans hpU hpY) hpP) hrW) hrP) hrW2
                have hSM_init : ∀ k, k ≠ M.k₀ → k ≠ M.k₁ →
                    (initList M (w.map hf.inputAlphabet.invFun)).stk k = [] := by
                  intro k hk0 _; simp [initList, hk0]
                have hSM_init_k0 : ((initList M (w.map hf.inputAlphabet.invFun)).stk M.k₀).length = w.length := by
                  simp [initList]
                have hSM_init_k1 : ((initList M (w.map hf.inputAlphabet.invFun)).stk M.k₁).length ≤ w.length := by
                  by_cases hk : M.k₁ = M.k₀
                  · rw [hk, hSM_init_k0]
                  · simp [initList, hk]
                have hcp := hchkPref pref w (List.replicate n true) y.reverse
                  (initList M (w.map hf.inputAlphabet.invFun)).stk
                by_cases hcond1 : pref <+: w ∧ pref.length ≤ (List.replicate n true).length
                · rw [dif_pos hcond1] at hcp
                  have hpre2 := evalsToInTime_trans hpre hcp
                  have hclen := hchkLen (w.drop pref.length) ((List.replicate n true).drop pref.length)
                    y.reverse (initList M (w.map hf.inputAlphabet.invFun)).stk
                  by_cases hcond2 : (w.drop pref.length).length = ((List.replicate n true).drop pref.length).length
                  · rw [if_pos hcond2] at hclen
                    have hwlen_eq : w.length = n := by
                      have h1 : pref.length ≤ w.length := hcond1.1.length_le
                      have h2 : pref.length ≤ n := by simpa using hcond1.2
                      simp only [List.length_drop, List.length_replicate] at hcond2
                      omega
                    have hpre3 := evalsToInTime_trans hpre2 hclen
                    have hsub : EvalsToInTime tm.step
                        ⟨some (Sum.inr M.main), (v0, M.initialState),
                          mkStk (mkVStk [] [] [] y.reverse [] [] [])
                            (initList M (w.map hf.inputAlphabet.invFun)).stk⟩
                        (some ⟨some (Sum.inl VLabel.revY), (v0, M.initialState),
                          mkStk (mkVStk [] [] [] y.reverse [] [] [])
                            (haltList M ((f w).map hf.outputAlphabet.invFun)).stk⟩)
                        (hf.time.eval w.length) :=
                      FinTM2.evalsToInTime_embed (Γ_H := VΓ) (fun _ => VLabel.revY) tm.m
                        (fun _ => rfl) v0 (mkVStk [] [] [] y.reverse [] [] []) (hf.outputsFun w)
                    have hrY := hrevY y.reverse [] (haltList M ((f w).map hf.outputAlphabet.invFun)).stk
                    simp only [List.reverse_reverse, List.append_nil] at hrY
                    have hpre4 := evalsToInTime_trans (evalsToInTime_trans hpre3 hsub) hrY
                    have hcm := hcmpY y (f w)
                    have htime_mono : hf.time.eval w.length ≤ hf.time.eval N :=
                      poly_eval_mono hf.time (by omega)
                    by_cases hfw : f w = y
                    · rw [if_pos hfw] at hcm
                      have hVR : verifR f (q, w) = true := by
                        simp [verifR, hdecQ, hwlen_eq, hcond1.1, hfw]
                      have hchain := evalsToInTime_trans hpre4 hcm
                      rw [← hinit, ← hhalt true] at hchain
                      rw [hVR]
                      refine evalsToInTime_mono hchain ?_
                      change _ ≤ T.eval N
                      rw [hTval]
                      simp only [List.length_drop, List.length_reverse]
                      omega
                    · rw [if_neg hfw] at hcm
                      rcases hcm with ⟨y', z', ⟨hy', hz'⟩, hevC⟩
                      have hVR : verifR f (q, w) = false := by
                        simp [verifR, hdecQ, hfw]
                      have hSM_halt : ∀ k, k ≠ M.k₀ → k ≠ M.k₁ →
                          (haltList M (z'.map hf.outputAlphabet.invFun)).stk k = [] := by
                        intro k _ hk1; simp [haltList, hk1]
                      have hcl := hclrAll [] [] [] [] [] y'
                        (haltList M (z'.map hf.outputAlphabet.invFun)).stk hSM_halt
                      have hchain := evalsToInTime_trans (evalsToInTime_trans hpre4 hevC) hcl
                      have hfw_len : (f w).length ≤ hf.outputPoly.eval N :=
                        le_trans (hf.output_length_le_outputPoly w)
                          (poly_eval_mono hf.outputPoly (by change w.length ≤ N; omega))
                      have hk1_eq : ((haltList M (z'.map hf.outputAlphabet.invFun)).stk M.k₁).length = z'.length := by
                        simp [haltList]
                      have hk0_le : ((haltList M (z'.map hf.outputAlphabet.invFun)).stk M.k₀).length ≤ z'.length := by
                        by_cases hk : M.k₀ = M.k₁
                        · rw [hk, hk1_eq]
                        · simp [haltList, hk]
                      rw [← hinit, ← hhalt false] at hchain
                      rw [hVR]
                      refine evalsToInTime_mono hchain ?_
                      change _ ≤ T.eval N
                      rw [hTval]
                      simp only [List.length_nil, List.length_drop, List.length_reverse] at *
                      omega
                  · rw [if_neg hcond2] at hclen
                    rcases hclen with ⟨n', w', ⟨hn', hw'⟩, hevL⟩
                    have hwlen_ne : w.length ≠ n := by
                      intro heq
                      apply hcond2
                      simp [heq]
                    have hVR : verifR f (q, w) = false := by
                      simp [verifR, hdecQ, hwlen_ne]
                    have hcl := hclrAll [] n' y.reverse w' [] []
                      (initList M (w.map hf.inputAlphabet.invFun)).stk hSM_init
                    have hchain := evalsToInTime_trans (evalsToInTime_trans hpre2 hevL) hcl
                    rw [← hinit, ← hhalt false] at hchain
                    rw [hVR]
                    refine evalsToInTime_mono hchain ?_
                    change _ ≤ T.eval N
                    rw [hTval]
                    simp only [List.length_nil, List.length_drop, List.length_replicate,
                      List.length_reverse] at *
                    omega
                · rw [dif_neg hcond1] at hcp
                  rcases hcp with ⟨n', w', p', ⟨hn', hw', hp'⟩, hevP⟩
                  have hVR : verifR f (q, w) = false := by
                    simp only [verifR, hdecQ, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    left
                    by_cases hlen : w.length = n
                    · right
                      intro hpref
                      apply hcond1
                      refine ⟨hpref, ?_⟩
                      rw [List.length_replicate, ← hlen]
                      exact hpref.length_le
                    · left; exact hlen
                  have hcl := hclrAll [] n' y.reverse w' [] p'
                    (initList M (w.map hf.inputAlphabet.invFun)).stk hSM_init
                  have hchain := evalsToInTime_trans (evalsToInTime_trans hpre hevP) hcl
                  rw [← hinit, ← hhalt false] at hchain
                  rw [hVR]
                  refine evalsToInTime_mono hchain ?_
                  change _ ≤ T.eval N
                  rw [hTval]
                  simp only [List.length_nil, List.length_replicate, List.length_reverse] at *
                  omega }

/-- The prefix-extension verifier `verifR f` is polynomial-time computable whenever `f` is. -/
theorem isPolyTime_verifR {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f)) :
    IsPolyTime (verifR f) := by
  rcases hf with ⟨hf⟩
  exact TM2ComputableInPolyTime.comp decodePairTM (verifRawTM hf)

/-- For any polynomial-time computable `f : List Bool → List Bool`, its prefix-extension language
`prefixLang f` lies in `NP`. -/
theorem prefixLang_mem_NP {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) id f)) :
    prefixLang f ∈ NP := by
  refine ⟨Polynomial.X, verifR f, isPolyTime_verifR hf, fun q => ?_⟩
  simp only [Polynomial.eval_X]
  exact prefixLang_iff f q

end Verifier

section Inverter

/-! ### Section 4: Adaptive Prefix-Search Inverter and Search-to-Decision (`R4.H2`) -/

/-- Iterative prefix-search witness recovery using decision oracle `L` for `k` remaining bits. -/
def invertAux (L : DecisionProblem) (n : ℕ) (y : List Bool) : ℕ → List Bool → List Bool
  | 0, pref => pref
  | k + 1, pref => invertAux L n y k (pref ++ [L (encodeQuery n y (pref ++ [true]))])

/-- Prefix-search inverter `ℕ × List Bool × List Bool → List Bool` parameterized by oracle `L`. -/
def invertFn (L : DecisionProblem) (p : ℕ × List Bool × List Bool) : List Bool :=
  invertAux L p.1 p.2.1 p.1 []

lemma invertAux_length (L : DecisionProblem) (n : ℕ) (y : List Bool) :
    ∀ (k : ℕ) (pref : List Bool), (invertAux L n y k pref).length = pref.length + k
  | 0, pref => by simp [invertAux]
  | k + 1, pref => by
      simp only [invertAux, invertAux_length, List.length_append, List.length_singleton]
      omega

/-- Correctness invariant of prefix search: whenever a length-`n` preimage extending `pref` exists,
`invertAux (prefixLang f)` recovers a valid length-`n` preimage of `y`. -/
theorem invertAux_correct (f : List Bool → List Bool) (n : ℕ) (y : List Bool) :
    ∀ (k : ℕ) (pref : List Bool),
      pref.length + k = n →
      (∃ x : List Bool, x.length = n ∧ pref <+: x ∧ f x = y) →
      f (invertAux (prefixLang f) n y k pref) = y
  | 0, pref, hlen, ⟨x, hxlen, hpref, hfx⟩ => by
      simp only [invertAux]
      rcases hpref with ⟨t, rfl⟩
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at hxlen; omega)
      subst ht
      simpa using hfx
  | k + 1, pref, hlen, ⟨x, hxlen, hpref, hfx⟩ => by
      simp only [invertAux]
      apply invertAux_correct f n y k (pref ++ [prefixLang f (encodeQuery n y (pref ++ [true]))])
        (by simp; omega)
      cases hb : prefixLang f (encodeQuery n y (pref ++ [true])) with
      | true =>
          exact (prefixLang_encodeQuery_iff f n y (pref ++ [true])).mp hb
      | false =>
          rcases hpref with ⟨t, rfl⟩
          cases t with
          | nil =>
              simp only [List.append_nil] at hxlen
              omega
          | cons bit rest =>
              cases bit with
              | true =>
                  have htrue : prefixLang f (encodeQuery n y (pref ++ [true])) = true :=
                    (prefixLang_encodeQuery_iff f n y (pref ++ [true])).mpr
                      ⟨pref ++ true :: rest, hxlen, ⟨rest, by simp [List.append_assoc]⟩, hfx⟩
                  rw [htrue] at hb
                  exact Bool.noConfusion hb
              | false =>
                  exact ⟨pref ++ false :: rest, hxlen, ⟨rest, by simp [List.append_assoc]⟩, hfx⟩

private inductive IStack
  | inp | out | rem | nOrig | yRev | prefRev | tmp
  deriving DecidableEq

private instance : Fintype IStack where
  elems := {.inp, .out, .rem, .nOrig, .yRev, .prefRev, .tmp}
  complete := by intro x; cases x <;> simp

private abbrev IΓ : IStack → Type
  | .inp => Option Bool
  | .out => Bool
  | .rem => Bool
  | .nOrig => Bool
  | .yRev => Bool
  | .prefRev => Bool
  | .tmp => Bool

private def mkIStk (inp : List (Option Bool)) (out rem nOrig yRev prefRev tmp : List Bool) :
    ∀ k : IStack, List (IΓ k)
  | .inp => inp
  | .out => out
  | .rem => rem
  | .nOrig => nOrig
  | .yRev => yRev
  | .prefRev => prefRev
  | .tmp => tmp

private lemma upd_I_inp (a a' : List (Option Bool)) (b c d e f g : List Bool) :
    Function.update (mkIStk a b c d e f g) .inp a' = mkIStk a' b c d e f g := by
  funext k; cases k <;> rfl

private lemma upd_I_out (a : List (Option Bool)) (b b' c d e f g : List Bool) :
    Function.update (mkIStk a b c d e f g) .out b' = mkIStk a b' c d e f g := by
  funext k; cases k <;> rfl

private lemma upd_I_rem (a : List (Option Bool)) (b c c' d e f g : List Bool) :
    Function.update (mkIStk a b c d e f g) .rem c' = mkIStk a b c' d e f g := by
  funext k; cases k <;> rfl

private lemma upd_I_nOrig (a : List (Option Bool)) (b c d d' e f g : List Bool) :
    Function.update (mkIStk a b c d e f g) .nOrig d' = mkIStk a b c d' e f g := by
  funext k; cases k <;> rfl

private lemma upd_I_yRev (a : List (Option Bool)) (b c d e e' f g : List Bool) :
    Function.update (mkIStk a b c d e f g) .yRev e' = mkIStk a b c d e' f g := by
  funext k; cases k <;> rfl

private lemma upd_I_prefRev (a : List (Option Bool)) (b c d e f f' g : List Bool) :
    Function.update (mkIStk a b c d e f g) .prefRev f' = mkIStk a b c d e f' g := by
  funext k; cases k <;> rfl

private lemma upd_I_tmp (a : List (Option Bool)) (b c d e f g g' : List Bool) :
    Function.update (mkIStk a b c d e f g) .tmp g' = mkIStk a b c d e f g' := by
  funext k; cases k <;> rfl

private inductive ILabel
  | parseN | parseY | clrR | loop | cpPref | rstPref | cpY | rstY | cpN | rstN
  | afterOracle | clrN | clrY | revOut
  deriving DecidableEq

private instance : Fintype ILabel where
  elems := {.parseN, .parseY, .clrR, .loop, .cpPref, .rstPref, .cpY, .rstY, .cpN, .rstN,
    .afterOracle, .clrN, .clrY, .revOut}
  complete := by intro x; cases x <;> simp

/-- Polynomial-time adaptive prefix-search `FinTM2` embedding a polynomial-time prefix-query
oracle `horacle` via `FinTM2.evalsToInTime_embed`. -/
private noncomputable def inverterTM {L : DecisionProblem}
    (horacle : TM2ComputableInPolyTime r4Enc bitEncode
      (fun p : ℕ × List Bool × List Bool => L (encodeQuery p.1 p.2.1 p.2.2))) :
    TM2ComputableInPolyTime r4Enc id (invertFn L) := by
  let M : FinTM2 := horacle.tm
  have : Fintype M.K := M.kFin
  have : Fintype M.Λ := M.ΛFin
  have : Fintype M.σ := M.σFin
  let tm : FinTM2 :=
    { K := IStack ⊕ M.K
      k₀ := Sum.inl IStack.inp
      k₁ := Sum.inl IStack.out
      Γ := Sum.elim IΓ M.Γ
      Λ := ILabel ⊕ M.Λ
      main := Sum.inl ILabel.parseN
      σ := Option (Option Bool) × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      m := fun l => match l with
        | Sum.inr lm => FinTM2.embedStmt (Γ_H := IΓ) (fun _ => ILabel.afterOracle) (M.m lm)
        | Sum.inl .parseN =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .rem) (fun _ => true)
                  (.push (.inl .nOrig) (fun _ => true)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseN))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseY)))
        | Sum.inl .parseY =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .yRev) (fun s => (s.1.getD none).getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .parseY)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrR)))
        | Sum.inl .clrR =>
            .pop (.inl .inp) (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrR))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | Sum.inl .loop =>
            .pop (.inl .rem) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inr M.k₀) (fun _ => horacle.inputAlphabet.invFun (some true))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpPref)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrN)))
        | Sum.inl .cpPref =>
            .pop (.inl .prefRev) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .tmp) (fun s => (s.1.getD none).getD false)
                  (.push (.inr M.k₀)
                    (fun s => horacle.inputAlphabet.invFun (some ((s.1.getD none).getD false)))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpPref))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstPref)))
        | Sum.inl .rstPref =>
            .pop (.inl .tmp) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .prefRev) (fun s => (s.1.getD none).getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstPref)))
                (.push (.inr M.k₀) (fun _ => horacle.inputAlphabet.invFun none)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpY))))
        | Sum.inl .cpY =>
            .pop (.inl .yRev) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .tmp) (fun s => (s.1.getD none).getD false)
                  (.push (.inr M.k₀)
                    (fun s => horacle.inputAlphabet.invFun (some ((s.1.getD none).getD false)))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpY))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstY)))
        | Sum.inl .rstY =>
            .pop (.inl .tmp) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .yRev) (fun s => (s.1.getD none).getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstY)))
                (.push (.inr M.k₀) (fun _ => horacle.inputAlphabet.invFun none)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpN))))
        | Sum.inl .cpN =>
            .pop (.inl .nOrig) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .tmp) (fun s => (s.1.getD none).getD false)
                  (.push (.inr M.k₀) (fun _ => horacle.inputAlphabet.invFun (some true))
                    (.load (fun s => (none, s.2)) (.goto fun _ => .inl .cpN))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstN)))
        | Sum.inl .rstN =>
            .pop (.inl .tmp) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .nOrig) (fun s => (s.1.getD none).getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .rstN)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inr M.main)))
        | Sum.inl .afterOracle =>
            .pop (.inr M.k₁) (fun s o => (some (o.map horacle.outputAlphabet), s.2))
              (.push (.inl .prefRev) (fun s => (s.1.getD none).getD false)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .loop)))
        | Sum.inl .clrN =>
            .pop (.inl .nOrig) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrN))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrY)))
        | Sum.inl .clrY =>
            .pop (.inl .yRev) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .clrY))
                (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
        | Sum.inl .revOut =>
            .pop (.inl .prefRev) (fun s o => (some o, s.2))
              (.branch (fun s => (s.1.getD none).isSome)
                (.push (.inl .out) (fun s => (s.1.getD none).getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .inl .revOut)))
                (.load (fun s => (none, s.2)) .halt)) }
  -- Parsing phase: `parseN`, `parseY`, `clrR`
  have hparseN : ∀ (n : ℕ) (rest : List (Option Bool)) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.parseN), (none, M.initialState),
          mkStk (mkIStk (List.replicate n (some true) ++ none :: rest) [] acc acc [] [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
          mkStk (mkIStk rest [] (List.replicate n true ++ acc) (List.replicate n true ++ acc) [] [] [])
            (fun _ => [])⟩)
        (n + 1) := by
    intro n; induction n with
    | zero =>
        intro rest acc
        have hs : tm.step ⟨some (Sum.inl ILabel.parseN), (none, M.initialState),
              mkStk (mkIStk (none :: rest) [] acc acc [] [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
              mkStk (mkIStk rest [] acc acc [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.parseN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro rest acc
        have hs : tm.step ⟨some (Sum.inl ILabel.parseN), (none, M.initialState),
              mkStk (mkIStk (some true :: (List.replicate n (some true) ++ none :: rest)) [] acc acc [] [] [])
                (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.parseN), (none, M.initialState),
              mkStk (mkIStk (List.replicate n (some true) ++ none :: rest) [] (true :: acc) (true :: acc) [] [] [])
                (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.parseN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_inp, update_mkStk_inl, upd_I_rem, update_mkStk_inl, upd_I_nOrig]
          rfl
        have hrest := ih rest (true :: acc)
        have hEq : List.replicate n true ++ true :: acc = List.replicate (n + 1) true ++ acc := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  have hparseY : ∀ (y : List Bool) (rest : List (Option Bool)) (rem nOrig acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
          mkStk (mkIStk (y.map some ++ none :: rest) [] rem nOrig acc [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
          mkStk (mkIStk rest [] rem nOrig (y.reverse ++ acc) [] []) (fun _ => [])⟩)
        (y.length + 1) := by
    intro y; induction y with
    | nil =>
        intro rest rem nOrig acc
        have hs : tm.step ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
              mkStk (mkIStk (none :: rest) [] rem nOrig acc [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
              mkStk (mkIStk rest [] rem nOrig acc [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.parseY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons b y ih =>
        intro rest rem nOrig acc
        have hs : tm.step ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
              mkStk (mkIStk (some b :: (y.map some ++ none :: rest)) [] rem nOrig acc [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.parseY), (none, M.initialState),
              mkStk (mkIStk (y.map some ++ none :: rest) [] rem nOrig (b :: acc) [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.parseY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_inp, update_mkStk_inl, upd_I_yRev]; rfl
        have hrest := ih rest rem nOrig (b :: acc)
        have hEq : y.reverse ++ b :: acc = (b :: y).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  have hclrR : ∀ (r : List (Option Bool)) (rem nOrig yRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
          mkStk (mkIStk r [] rem nOrig yRev [] []) (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig yRev [] []) (fun _ => [])⟩)
        (r.length + 1) := by
    intro r; induction r with
    | nil =>
        intro rem nOrig yRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrR)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_inp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem nOrig yRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
              mkStk (mkIStk (x :: xs) [] rem nOrig yRev [] []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrR), (none, M.initialState),
              mkStk (mkIStk xs [] rem nOrig yRev [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrR)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_inp]
        exact evalsToInTime_step hs (ih rem nOrig yRev)
  -- Oracle-input preparation helpers: `cpPref`, `rstPref`, `cpY`, `rstY`, `cpN`, `rstN`
  have hcpPref : ∀ (xs rem nOrig yRev tmp : List Bool) (accM : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.cpPref), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig yRev xs tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig yRev [] (xs.reverse ++ tmp))
            (initList M ((xs.reverse.map some ++ accM).map horacle.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem nOrig yRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev [] tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev [] tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpPref)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_prefRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem nOrig yRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev (x :: xs) tmp)
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.cpPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev xs (x :: tmp))
                (initList M ((some x :: accM).map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpPref)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_prefRev, update_mkStk_inl, upd_I_tmp, update_mkStk_inr]
          dsimp only [mkStk, mkIStk]
          congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih rem nOrig yRev (x :: tmp) (some x :: accM)
        have hEq1 : xs.reverse ++ x :: tmp = (x :: xs).reverse ++ tmp := by simp
        have hEq2 : xs.reverse.map some ++ some x :: accM = (x :: xs).reverse.map some ++ accM := by
          simp [List.append_assoc]
        rw [hEq1, hEq2] at hrest
        exact evalsToInTime_step hs hrest
  have hrstPref : ∀ (xs rem nOrig yRev acc : List Bool) (accM : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig yRev acc xs) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig yRev (xs.reverse ++ acc) [])
            (initList M ((none :: accM).map horacle.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem nOrig yRev acc accM
        have hs : tm.step ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev acc []) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev acc [])
                (initList M ((none :: accM).map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstPref)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_tmp, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem nOrig yRev acc accM
        have hs : tm.step ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev acc (x :: xs))
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.rstPref), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig yRev (x :: acc) xs)
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstPref)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_tmp, update_mkStk_inl, upd_I_prefRev]; rfl
        have hrest := ih rem nOrig yRev (x :: acc) accM
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  have hcpY : ∀ (xs rem nOrig prefRev tmp : List Bool) (accM : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig xs prefRev tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig [] prefRev (xs.reverse ++ tmp))
            (initList M ((xs.reverse.map some ++ accM).map horacle.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem nOrig prefRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig [] prefRev tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig [] prefRev tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_yRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem nOrig prefRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig (x :: xs) prefRev tmp)
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.cpY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig xs prefRev (x :: tmp))
                (initList M ((some x :: accM).map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_yRev, update_mkStk_inl, upd_I_tmp, update_mkStk_inr]
          dsimp only [mkStk, mkIStk]
          congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih rem nOrig prefRev (x :: tmp) (some x :: accM)
        have hEq1 : xs.reverse ++ x :: tmp = (x :: xs).reverse ++ tmp := by simp
        have hEq2 : xs.reverse.map some ++ some x :: accM = (x :: xs).reverse.map some ++ accM := by
          simp [List.append_assoc]
        rw [hEq1, hEq2] at hrest
        exact evalsToInTime_step hs hrest
  have hrstY : ∀ (xs rem nOrig acc prefRev : List Bool) (accM : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig acc prefRev xs) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
          mkStk (mkIStk [] [] rem nOrig (xs.reverse ++ acc) prefRev [])
            (initList M ((none :: accM).map horacle.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem nOrig acc prefRev accM
        have hs : tm.step ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig acc prefRev []) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig acc prefRev [])
                (initList M ((none :: accM).map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_tmp, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1
          funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem nOrig acc prefRev accM
        have hs : tm.step ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig acc prefRev (x :: xs))
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.rstY), (none, M.initialState),
              mkStk (mkIStk [] [] rem nOrig (x :: acc) prefRev xs)
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_tmp, update_mkStk_inl, upd_I_yRev]; rfl
        have hrest := ih rem nOrig (x :: acc) prefRev accM
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  have hcpN : ∀ (k : ℕ) (rem yRev prefRev tmp : List Bool) (accM : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
          mkStk (mkIStk [] [] rem (List.replicate k true) yRev prefRev tmp)
            (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩
        (some ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
          mkStk (mkIStk [] [] rem [] yRev prefRev (List.replicate k true ++ tmp))
            (initList M ((List.replicate k (some true) ++ accM).map horacle.inputAlphabet.invFun)).stk⟩)
        (k + 1) := by
    intro k; induction k with
    | zero =>
        intro rem yRev prefRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
              mkStk (mkIStk [] [] rem [] yRev prefRev tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
              mkStk (mkIStk [] [] rem [] yRev prefRev tmp) (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_nOrig]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro rem yRev prefRev tmp accM
        have hs : tm.step ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
              mkStk (mkIStk [] [] rem (true :: List.replicate k true) yRev prefRev tmp)
                (initList M (accM.map horacle.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.cpN), (none, M.initialState),
              mkStk (mkIStk [] [] rem (List.replicate k true) yRev prefRev (true :: tmp))
                (initList M ((some true :: accM).map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.cpN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_nOrig, update_mkStk_inl, upd_I_tmp, update_mkStk_inr]
          dsimp only [mkStk, mkIStk]
          congr 1
          funext j
          by_cases hj : j = M.k₀
          · subst hj; simp [initList]
          · simp [initList, hj]
        have hrest := ih rem yRev prefRev (true :: tmp) (some true :: accM)
        have hEq1 : List.replicate k true ++ true :: tmp = List.replicate (k + 1) true ++ tmp := by
          simp [List.replicate_succ', List.append_assoc]
        have hEq2 : List.replicate k (some true) ++ some true :: accM =
            List.replicate (k + 1) (some true) ++ accM := by
          simp [List.replicate_succ', List.append_assoc]
        rw [hEq1, hEq2] at hrest
        exact evalsToInTime_step hs hrest
  have hrstN : ∀ (xs rem acc yRev prefRev : List Bool) (S_M : ∀ k, List (M.Γ k)),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
          mkStk (mkIStk [] [] rem acc yRev prefRev xs) S_M⟩
        (some ⟨some (Sum.inr M.main), (none, M.initialState),
          mkStk (mkIStk [] [] rem (xs.reverse ++ acc) yRev prefRev []) S_M⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem acc yRev prefRev S_M
        have hs : tm.step ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
              mkStk (mkIStk [] [] rem acc yRev prefRev []) S_M⟩ =
            some ⟨some (Sum.inr M.main), (none, M.initialState),
              mkStk (mkIStk [] [] rem acc yRev prefRev []) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_tmp]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro rem acc yRev prefRev S_M
        have hs : tm.step ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
              mkStk (mkIStk [] [] rem acc yRev prefRev (x :: xs)) S_M⟩ =
            some ⟨some (Sum.inl ILabel.rstN), (none, M.initialState),
              mkStk (mkIStk [] [] rem (x :: acc) yRev prefRev xs) S_M⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.rstN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_tmp, update_mkStk_inl, upd_I_nOrig]; rfl
        have hrest := ih rem (x :: acc) yRev prefRev S_M
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  -- Adaptive loop over `k` remaining bits
  have hloop : ∀ (n : ℕ) (y : List Bool) (k : ℕ) (pref : List Bool),
      pref.length + k = n →
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
          mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
            (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
          mkStk (mkIStk [] [] [] (List.replicate n true) y.reverse (invertAux L n y k pref).reverse [])
            (fun _ => [])⟩)
        (k * (4 * n + 2 * y.length + 10 + horacle.time.eval (2 * n + y.length + 3)) + 1) := by
    intro n y k
    induction k with
    | zero =>
        intro pref _
        simp only [List.replicate_zero, invertAux, Nat.zero_mul, Nat.zero_add]
        have hs : tm.step ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
              mkStk (mkIStk [] [] [] (List.replicate n true) y.reverse pref.reverse []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
              mkStk (mkIStk [] [] [] (List.replicate n true) y.reverse pref.reverse []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_rem]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | succ k ih =>
        intro pref hlen
        -- 1. Pop one bit from `rem` and seed `M.k₀` with `[some true]`
        have hs1 : tm.step ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
              mkStk (mkIStk [] [] (true :: List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
                (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.cpPref), (none, M.initialState),
              mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
                (initList M ([some true].map horacle.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.loop)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkStk_inl, upd_I_rem, update_mkStk_inr]
          dsimp only [mkStk]
          congr 1
          funext j
          by_cases hj : j = M.k₀
          · subst hj; simp [initList]
          · simp [initList, hj]
        -- 2. Prepare `r4Enc (n, y, pref ++ [true])` onto `M.k₀`
        have hc1 := hcpPref pref.reverse (List.replicate k true) (List.replicate n true) y.reverse [] [some true]
        simp only [List.reverse_reverse, List.append_nil] at hc1
        have hr1 := hrstPref pref (List.replicate k true) (List.replicate n true) y.reverse []
          (pref.map some ++ [some true])
        simp only [List.append_nil] at hr1
        have hc2 := hcpY y.reverse (List.replicate k true) (List.replicate n true) pref.reverse []
          (none :: (pref.map some ++ [some true]))
        simp only [List.reverse_reverse, List.append_nil] at hc2
        have hr2 := hrstY y (List.replicate k true) (List.replicate n true) [] pref.reverse
          (y.map some ++ none :: (pref.map some ++ [some true]))
        simp only [List.append_nil] at hr2
        have hc3 := hcpN n (List.replicate k true) y.reverse pref.reverse []
          (none :: (y.map some ++ none :: (pref.map some ++ [some true])))
        simp only [List.append_nil] at hc3
        have hr3 := hrstN (List.replicate n true) (List.replicate k true) [] y.reverse pref.reverse
          (initList M ((List.replicate n (some true) ++
            none :: (y.map some ++ none :: (pref.map some ++ [some true]))).map horacle.inputAlphabet.invFun)).stk
        simp only [List.reverse_replicate, List.append_nil] at hr3
        have hr4_eq : List.replicate n (some true) ++
            none :: (y.map some ++ none :: (pref.map some ++ [some true])) =
            r4Enc (n, y, pref ++ [true]) := by
          simp [r4Enc, List.append_assoc]
        rw [hr4_eq] at hc3 hr3
        -- 3. Call embedded `horacle.tm`
        let ans := L (encodeQuery n y (pref ++ [true]))
        have hsub : EvalsToInTime tm.step
            ⟨some (Sum.inr M.main), (none, M.initialState),
              mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
                (initList M ((r4Enc (n, y, pref ++ [true])).map horacle.inputAlphabet.invFun)).stk⟩
            (some ⟨some (Sum.inl ILabel.afterOracle), (none, M.initialState),
              mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
                (haltList M ((bitEncode ans).map horacle.outputAlphabet.invFun)).stk⟩)
            (horacle.time.eval (r4Enc (n, y, pref ++ [true])).length) :=
          FinTM2.evalsToInTime_embed (Γ_H := IΓ) (fun _ => ILabel.afterOracle) tm.m
            (fun _ => rfl) none
            (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
            (horacle.outputsFun (n, y, pref ++ [true]))
        -- 4. Pop `ans` from `M.k₁` and push onto `prefRev`
        have hhd : (haltList M ((bitEncode ans).map horacle.outputAlphabet.invFun)).stk M.k₁ =
            [horacle.outputAlphabet.invFun ans] := by
          simp [haltList, bitEncode, toEncoding]
        have hinv : horacle.outputAlphabet (horacle.outputAlphabet.invFun ans) = ans :=
          horacle.outputAlphabet.right_inv ans
        have hs2 : tm.step ⟨some (Sum.inl ILabel.afterOracle), (none, M.initialState),
              mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse pref.reverse [])
                (haltList M ((bitEncode ans).map horacle.outputAlphabet.invFun)).stk⟩ =
            some ⟨some (Sum.inl ILabel.loop), (none, M.initialState),
              mkStk (mkIStk [] [] (List.replicate k true) (List.replicate n true) y.reverse
                (pref ++ [ans]).reverse [])
                (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.afterOracle)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim]
          rw [hhd]
          simp only [List.head?_cons, List.tail_cons, Option.map_some, hinv, Option.getD_some]
          congr 1; congr 1
          erw [update_mkStk_inr, update_mkStk_inl, upd_I_prefRev]
          dsimp only [mkStk, mkIStk]
          congr 1
          · simp
          · funext j
            by_cases hj : j = M.k₁
            · subst hj; simp
            · simp [haltList, hj]
        -- 5. Chain one full iteration + recursive call `ih`
        have hih := ih (pref ++ [ans]) (by simp; omega)
        have hiter := evalsToInTime_step hs1
          (evalsToInTime_trans
            (evalsToInTime_trans
              (evalsToInTime_trans
                (evalsToInTime_trans
                  (evalsToInTime_trans
                    (evalsToInTime_trans (evalsToInTime_trans hc1 hr1) hc2) hr2) hc3) hr3) hsub)
            (evalsToInTime_step hs2 hih))
        have hqlen : (r4Enc (n, y, pref ++ [true])).length ≤ 2 * n + y.length + 3 := by
          simp only [r4Enc, List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, List.length_map]
          omega
        have hqmono : horacle.time.eval (r4Enc (n, y, pref ++ [true])).length ≤
            horacle.time.eval (2 * n + y.length + 3) :=
          poly_eval_mono horacle.time hqlen
        simp only [List.replicate_succ, invertAux]
        refine evalsToInTime_mono hiter ?_
        simp only [List.length_reverse, List.length_replicate]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  -- Cleanup & output reversal: `clrN`, `clrY`, `revOut`
  have hclrN : ∀ (xs yRev prefRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
          mkStk (mkIStk [] [] [] xs yRev prefRev []) (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
          mkStk (mkIStk [] [] [] [] yRev prefRev []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro yRev prefRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] yRev prefRev []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] yRev prefRev []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_nOrig]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro yRev prefRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
              mkStk (mkIStk [] [] [] (x :: xs) yRev prefRev []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrN), (none, M.initialState),
              mkStk (mkIStk [] [] [] xs yRev prefRev []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrN)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_nOrig]
        exact evalsToInTime_step hs (ih yRev prefRev)
  have hclrY : ∀ (xs prefRev : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
          mkStk (mkIStk [] [] [] [] xs prefRev []) (fun _ => [])⟩
        (some ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
          mkStk (mkIStk [] [] [] [] [] prefRev []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro prefRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] [] prefRev []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] [] prefRev []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_yRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro prefRev
        have hs : tm.step ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] (x :: xs) prefRev []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.clrY), (none, M.initialState),
              mkStk (mkIStk [] [] [] [] xs prefRev []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.clrY)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_yRev]
        exact evalsToInTime_step hs (ih prefRev)
  have hrevOut : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
          mkStk (mkIStk [] acc [] [] [] xs []) (fun _ => [])⟩
        (some ⟨none, (none, M.initialState),
          mkStk (mkIStk [] (xs.reverse ++ acc) [] [] [] [] []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
        intro acc
        have hs : tm.step ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
              mkStk (mkIStk [] acc [] [] [] [] []) (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState),
              mkStk (mkIStk [] acc [] [] [] [] []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_nil, List.tail_nil]
          simp only [Option.getD_some, Option.isSome_none, cond_false]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_prefRev]
        exact evalsToInTime_step hs (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hs : tm.step ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
              mkStk (mkIStk [] acc [] [] [] (x :: xs) []) (fun _ => [])⟩ =
            some ⟨some (Sum.inl ILabel.revOut), (none, M.initialState),
              mkStk (mkIStk [] (x :: acc) [] [] [] xs []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m (Sum.inl ILabel.revOut)) _ _) = _
          dsimp only [tm, TM2.stepAux, mkStk, mkIStk, Sum.elim, List.head?_cons, List.tail_cons]
          simp only [Option.getD_some, Option.isSome_some, cond_true]
          congr 1; congr 1; erw [update_mkStk_inl, upd_I_prefRev, update_mkStk_inl, upd_I_out]; rfl
        have hrest := ih (x :: acc)
        have hEq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hEq] at hrest
        exact evalsToInTime_step hs hrest
  let T : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 10 +
      Polynomial.X * horacle.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  exact
    { tm := tm
      inputAlphabet := Equiv.refl (Option Bool)
      outputAlphabet := Equiv.refl Bool
      time := T
      outputsFun := fun ⟨n, y, r⟩ => by
        let N := (r4Enc (n, y, r)).length
        have hN : N = n + y.length + r.length + 2 := by
          simp only [N, r4Enc, List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, List.length_map]
          omega
        have hinit : initList tm (List.map (Equiv.refl (Option Bool)).invFun (r4Enc (n, y, r))) =
            ⟨some (Sum.inl ILabel.parseN), (none, M.initialState),
              mkStk (mkIStk (List.replicate n (some true) ++ none :: (y.map some ++ none :: r.map some))
                [] [] [] [] [] []) (fun _ => [])⟩ := by
          unfold initList
          congr 1
          funext k
          cases k with
          | inl ki => (cases ki <;> simp [tm, mkStk, mkIStk, r4Enc, List.append_assoc]); rfl
          | inr km => simp [tm, mkStk]
        have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (invertFn L (n, y, r))) =
            ⟨none, (none, M.initialState),
              mkStk (mkIStk [] (invertAux L n y n []) [] [] [] [] []) (fun _ => [])⟩ := by
          unfold haltList
          congr 1
          funext k
          cases k with
          | inl ki => (cases ki <;> simp [tm, mkStk, mkIStk, invertFn]); rfl
          | inr km => simp [tm, mkStk]
        have h1 := hparseN n (y.map some ++ none :: r.map some) []
        have h2 := hparseY y (r.map some) (List.replicate n true) (List.replicate n true) []
        have h3 := hclrR (r.map some) (List.replicate n true) (List.replicate n true) y.reverse
        have h4 := hloop n y n [] (by simp)
        have h5 := hclrN (List.replicate n true) y.reverse (invertAux L n y n []).reverse
        have h6 := hclrY y.reverse (invertAux L n y n []).reverse
        have h7 := hrevOut (invertAux L n y n []).reverse []
        simp only [List.append_nil, List.reverse_reverse] at h1 h2 h3 h4 h5 h6 h7
        have hchain := evalsToInTime_trans
          (evalsToInTime_trans
            (evalsToInTime_trans
              (evalsToInTime_trans
                (evalsToInTime_trans (evalsToInTime_trans h1 h2) h3) h4) h5) h6) h7
        rw [← hinit, ← hhalt] at hchain
        refine evalsToInTime_mono hchain ?_
        change _ ≤ T.eval N
        have hTval : T.eval N =
            6 * N ^ 2 + 15 * N + 10 + N * horacle.time.eval (2 * N + 3) := by
          simp [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_comp]
        rw [hTval]
        have hqmono : horacle.time.eval (2 * n + y.length + 3) ≤ horacle.time.eval (2 * N + 3) :=
          poly_eval_mono horacle.time (by omega)
        have hmul1 : n * horacle.time.eval (2 * n + y.length + 3) ≤
            N * horacle.time.eval (2 * N + 3) :=
          Nat.mul_le_mul (by omega) hqmono
        have hmul2 : n * (4 * n + 2 * y.length + 10) ≤ 6 * N ^ 2 + 10 * N := by
          have h42 : 4 * n + 2 * y.length ≤ 6 * N := by omega
          have h1 : n * (4 * n + 2 * y.length) ≤ N * (6 * N) :=
            Nat.mul_le_mul (by omega) h42
          nlinarith
        have hinvlen : (invertAux L n y n []).length = n := by
          simpa using invertAux_length L n y n []
        simp only [List.length_map, List.length_replicate, List.length_reverse, hinvlen]
        have hdist :
            n * (4 * n + 2 * y.length + 10 + horacle.time.eval (2 * n + y.length + 3)) =
              n * (4 * n + 2 * y.length + 10) + n * horacle.time.eval (2 * n + y.length + 3) :=
          Nat.mul_add _ _ _
        omega }

/-- **Search-to-Decision Theorem (`P = NP` implies worst-case inversion of all poly-time functions):**
If every language in `NP` is decidable in polynomial time, then every polynomial-time computable
function `f : List Bool → List Bool` admits a polynomial-time worst-case inverter (given the
preimage length `n` in unary and target `y = f(x)`). -/
theorem search_to_decision_r4_h2 :
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
      ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
        ∃ invert : ℕ × List Bool × List Bool → List Bool,
          Nonempty (TM2ComputableInPolyTime
            (fun p : ℕ × List Bool × List Bool =>
              List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
            id invert) ∧ ∀ (n : ℕ) (x : Fin n → Bool),
              f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x) := by
  intro hP_eq_NP f hf
  have hdecP : IsPolyTime (prefixLang f) := hP_eq_NP (prefixLang f) (prefixLang_mem_NP hf)
  rcases hdecP with ⟨hdec⟩
  rcases TM2ComputableInPolyTime.comp encodeListBoolTM hdec with ⟨h1⟩
  rcases TM2ComputableInPolyTime.comp r4EncToQueryTM h1 with ⟨horacle⟩
  refine ⟨invertFn (prefixLang f), ⟨inverterTM horacle⟩, fun n x => ?_⟩
  exact invertAux_correct f n (f (List.ofFn x)) n [] (by simp)
    ⟨List.ofFn x, by simp, List.nil_prefix, rfl⟩

end Inverter

end ComplexityTheory


