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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Countable.Small
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Aaronson–Wigderson (2009) Algebrization Barrier

This file formalizes the Aaronson–Wigderson (2009) Algebrization Barrier for `P` vs `NP`:
there exist Boolean oracles `A` and `B` such that
- `NP^A ⊆ P^{\tilde{A}}` and `P^{\tilde{A}} = NP^{\tilde{A}}` (no algebrizing proof of `P ≠ NP`),
- `¬ (NP^B ⊆ P^{\tilde{B}})` (no algebrizing proof of `P = NP`),
where `\tilde{A}` denotes the low-degree (multilinear) algebraic extension of `A` over every
finite field `𝔽_{p^e} ≃ AdjoinRoot f` (for every prime `p` and monic irreducible polynomial
`f ∈ (ZMod p)[X]` of degree `e ≥ 1`, including prime fields `ZMod p` via `f = X` and proper
extension fields such as `𝔽₄` via `p = 2, f = X^2 + X + 1`).

## Main Definitions and Results

1. **Multilinear Extension over Commutative Rings and Arbitrary Finite Fields (`𝔽_{p^e}`)**:
   - `oracleSlice A m`: restriction of `A : List Bool → Bool` to `Fin m → Bool`.
   - `multilinearExt R f x`: canonical multilinear extension
     `∑ w, (if f w then 1 else 0) * ∏ i, (if w i then x i else 1 - x i)` in any `CommRing R`.
   - `multilinearExt_eq_on_bool`: agrees with `f` on `{0, 1}^m ⊆ R^m`.
   - `map_multilinearExt`: commutes with every ring homomorphism `φ : R₁ →+* R₂`.
   - `multilinearExt_cons` and `multilinearExt_pairSlice_eq_of_eq`: the key Aaronson–Wigderson
     split identity showing that `multilinearExt R (pairSlice f₁ f₂) x` equals
     `(1 - x 0) * multilinearExt R f₁ (x ∘ Fin.succ) + x 0 * multilinearExt R f₂ (x ∘ Fin.succ)`,
     and is therefore independent of `x 0` whenever the two sub-extensions agree.
   - `algEval A q`: decodes `q` as a prime `p`, degree `e ≥ 1`, lower coefficients `cs` of a monic
     polynomial `f = X^e + ∑_{j < e} cs[j] X^j ∈ (ZMod p)[X]`, and `m` coordinates in
     `AdjoinRoot f ≃ (ZMod p)[X] / (f)` (with `m < |q|` and `p^e < 2 ^ (|q| ^ 2)`). When `p` is
     prime and `f` is irreducible, evaluates `multilinearExt (AdjoinRoot f) (oracleSlice A m) x`
     and returns its canonical injective base-`p` encoding `< p^e`; otherwise returns `0`.
   - `exists_monic_irreducible_equiv_adjoinRoot`, `algEval_encodeFieldQuery`,
     `algEval_universal_finiteField`, and `algEval_F4`: prove that every finite field `F`
     (including `𝔽₄`) is faithfully represented and queryable via `algEval`.
2. **Concrete Countable Algebraic Oracle Machine (`AlgOracleTM`) and Complexity Classes**:
   - `AlgOracleTM`: deterministic finite-state machine with input tape, bidirectional work stacks,
     unary counter registers, query tape, and binary oracle answer stack (`ans`), supporting
     arbitrary numerical oracles `O : List Bool → ℕ` (both `boolOracle A` and `algEval A`).
   - `Encodable AlgOracleTM` and surjective enumeration `ℕ → AlgOracleTM × Polynomial ℕ`.
   - `P_O`, `NP_O`, `P_Alg`, `NP_Alg` with `P_O_subset_P_Alg`, `NP_O_subset_NP_Alg`,
     `P_O_subset_NP_O`, and `P_Alg_subset_NP_Alg`.
3. **Collapsing Algebraic Oracle (`aaronson_wigderson_collapse`)**:
   - `algUnivOracle`: stratified universal oracle defined by well-founded recursion on `q.length`,
     deciding bounded `NP^{\tilde{A}}` verifiers via `run_algEval_congr_lt`.
   - `NP_Alg_subset_P_O_algUnivOracle`, `P_Alg_eq_NP_Alg_algUnivOracle`, and
     `aaronson_wigderson_collapse : ∃ A : Oracle, NP_Alg A ⊆ P_O A ∧ P_Alg A = NP_Alg A`
     (Aaronson–Wigderson Definition 2.3 and Theorem 5.1, placing the extension oracle on the `NP`
     side and the Boolean oracle on the `P` side, with `P_Alg A = NP_Alg A` as an additional
     conclusion).
4. **Separating Algebraic Oracle (`aaronson_wigderson_separation`)**:
   - `pairDiffLang B`: `{ x | ∃ w, |w| = |x| ∧ B (false :: w) ≠ B (true :: w) } ∈ NP_O B`,
     a paired-slice difference witness language (distinct from the unary slice-nonemptiness
     language used in Aaronson–Wigderson Theorem 5.3, yielding the same `¬ (NP^B ⊆ P^{\tilde{B}})`
     separation over all finite fields `𝔽_{p^e}`).
   - Stage-by-stage diagonalization via transcript pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`)
     and `multilinearExt_pairSlice_eq_of_eq` over arbitrary `AdjoinRoot f`, proving
     `pairDiffLang diagOracle ∉ P_Alg diagOracle` and
     `aaronson_wigderson_separation : ∃ B : Oracle, ¬ (NP_O B ⊆ P_Alg B)`.
5. **Combined Algebrization Barrier (`aaronson_wigderson_algebrization_barrier`)**:
   - `(∃ A : Oracle, NP_Alg A ⊆ P_O A ∧ P_Alg A = NP_Alg A) ∧ (∃ B : Oracle, ¬ (NP_O B ⊆ P_Alg B))`.

*References:*
- S. Aaronson and A. Wigderson, *Algebrization: A New Barrier in Complexity Theory*,
  ACM Transactions on Computation Theory 1(1), 2009, Article 2, 1–54.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Oracles, Languages, and Bitstring Encodings -/

/-- A Boolean oracle is a predicate on binary strings. -/
abbrev Oracle := List Bool → Bool

/-- A decision language is a Boolean predicate on binary strings. -/
abbrev Language := List Bool → Bool

/-- A numerical oracle maps binary query strings to natural number responses. -/
abbrev NumOracle := List Bool → ℕ

/-- Embed a Boolean oracle `A` as a `{0, 1}`-valued numerical oracle. -/
def boolOracle (A : Oracle) : NumOracle :=
  fun q => if A q then 1 else 0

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

/-- Decode an LSB-first binary bitstring into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Encode a natural number into its canonical LSB-first binary bitstring (`0 ↦ []`, `1 ↦ [true]`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBits ((n + 1) / 2)
termination_by n => n

@[simp]
theorem natToBits_zero : natToBits 0 = [] := by
  rw [natToBits]

@[simp]
theorem natToBits_one : natToBits 1 = [true] := by
  rw [natToBits]
  simp [natToBits_zero]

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

theorem decodeDoubled_length : ∀ (l bs rest : List Bool),
    decodeDoubled l = some (bs, rest) → l.length = 2 * bs.length + 1 + rest.length
  | [], _, _, h => by simp [decodeDoubled] at h
  | false :: rest, bs, rest', h => by
    simp only [decodeDoubled, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
    omega
  | [true], _, _, h => by simp [decodeDoubled] at h
  | true :: b :: rest0, bs, rest', h => by
    simp only [decodeDoubled] at h
    cases hd : decodeDoubled rest0 with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := decodeDoubled_length rest0 p.1 p.2 hd
      simp
      omega

/-- Decode a concatenated sequence of doubled LSB-first binary natural numbers. -/
def decodeNatList : List Bool → Option (List ℕ)
  | [] => some []
  | a :: l' =>
    match hd : decodeDoubled (a :: l') with
    | none => none
    | some (bs, rest) =>
      have : rest.length ≤ l'.length := by
        have hlen := decodeDoubled_length (a :: l') bs rest hd
        simp only [List.length_cons] at hlen
        omega
      match decodeNatList rest with
      | none => none
      | some zs => some (bitsToNat bs :: zs)
termination_by l => l.length

theorem decodeNatList_length_le (l : List Bool) (zs : List ℕ)
    (h : decodeNatList l = some zs) : zs.length ≤ l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l zs with
  | h k ih =>
    cases l with
    | nil =>
      rw [decodeNatList] at h
      simp only [Option.some.injEq] at h
      subst h
      simp
    | cons a l' =>
      rw [decodeNatList] at h
      split at h
      · cases h
      · rename_i bs rest hd
        have hlen := decodeDoubled_length (a :: l') bs rest hd
        split at h
        · cases h
        · rename_i zs' hr
          simp only [Option.some.injEq] at h
          subst h
          have hsub := ih rest.length (by omega) rest zs' hr rfl
          simp
          omega

theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bitsToNat]
    | succ k =>
      rw [natToBits, bitsToNat]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
      rw [ih ((k + 1) / 2) hdiv]
      split_ifs with hmod
      · have : (k + 1) % 2 = 1 := of_decide_eq_true hmod
        omega
      · have : (k + 1) % 2 ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr hmod)
        omega

theorem decodeUnary_length : ∀ (l : List Bool) (k : ℕ) (rest : List Bool),
    decodeUnary l = some (k, rest) → l.length = k + 1 + rest.length
  | [], _, _, h => by simp [decodeUnary] at h
  | false :: rest, k, rest', h => by
    simp only [decodeUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
    omega
  | true :: rest0, k, rest', h => by
    simp only [decodeUnary] at h
    cases hd : decodeUnary rest0 with
    | none => simp [hd] at h
    | some p =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := decodeUnary_length rest0 p.1 p.2 hd
      simp
      omega

/-- Prefix-free doubled encoding of a bitstring `bs`, terminated by `false`. -/
def encodeDoubled (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false]

/-- Prefix-free doubled LSB-first binary encoding of a natural number `n`. -/
def encodeNatDoubled (n : ℕ) : List Bool :=
  encodeDoubled (natToBits n)

/-- Concatenate prefix-free doubled LSB-first binary encodings of a list of natural numbers. -/
def encodeNatList (ns : List ℕ) : List Bool :=
  ns.flatMap encodeNatDoubled

theorem decodeDoubled_encodeNatDoubled (n : ℕ) (rest : List Bool) :
    decodeDoubled (encodeNatDoubled n ++ rest) = some (natToBits n, rest) := by
  unfold encodeNatDoubled encodeDoubled
  rw [List.append_assoc]
  simpa using decodeDoubled_append (natToBits n) rest

theorem decodeNatList_encodeNatList (ns : List ℕ) :
    decodeNatList (encodeNatList ns) = some ns := by
  induction ns with
  | nil =>
    rw [encodeNatList, List.flatMap_nil, decodeNatList]
  | cons n ns ih =>
    have hcons : encodeNatList (n :: ns) = encodeNatDoubled n ++ encodeNatList ns := by
      simp [encodeNatList]
    rw [hcons]
    have hne : encodeNatDoubled n ++ encodeNatList ns ≠ [] := by
      unfold encodeNatDoubled encodeDoubled
      simp
    cases hlist : encodeNatDoubled n ++ encodeNatList ns with
    | nil => exact absurd hlist hne
    | cons a l' =>
      rw [decodeNatList]
      have hd : decodeDoubled (a :: l') = some (natToBits n, encodeNatList ns) := by
        rw [← hlist]
        exact decodeDoubled_encodeNatDoubled n (encodeNatList ns)
      split
      · rename_i hnone
        rw [hd] at hnone
        cases hnone
      · rename_i bs rest hsome
        rw [hd] at hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        simp [ih, bitsToNat_natToBits]

/-! ## Section 2: Multilinear Extension over Commutative Rings and Finite Fields `𝔽_{p^e}` -/

/-- Slice of a Boolean oracle `A` on inputs of length `m`. -/
def oracleSlice (A : Oracle) (m : ℕ) : (Fin m → Bool) → Bool :=
  fun w => A (List.ofFn w)

/-- Canonical multilinear extension of a Boolean function `f : (Fin m → Bool) → Bool`
over any commutative ring `R`. -/
def multilinearExt (R : Type*) [CommRing R] {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → R) : R :=
  ∑ w : Fin m → Bool, (if f w then (1 : R) else 0) *
    ∏ i : Fin m, (if w i then x i else 1 - x i)

theorem multilinearExt_congr (R : Type*) [CommRing R] {m : ℕ}
    {f₁ f₂ : (Fin m → Bool) → Bool} (h : ∀ w, f₁ w = f₂ w) (x : Fin m → R) :
    multilinearExt R f₁ x = multilinearExt R f₂ x := by
  unfold multilinearExt
  apply Finset.sum_congr rfl
  intro w _
  rw [h w]

/-- On Boolean points `{0, 1}^m ⊆ R^m`, the multilinear extension agrees with `f`. -/
theorem multilinearExt_eq_on_bool (R : Type*) [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (w : Fin m → Bool) :
    multilinearExt R f (fun i => if w i then (1 : R) else 0) = if f w then (1 : R) else 0 := by
  unfold multilinearExt
  rw [Finset.sum_eq_single w]
  · have hprod : ∏ i : Fin m, (if w i then (if w i then (1 : R) else 0)
        else 1 - (if w i then (1 : R) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      cases w i <;> simp
    rw [hprod, mul_one]
  · intro v _ hne
    have hex : ∃ i : Fin m, v i ≠ w i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : Fin m, (if v j then (if w j then (1 : R) else 0)
        else 1 - (if w j then (1 : R) else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hvi : v i <;> cases hwi : w i <;> simp_all
    rw [hprod, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- Combine two `m`-bit Boolean slices `f₁` (on leading `false`) and `f₂` (on leading `true`)
into an `(m + 1)`-bit Boolean slice. -/
def pairSlice {m : ℕ} (f₁ f₂ : (Fin m → Bool) → Bool) : (Fin (m + 1) → Bool) → Bool :=
  fun w => if w 0 then f₂ (w ∘ Fin.succ) else f₁ (w ∘ Fin.succ)

/-- Explicit equivalence `Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool)` splitting off coordinate `0`. -/
def finSuccBoolEquiv (m : ℕ) : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, w ∘ Fin.succ)
  left_inv := fun ⟨b, u⟩ => by
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv := fun w => by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- The Aaronson–Wigderson multilinear split identity: for `pairSlice f₁ f₂`,
`multilinearExt R (pairSlice f₁ f₂) x = (1 - x 0) * multilinearExt R f₁ (x ∘ Fin.succ) + x 0 * multilinearExt R f₂ (x ∘ Fin.succ)`. -/
theorem multilinearExt_cons (R : Type*) [CommRing R] {m : ℕ}
    (f₁ f₂ : (Fin m → Bool) → Bool) (x : Fin (m + 1) → R) :
    multilinearExt R (pairSlice f₁ f₂) x =
      (1 - x 0) * multilinearExt R f₁ (x ∘ Fin.succ) +
      x 0 * multilinearExt R f₂ (x ∘ Fin.succ) := by
  unfold multilinearExt
  rw [← Equiv.sum_comp (finSuccBoolEquiv m), Fintype.sum_prod_type, Fintype.sum_bool]
  have hT : ∑ u : Fin m → Bool,
      (if pairSlice f₁ f₂ ((finSuccBoolEquiv m) (true, u)) then (1 : R) else 0) *
        ∏ i : Fin (m + 1), (if (finSuccBoolEquiv m) (true, u) i then x i else 1 - x i) =
      x 0 * ∑ u : Fin m → Bool, (if f₂ u then (1 : R) else 0) *
        ∏ i : Fin m, (if u i then (x ∘ Fin.succ) i else 1 - (x ∘ Fin.succ) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change (if pairSlice f₁ f₂ (Fin.cons true u) then (1 : R) else 0) *
      ∏ i : Fin (m + 1), (if (Fin.cons true u : Fin (m + 1) → Bool) i then x i else 1 - x i) = _
    rw [Fin.prod_univ_succ]
    simp only [pairSlice, Fin.cons_zero, ↓reduceIte, Fin.cons_succ, Function.comp_apply]
    have hcomp : ((Fin.cons true u : Fin (m + 1) → Bool) ∘ Fin.succ) = u := by funext i; simp
    rw [hcomp]
    ring
  have hF : ∑ u : Fin m → Bool,
      (if pairSlice f₁ f₂ ((finSuccBoolEquiv m) (false, u)) then (1 : R) else 0) *
        ∏ i : Fin (m + 1), (if (finSuccBoolEquiv m) (false, u) i then x i else 1 - x i) =
      (1 - x 0) * ∑ u : Fin m → Bool, (if f₁ u then (1 : R) else 0) *
        ∏ i : Fin m, (if u i then (x ∘ Fin.succ) i else 1 - (x ∘ Fin.succ) i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    change (if pairSlice f₁ f₂ (Fin.cons false u) then (1 : R) else 0) *
      ∏ i : Fin (m + 1), (if (Fin.cons false u : Fin (m + 1) → Bool) i then x i else 1 - x i) = _
    rw [Fin.prod_univ_succ]
    simp only [pairSlice, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ,
      Function.comp_apply]
    have hcomp : ((Fin.cons false u : Fin (m + 1) → Bool) ∘ Fin.succ) = u := by funext i; simp
    rw [hcomp]
    ring
  rw [hT, hF]
  ring

/-- Key corollary of `multilinearExt_cons`: whenever `multilinearExt R f₁ (x ∘ Fin.succ)` equals
`multilinearExt R f₂ (x ∘ Fin.succ)`, `multilinearExt R (pairSlice f₁ f₂) x` is independent of
`x 0` and equals that common value. -/
theorem multilinearExt_pairSlice_eq_of_eq (R : Type*) [CommRing R] {m : ℕ}
    (f₁ f₂ : (Fin m → Bool) → Bool) (x : Fin (m + 1) → R)
    (heq : multilinearExt R f₁ (x ∘ Fin.succ) = multilinearExt R f₂ (x ∘ Fin.succ)) :
    multilinearExt R (pairSlice f₁ f₂) x = multilinearExt R f₁ (x ∘ Fin.succ) := by
  rw [multilinearExt_cons, ← heq]
  ring

/-- Diagonal specialization: `pairSlice f f` ignores coordinate `0` in its multilinear extension. -/
theorem multilinearExt_pairSlice_diag (R : Type*) [CommRing R] {m : ℕ}
    (f : (Fin m → Bool) → Bool) (x : Fin (m + 1) → R) :
    multilinearExt R (pairSlice f f) x = multilinearExt R f (x ∘ Fin.succ) :=
  multilinearExt_pairSlice_eq_of_eq R f f x rfl

/-- Functoriality of `multilinearExt`: it commutes with every ring homomorphism `φ : R₁ →+* R₂`. -/
theorem map_multilinearExt {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → R₁) :
    φ (multilinearExt R₁ f x) = multilinearExt R₂ f (φ ∘ x) := by
  unfold multilinearExt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul, map_prod]
  congr 1
  · split_ifs <;> simp
  · apply Finset.prod_congr rfl
    intro i _
    cases w i <;> simp

/-- Construct the monic degree-`cs.length` polynomial
`X ^ cs.length + ∑ j < cs.length, (cs[j] : ZMod p) * X ^ j` over `ZMod p`. -/
noncomputable def monicPolyFromCoeffs (p : ℕ) (cs : List ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ cs.length +
    ∑ j : Fin cs.length, Polynomial.monomial j.val (cs[j.val] : ZMod p)

theorem monicPolyFromCoeffs_coeff_lt (p : ℕ) (cs : List ℕ) {k : ℕ} (hk : k < cs.length) :
    (monicPolyFromCoeffs p cs).coeff k = (cs[k] : ZMod p) := by
  unfold monicPolyFromCoeffs
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hne
    have hval : j.val ≠ k := fun h => hne (Fin.ext h)
    rw [Polynomial.coeff_monomial, if_neg hval]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monicPolyFromCoeffs_coeff_self (p : ℕ) (cs : List ℕ) :
    (monicPolyFromCoeffs p cs).coeff cs.length = 1 := by
  unfold monicPolyFromCoeffs
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl, Polynomial.finsetSum_coeff]
  have hzero : ∑ j : Fin cs.length,
      (Polynomial.monomial j.val (cs[j.val] : ZMod p)).coeff cs.length = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.coeff_monomial, if_neg (Nat.ne_of_lt j.isLt)]
  rw [hzero, add_zero]

theorem monicPolyFromCoeffs_coeff_gt (p : ℕ) (cs : List ℕ) {k : ℕ} (hk : cs.length < k) :
    (monicPolyFromCoeffs p cs).coeff k = 0 := by
  unfold monicPolyFromCoeffs
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.coeff_monomial, if_neg (by omega)]

theorem monicPolyFromCoeffs_natDegree {p : ℕ} (hp : p.Prime) (cs : List ℕ) :
    (monicPolyFromCoeffs p cs).natDegree = cs.length := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact monicPolyFromCoeffs_coeff_gt p cs hk
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [monicPolyFromCoeffs_coeff_self]
    exact one_ne_zero

theorem monicPolyFromCoeffs_monic {p : ℕ} (hp : p.Prime) (cs : List ℕ) :
    (monicPolyFromCoeffs p cs).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicPolyFromCoeffs_natDegree hp cs]
  exact monicPolyFromCoeffs_coeff_self p cs

/-- Extract the lower `f.natDegree` canonical coefficients of `f : Polynomial (ZMod p)`. -/
def polyLowerCoeffs {p : ℕ} (f : Polynomial (ZMod p)) : List ℕ :=
  List.ofFn fun j : Fin f.natDegree => (f.coeff j.val).val

theorem polyLowerCoeffs_length {p : ℕ} (f : Polynomial (ZMod p)) :
    (polyLowerCoeffs f).length = f.natDegree := by
  simp [polyLowerCoeffs]

theorem monicPolyFromCoeffs_polyLowerCoeffs {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)}
    (hf : f.Monic) :
    monicPolyFromCoeffs p (polyLowerCoeffs f) = f := by
  ext k
  rcases lt_trichotomy k f.natDegree with hlt | rfl | hgt
  · have hlt' : k < (polyLowerCoeffs f).length := by simpa [polyLowerCoeffs_length] using hlt
    rw [monicPolyFromCoeffs_coeff_lt p (polyLowerCoeffs f) hlt']
    simp [polyLowerCoeffs]
  · rw [← polyLowerCoeffs_length f, monicPolyFromCoeffs_coeff_self, polyLowerCoeffs_length]
    exact hf.coeff_natDegree.symm
  · have hgt' : (polyLowerCoeffs f).length < k := by simpa [polyLowerCoeffs_length] using hgt
    rw [monicPolyFromCoeffs_coeff_gt p (polyLowerCoeffs f) hgt',
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Extract the `i`-th degree-`< e` coordinate polynomial from a flat coefficient list `rem`. -/
noncomputable def coordPolyFromList (p e : ℕ) (rem : List ℕ) (i : Fin (rem.length / e)) :
    Polynomial (ZMod p) :=
  ∑ j : Fin e, Polynomial.monomial j.val ((rem.getD (i.val * e + j.val) 0 : ℕ) : ZMod p)

theorem sum_digits_mul_pow_lt {p e : ℕ} (d : Fin e → ℕ) (hd : ∀ k, d k < p) :
    ∑ k : Fin e, d k * p ^ k.val < p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Fin.sum_univ_succ]
    have hshift : ∑ k : Fin e, d k.succ * p ^ (k.succ : ℕ) =
        p * ∑ k : Fin e, d k.succ * p ^ k.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, pow_succ']
      ring
    rw [hshift]
    have hsub : ∑ k : Fin e, d k.succ * p ^ k.val < p ^ e :=
      ih (fun k => d k.succ) (fun k => hd k.succ)
    have h0 := hd 0
    simp only [Fin.val_zero, pow_zero, mul_one]
    have hpow : p ^ (e + 1) = p * p ^ e := by rw [pow_succ']
    rw [hpow]
    nlinarith

theorem sum_digits_mul_pow_injective {p e : ℕ} (d₁ d₂ : Fin e → ℕ)
    (hd₁ : ∀ k, d₁ k < p) (hd₂ : ∀ k, d₂ k < p)
    (heq : ∑ k : Fin e, d₁ k * p ^ k.val = ∑ k : Fin e, d₂ k * p ^ k.val) :
    d₁ = d₂ := by
  induction e with
  | zero =>
    funext k
    exact Fin.elim0 k
  | succ e ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hshift₁ : ∑ k : Fin e, d₁ k.succ * p ^ (k.succ : ℕ) =
        p * ∑ k : Fin e, d₁ k.succ * p ^ k.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, pow_succ']
      ring
    have hshift₂ : ∑ k : Fin e, d₂ k.succ * p ^ (k.succ : ℕ) =
        p * ∑ k : Fin e, d₂ k.succ * p ^ k.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fin.val_succ, pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, mul_one, hshift₁, hshift₂] at heq
    have h0₁ := hd₁ 0
    have h0₂ := hd₂ 0
    have hmod : (d₁ 0 + p * ∑ k : Fin e, d₁ k.succ * p ^ k.val) % p =
        (d₂ 0 + p * ∑ k : Fin e, d₂ k.succ * p ^ k.val) % p := congrArg (· % p) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0₁, Nat.mod_eq_of_lt h0₂] at hmod
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) h0₁
    have htail : ∑ k : Fin e, d₁ k.succ * p ^ k.val = ∑ k : Fin e, d₂ k.succ * p ^ k.val := by
      rw [hmod] at heq
      have hmul := Nat.add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_left hp hmul
    have hsucc : d₁ ∘ Fin.succ = d₂ ∘ Fin.succ :=
      ih (d₁ ∘ Fin.succ) (d₂ ∘ Fin.succ) (fun k => hd₁ k.succ) (fun k => hd₂ k.succ) htail
    funext k
    refine Fin.cases hmod (fun j => congrFun hsucc j) k

/-- Canonical base-`p` encoding of an element of `AdjoinRoot f` (for monic `f : Polynomial (ZMod p)`)
as a natural number in `{0, ..., p ^ f.natDegree - 1}`, obtained from the coefficients of the
unique remainder `AdjoinRoot.modByMonicHom hf z` of degree `< f.natDegree`. -/
noncomputable def encodeAdjoinRoot {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} (hf : f.Monic)
    (z : AdjoinRoot f) : ℕ :=
  ∑ k : Fin f.natDegree, ((AdjoinRoot.modByMonicHom hf z).coeff k.val).val * p ^ k.val

theorem encodeAdjoinRoot_lt {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} (hf : f.Monic)
    (z : AdjoinRoot f) :
    encodeAdjoinRoot hf z < p ^ f.natDegree :=
  sum_digits_mul_pow_lt _ (fun _ => ZMod.val_lt _)

theorem modByMonicHom_coeff_eq_zero_of_le {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f.Monic) (z : AdjoinRoot f) {k : ℕ} (hk : f.natDegree ≤ k) :
    (AdjoinRoot.modByMonicHom hf z).coeff k = 0 := by
  induction z using AdjoinRoot.induction_on with
  | ih g =>
    rw [AdjoinRoot.modByMonicHom_mk]
    have hdeg : (g %ₘ f).degree < f.degree := Polynomial.degree_modByMonic_lt g hf
    rw [Polynomial.degree_eq_natDegree hf.ne_zero] at hdeg
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hk))

theorem encodeAdjoinRoot_injective {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)} (hf : f.Monic) :
    Function.Injective (encodeAdjoinRoot (p := p) hf) := by
  intro z₁ z₂ heq
  have hdigits :
      (fun k : Fin f.natDegree => ((AdjoinRoot.modByMonicHom hf z₁).coeff k.val).val) =
      (fun k : Fin f.natDegree => ((AdjoinRoot.modByMonicHom hf z₂).coeff k.val).val) :=
    sum_digits_mul_pow_injective _ _ (fun _ => ZMod.val_lt _) (fun _ => ZMod.val_lt _) heq
  have hpoly : AdjoinRoot.modByMonicHom hf z₁ = AdjoinRoot.modByMonicHom hf z₂ := by
    ext k
    by_cases hk : k < f.natDegree
    · exact ZMod.val_injective p (congrFun hdigits ⟨k, hk⟩)
    · rw [modByMonicHom_coeff_eq_zero_of_le hf z₁ (by omega),
        modByMonicHom_coeff_eq_zero_of_le hf z₂ (by omega)]
  have hmk := congrArg (AdjoinRoot.mk f) hpoly
  rwa [AdjoinRoot.mk_leftInverse hf z₁, AdjoinRoot.mk_leftInverse hf z₂] at hmk

theorem encodeAdjoinRoot_zero {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} (hf : f.Monic) :
    encodeAdjoinRoot hf 0 = 0 := by
  unfold encodeAdjoinRoot
  simp

theorem encodeAdjoinRoot_one_of_pos {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    encodeAdjoinRoot hf 1 = 1 := by
  unfold encodeAdjoinRoot
  have h1 : (1 : AdjoinRoot f) = AdjoinRoot.mk f 1 := by simp
  rw [h1, AdjoinRoot.modByMonicHom_mk]
  have hdeg1 : (1 : Polynomial (ZMod p)).degree < f.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hf.ne_zero]
    exact WithBot.coe_lt_coe.mpr hdeg
  rw [Polynomial.modByMonic_eq_self_iff hf |>.mpr hdeg1]
  rw [Finset.sum_eq_single ⟨0, hdeg⟩]
  · simp [ZMod.val_one]
  · intro k _ hne
    have hk : k.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [Polynomial.coeff_one, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Decoded representation of an algebraic oracle query over a finite field `𝔽_{p^e}`:
modulus `p`, degree `e ≥ 1`, lower coefficients `cs` of length `e` defining the monic polynomial
`f = X^e + ∑_{j < e} cs[j] X^j`, and flat coordinate list `rem` of length `m * e` specifying
`m = rem.length / e` elements of `(ZMod p)[X] / (f)`. -/
structure AlgQuery where
  p : ℕ
  e : ℕ
  cs : List ℕ
  rem : List ℕ
  he : 1 ≤ e
  hcs : cs.length = e
  hdiv : e ∣ rem.length

theorem AlgQuery.ext {a b : AlgQuery} (hp : a.p = b.p) (he : a.e = b.e)
    (hcs : a.cs = b.cs) (hrem : a.rem = b.rem) : a = b := by
  cases a
  cases b
  simp_all

/-- Decode an algebraic oracle query bitstring `q` into an `AlgQuery`:
1. Modulus `p` (doubled LSB-first binary, terminated by `false`),
2. `e - 1` in unary (`e - 1` `true`s terminated by `false`, ensuring `e ≥ 1`),
3. Concatenated doubled LSB-first natural numbers `allNums`: the first `e` entries are the lower
   coefficients `cs` of the monic polynomial `f` of degree `e`, and the remaining `rem` entries
   (with `e ∣ rem.length`) encode `m = rem.length / e` coordinates in `AdjoinRoot f`. -/
def decodeAlgQuery (q : List Bool) : Option AlgQuery :=
  match decodeDoubled q with
  | none => none
  | some (pBits, rest₁) =>
    match decodeUnary rest₁ with
    | none => none
    | some (k, rest₂) =>
      match decodeNatList rest₂ with
      | none => none
      | some allNums =>
        let e := k + 1
        if h : e ≤ allNums.length ∧ e ∣ (allNums.length - e) then
          some {
            p := bitsToNat pBits
            e := e
            cs := allNums.take e
            rem := allNums.drop e
            he := Nat.succ_le_succ (Nat.zero_le k)
            hcs := by rw [List.length_take, Nat.min_eq_left h.1]
            hdiv := by simpa [List.length_drop] using h.2
          }
        else
          none

/-- Every valid decoded algebraic query `aq` from string `q` satisfies
`aq.p ^ aq.e < 2 ^ (|q| * |q|)` and `aq.rem.length / aq.e < |q|`. -/
theorem decodeAlgQuery_bounds {q : List Bool} {aq : AlgQuery}
    (h : decodeAlgQuery q = some aq) :
    aq.p ^ aq.e < 2 ^ (q.length * q.length) ∧ aq.rem.length / aq.e < q.length := by
  unfold decodeAlgQuery at h
  cases hd : decodeDoubled q with
  | none => simp [hd] at h
  | some pair₁ =>
    rcases pair₁ with ⟨pBits, rest₁⟩
    simp only [hd] at h
    cases hu : decodeUnary rest₁ with
    | none => simp [hu] at h
    | some pair₂ =>
      rcases pair₂ with ⟨k, rest₂⟩
      simp only [hu] at h
      cases hn : decodeNatList rest₂ with
      | none => simp [hn] at h
      | some allNums =>
        simp only [hn] at h
        split_ifs at h with hcond
        simp only [Option.some.injEq] at h
        subst h
        have hlen₁ := decodeDoubled_length q pBits rest₁ hd
        have hlen₂ := decodeUnary_length rest₁ k rest₂ hu
        have hzlen := decodeNatList_length_le rest₂ allNums hn
        have hp1 : bitsToNat pBits < 2 ^ pBits.length := bitsToNat_lt_two_pow pBits
        have hpe1 : (bitsToNat pBits) ^ (k + 1) < (2 ^ pBits.length) ^ (k + 1) :=
          Nat.pow_lt_pow_left hp1 (Nat.succ_ne_zero k)
        have hmul_le : pBits.length * (k + 1) ≤ q.length * q.length :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpe2 : (2 ^ pBits.length) ^ (k + 1) ≤ 2 ^ (q.length * q.length) := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) hmul_le
        have hrem_le : (allNums.drop (k + 1)).length / (k + 1) ≤ (allNums.drop (k + 1)).length :=
          Nat.div_le_self _ _
        have hdrop : (allNums.drop (k + 1)).length = allNums.length - (k + 1) := List.length_drop
        dsimp only
        exact ⟨lt_of_lt_of_le hpe1 hpe2, by omega⟩

/-- Algebraic oracle evaluator `\tilde{A}` over arbitrary finite fields `𝔽_{p^e}`:
decodes `q` into `aq = (p, e, cs, rem)` where `cs` specifies the monic degree-`e` polynomial
`f = X^e + ∑_{j < e} cs[j] X^j ∈ (ZMod p)[X]`. If `p` is prime and `f` is irreducible
(so `AdjoinRoot f ≃ 𝔽_{p^e}` is a finite field of order `p^e`), evaluates
`multilinearExt (AdjoinRoot f) (oracleSlice A (rem.length / e)) x` and returns its canonical
base-`p` encoding `< p^e`; otherwise returns `0`. -/
noncomputable def algEval (A : Oracle) (q : List Bool) : ℕ :=
  match decodeAlgQuery q with
  | none => 0
  | some aq =>
    let f : Polynomial (ZMod aq.p) := monicPolyFromCoeffs aq.p aq.cs
    @dite ℕ (aq.p.Prime ∧ Irreducible f) (Classical.propDecidable _)
      (fun h =>
        haveI : NeZero aq.p := ⟨h.1.ne_zero⟩
        let hf : f.Monic := monicPolyFromCoeffs_monic h.1 aq.cs
        let m := aq.rem.length / aq.e
        let x : Fin m → AdjoinRoot f := fun i =>
          AdjoinRoot.mk f (coordPolyFromList aq.p aq.e aq.rem i)
        encodeAdjoinRoot hf (multilinearExt (AdjoinRoot f) (oracleSlice A m) x))
      (fun _ => 0)

/-- Unconditional quadratic-exponent upper bound: `algEval A q < 2 ^ (q.length * q.length)` for
every oracle `A` and query `q` (equivalently, every answer bit-length is at most `|q|^2`). -/
theorem algEval_lt_two_pow_sq (A : Oracle) (q : List Bool) :
    algEval A q < 2 ^ (q.length * q.length) := by
  unfold algEval
  cases h : decodeAlgQuery q with
  | none => exact Nat.two_pow_pos (q.length * q.length)
  | some aq =>
    dsimp only
    split_ifs with hpf
    · have : NeZero aq.p := ⟨hpf.1.ne_zero⟩
      have hdeg : (monicPolyFromCoeffs aq.p aq.cs).natDegree = aq.e := by
        rw [monicPolyFromCoeffs_natDegree hpf.1 aq.cs, aq.hcs]
      have hlt := encodeAdjoinRoot_lt (monicPolyFromCoeffs_monic hpf.1 aq.cs)
        (multilinearExt (AdjoinRoot (monicPolyFromCoeffs aq.p aq.cs))
          (oracleSlice A (aq.rem.length / aq.e))
          (fun i => AdjoinRoot.mk (monicPolyFromCoeffs aq.p aq.cs)
            (coordPolyFromList aq.p aq.e aq.rem i)))
      rw [hdeg] at hlt
      exact lt_trans hlt (decodeAlgQuery_bounds h).1
    · exact Nat.two_pow_pos (q.length * q.length)

/-- If two oracles agree on all strings of length strictly less than `q.length`, then their
algebraic extensions return the exact same value on query `q`. -/
theorem algEval_congr_lt {A₁ A₂ : Oracle} {q : List Bool}
    (hagree : ∀ w : List Bool, w.length < q.length → A₁ w = A₂ w) :
    algEval A₁ q = algEval A₂ q := by
  unfold algEval
  cases h : decodeAlgQuery q with
  | none => rfl
  | some aq =>
    dsimp only
    split_ifs with hpf
    · have hm : aq.rem.length / aq.e < q.length := (decodeAlgQuery_bounds h).2
      congr 1
      apply multilinearExt_congr
      intro w
      exact hagree (List.ofFn w) (by simpa using hm)
    · rfl

/-- Fixed 7-bit prefix encoding the prime field `𝔽₂ = AdjoinRoot X`:
`p = 2` (`[true, false, true, true, false]`), `e - 1 = 0` (`[false]`), and `c₀ = 0` (`[false]`). -/
def algBoolPrefix : List Bool := [true, false, true, true, false, false, false]

/-- Encode a Boolean query string `w` as a sequence of doubled `{0, 1}` coordinates. -/
def encodeBoolBits (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [true, true, false] else [false]

/-- Encode a Boolean query `w` as an algebraic query over `𝔽₂ = AdjoinRoot X` on `{0, 1}^{|w|}`. -/
def encodeBoolAsAlg (w : List Bool) : List Bool :=
  algBoolPrefix ++ encodeBoolBits w

theorem decodeNatList_encodeBoolBits (w : List Bool) :
    decodeNatList (encodeBoolBits w) = some (w.map fun b => if b then 1 else 0) := by
  induction w with
  | nil =>
    rw [encodeBoolBits, List.flatMap_nil, decodeNatList]
    rfl
  | cons b w ih =>
    cases b with
    | false =>
      change decodeNatList (false :: encodeBoolBits w) = _
      rw [decodeNatList]
      simp [decodeDoubled, bitsToNat, ih]
    | true =>
      change decodeNatList (true :: true :: false :: encodeBoolBits w) = _
      rw [decodeNatList]
      simp [decodeDoubled, bitsToNat, ih]

theorem decodeAlgQuery_encodeBoolAsAlg (w : List Bool) :
    decodeAlgQuery (encodeBoolAsAlg w) = some {
      p := 2
      e := 1
      cs := [0]
      rem := w.map fun b => if b then 1 else 0
      he := le_rfl
      hcs := rfl
      hdiv := one_dvd _
    } := by
  unfold decodeAlgQuery encodeBoolAsAlg algBoolPrefix
  have hd : decodeDoubled ([true, false, true, true, false, false, false] ++ encodeBoolBits w) =
      some ([false, true], false :: false :: encodeBoolBits w) := by
    simp [decodeDoubled]
  rw [hd]; dsimp only
  have hu : decodeUnary (false :: false :: encodeBoolBits w) =
      some (0, false :: encodeBoolBits w) := by
    simp [decodeUnary]
  rw [hu]; dsimp only
  have hn : decodeNatList (false :: encodeBoolBits w) =
      some (0 :: w.map fun b => if b then 1 else 0) := by
    rw [decodeNatList]
    simp [decodeDoubled, bitsToNat, decodeNatList_encodeBoolBits]
  rw [hn]; dsimp only
  simp [bitsToNat]

theorem monicPolyFromCoeffs_singleton_zero (p : ℕ) :
    monicPolyFromCoeffs p [0] = (Polynomial.X : Polynomial (ZMod p)) := by
  unfold monicPolyFromCoeffs
  simp

/-- Evaluating `\tilde{A}` on `encodeBoolAsAlg w` recovers `boolOracle A w` exactly. -/
theorem algEval_encodeBoolAsAlg (A : Oracle) (w : List Bool) :
    algEval A (encodeBoolAsAlg w) = boolOracle A w := by
  unfold algEval
  rw [decodeAlgQuery_encodeBoolAsAlg]
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpoly : monicPolyFromCoeffs 2 [0] = (Polynomial.X : Polynomial (ZMod 2)) :=
    monicPolyFromCoeffs_singleton_zero 2
  have hpf : Nat.Prime 2 ∧ Irreducible (monicPolyFromCoeffs 2 [0]) := by
    rw [hpoly]
    exact ⟨Nat.prime_two, Polynomial.irreducible_X⟩
  rw [dif_pos hpf]
  let zs : List ℕ := w.map fun b => if b then 1 else 0
  have hlen : zs.length / 1 = w.length := by simp [zs]
  let u : Fin (zs.length / 1) → Bool := fun i => w[i.val]'(by omega)
  let f := monicPolyFromCoeffs 2 [0]
  have hf : f.Monic := monicPolyFromCoeffs_monic Nat.prime_two [0]
  have hcoords :
      (fun i : Fin (zs.length / 1) => AdjoinRoot.mk f (coordPolyFromList 2 1 zs i)) =
      (fun i : Fin (zs.length / 1) => if u i then (1 : AdjoinRoot f) else 0) := by
    funext i
    have hi : i.val < zs.length := by omega
    have hcp : coordPolyFromList 2 1 zs i = Polynomial.C (zs[i.val] : ZMod 2) := by
      unfold coordPolyFromList
      simp [List.getElem?_eq_getElem hi]
    rw [hcp]
    simp only [zs, u, List.getElem_map]
    split_ifs <;> simp
  change encodeAdjoinRoot hf (multilinearExt (AdjoinRoot f) (oracleSlice A (zs.length / 1))
    (fun i => AdjoinRoot.mk f (coordPolyFromList 2 1 zs i))) = boolOracle A w
  rw [hcoords, multilinearExt_eq_on_bool]
  have hof : List.ofFn u = w := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp [u]
  have hsl : oracleSlice A (zs.length / 1) u = A w := by
    rw [oracleSlice, hof]
  rw [hsl]
  have hdeg : 0 < f.natDegree := by
    change 0 < (monicPolyFromCoeffs 2 [0]).natDegree
    rw [monicPolyFromCoeffs_natDegree Nat.prime_two [0]]
    simp
  cases hA : A w with
  | false =>
    simp [boolOracle, hA, encodeAdjoinRoot_zero]
  | true =>
    simp [boolOracle, hA, encodeAdjoinRoot_one_of_pos hf hdeg]

/-- Encode an algebraic query over an arbitrary finite field `AdjoinRoot f ≃ 𝔽_{p^e}`
(for prime `p` and monic `f : Polynomial (ZMod p)` of degree `e ≥ 1`) at coordinates
`x : Fin m → AdjoinRoot f`. -/
noncomputable def encodeFieldQuery {p : ℕ} [NeZero p] {f : Polynomial (ZMod p)} (hf : f.Monic)
    {m : ℕ} (x : Fin m → AdjoinRoot f) : List Bool :=
  let cs := polyLowerCoeffs f
  let rem := (List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin f.natDegree =>
      ((AdjoinRoot.modByMonicHom hf (x i)).coeff j.val).val).flatten
  encodeNatDoubled p ++ List.replicate (f.natDegree - 1) true ++ [false] ++
    encodeNatList (cs ++ rem)

private theorem flatten_ofFn_length {α : Type*} {m e : ℕ} (g : Fin m → Fin e → α) :
    (List.ofFn fun i : Fin m => List.ofFn fun j : Fin e => g i j).flatten.length = m * e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
      ih (fun i j => g i.succ j)]
    ring

private theorem flatten_ofFn_getD {α : Type*} {m e : ℕ} (g : Fin m → Fin e → α)
    (i : Fin m) (j : Fin e) (d : α) :
    (List.ofFn fun a : Fin m => List.ofFn fun b : Fin e => g a b).flatten.getD
      (i.val * e + j.val) d = g i j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.isLt])]
      simp [j.isLt]
    · intro i'
      have hge : e ≤ (i'.val + 1) * e + j.val := by nlinarith
      have hsub : (i'.val + 1) * e + j.val - e = i'.val * e + j.val := by
        have : (i'.val + 1) * e + j.val = e + (i'.val * e + j.val) := by ring
        omega
      simp only [Fin.val_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hge)]
      simp only [List.length_ofFn, hsub]
      rw [← List.getD_eq_getElem?_getD]
      exact ih (fun a b => g a.succ b) i'

private theorem encodeAdjoinRoot_multilinearExt_eq {p : ℕ} [NeZero p]
    {f₁ f₂ : Polynomial (ZMod p)} (hf_eq : f₁ = f₂)
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A : Oracle)
    (x₁ : Fin m₁ → Polynomial (ZMod p)) (x₂ : Fin m₂ → AdjoinRoot f₂)
    (hx : ∀ (i : ℕ) (h₁ : i < m₁) (h₂ : i < m₂),
      AdjoinRoot.mk f₂ (x₁ ⟨i, h₁⟩) = x₂ ⟨i, h₂⟩) :
    encodeAdjoinRoot hf₁ (multilinearExt (AdjoinRoot f₁) (oracleSlice A m₁)
      (fun i => AdjoinRoot.mk f₁ (x₁ i))) =
    encodeAdjoinRoot hf₂ (multilinearExt (AdjoinRoot f₂) (oracleSlice A m₂) x₂) := by
  subst hf_eq
  subst hm
  congr 1
  congr 1
  funext i
  exact hx i.val i.isLt i.isLt

/-- Exact evaluation theorem over any finite field `AdjoinRoot f ≃ 𝔽_{p^e}`:
for every prime `p`, monic irreducible `f : Polynomial (ZMod p)`, dimension `m`, and point
`x : Fin m → AdjoinRoot f`, `algEval A (encodeFieldQuery hf x)` returns the canonical injective
encoding of `multilinearExt (AdjoinRoot f) (oracleSlice A m) x`. -/
theorem algEval_encodeFieldQuery (A : Oracle) {p : ℕ} (hp : p.Prime)
    {f : Polynomial (ZMod p)} (hf : f.Monic) (hirr : Irreducible f)
    {m : ℕ} (x : Fin m → AdjoinRoot f) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    algEval A (encodeFieldQuery hf x) =
      encodeAdjoinRoot hf (multilinearExt (AdjoinRoot f) (oracleSlice A m) x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdeg_pos : 1 ≤ f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0
    exact hirr.not_isUnit (hf1 ▸ isUnit_one)
  let cs := polyLowerCoeffs f
  let rem := (List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin f.natDegree =>
      ((AdjoinRoot.modByMonicHom hf (x i)).coeff j.val).val).flatten
  have hcs_len : cs.length = f.natDegree := polyLowerCoeffs_length f
  have hrem_len : rem.length = m * f.natDegree := flatten_ofFn_length _
  have hdecode : decodeAlgQuery (encodeFieldQuery hf x) = some {
      p := p
      e := f.natDegree
      cs := cs
      rem := rem
      he := hdeg_pos
      hcs := hcs_len
      hdiv := ⟨m, by rw [hrem_len, mul_comm]⟩
    } := by
    unfold decodeAlgQuery encodeFieldQuery
    rw [List.append_assoc, List.append_assoc, decodeDoubled_encodeNatDoubled]; dsimp only
    have hcons : [false] ++ encodeNatList (cs ++ rem) = false :: encodeNatList (cs ++ rem) := rfl
    rw [hcons, decodeUnary_append]; dsimp only
    rw [decodeNatList_encodeNatList]; dsimp only
    have hsub : f.natDegree - 1 + 1 = f.natDegree := by omega
    have htake : (cs ++ rem).take f.natDegree = cs := by
      rw [← hcs_len, List.take_left]
    have hdrop : (cs ++ rem).drop f.natDegree = rem := by
      rw [← hcs_len, List.drop_left]
    have hcond : f.natDegree - 1 + 1 ≤ (cs ++ rem).length ∧
        f.natDegree - 1 + 1 ∣ (cs ++ rem).length - (f.natDegree - 1 + 1) := by
      rw [hsub, List.length_append, hcs_len, hrem_len]
      refine ⟨Nat.le_add_right _ _, ⟨m, ?_⟩⟩
      rw [Nat.add_sub_cancel_left, mul_comm]
    rw [dif_pos hcond]
    congr 1
    exact AlgQuery.ext (bitsToNat_natToBits p) hsub
      (by dsimp only; rw [hsub, htake]) (by dsimp only; rw [hsub, hdrop])
  unfold algEval
  rw [hdecode]
  dsimp only
  have hf_eq : monicPolyFromCoeffs p cs = f := monicPolyFromCoeffs_polyLowerCoeffs hf
  have hpf : p.Prime ∧ Irreducible (monicPolyFromCoeffs p cs) := ⟨hp, hf_eq ▸ hirr⟩
  rw [dif_pos hpf]
  have hm : rem.length / f.natDegree = m := by
    rw [hrem_len]
    exact Nat.mul_div_cancel m (by omega)
  refine encodeAdjoinRoot_multilinearExt_eq hf_eq
    (monicPolyFromCoeffs_monic hp cs) hf hm A _ x ?_
  intro i h₁ h₂
  have hpoly_eq : coordPolyFromList p f.natDegree rem ⟨i, h₁⟩ =
      AdjoinRoot.modByMonicHom hf (x ⟨i, h₂⟩) := by
    ext k
    unfold coordPolyFromList
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < f.natDegree
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte]
        have hval := flatten_ofFn_getD
          (fun a : Fin m => fun b : Fin f.natDegree =>
            ((AdjoinRoot.modByMonicHom hf (x a)).coeff b.val).val) ⟨i, h₂⟩ ⟨k, hk⟩ 0
        simpa [rem] using congrArg (Nat.cast (R := ZMod p)) hval
      · intro j _ hne
        have hne' : j.val ≠ k := fun h => hne (Fin.ext h)
        rw [Polynomial.coeff_monomial, if_neg hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [modByMonicHom_coeff_eq_zero_of_le hf (x ⟨i, h₂⟩) (by omega)]
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_monomial, if_neg (by omega)]
  rw [hpoly_eq, AdjoinRoot.mk_leftInverse hf]

/-- Every finite field `F` is ring-isomorphic to `AdjoinRoot f` for some prime `p` and some monic
irreducible polynomial `f : Polynomial (ZMod p)` of degree `≥ 1`. -/
theorem exists_monic_irreducible_equiv_adjoinRoot (F : Type*) [Field F] [Fintype F] :
    ∃ (p : ℕ) (f : Polynomial (ZMod p)),
      p.Prime ∧ f.Monic ∧ 1 ≤ f.natDegree ∧ Irreducible f ∧ Nonempty (F ≃+* AdjoinRoot f) := by
  obtain ⟨p, hc, _, hp, _⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F : ZMod p →+* F).toAlgebra
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  simp_rw [← mem_powers_iff_mem_zpowers] at hu
  let α : F := (u : F)
  let f : Polynomial (ZMod p) := minpoly (ZMod p) α
  have hint : IsIntegral (ZMod p) α := IsIntegral.of_finite (ZMod p) α
  have hmonic : f.Monic := minpoly.monic hint
  have hirr : Irreducible f := minpoly.irreducible hint
  have hdeg : 1 ≤ f.natDegree := minpoly.natDegree_pos hint
  have : Fact (Irreducible f) := ⟨hirr⟩
  let ψ : AdjoinRoot f →+* F :=
    AdjoinRoot.lift (Algebra.ofId (ZMod p) F).toRingHom α (minpoly.aeval (ZMod p) α)
  have hsurj : Function.Surjective ψ := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · obtain ⟨j, hj⟩ := hu (Units.mk0 y hy)
      refine ⟨AdjoinRoot.root f ^ j, ?_⟩
      rw [map_pow]
      have hroot : ψ (AdjoinRoot.root f) = α := AdjoinRoot.lift_root _
      rw [hroot]
      have hpow : (u ^ j : Fˣ) = Units.mk0 y hy := hj
      have hcoe := congrArg (fun z : Fˣ => (z : F)) hpow
      simpa [α] using hcoe
  exact ⟨p, f, hp, hmonic, hdeg, hirr, ⟨(RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩).symm⟩⟩

/-- Universal finite-field coverage of `algEval`: for EVERY finite field `F` (prime fields `ZMod p`
and arbitrary extension fields `𝔽_{p^e}`, including `𝔽₄`), there exists an injective encoding
`enc : F → ℕ` such that for every dimension `m` and every query point `x : Fin m → F`, there is an
oracle-independent query string `q : List Bool` with
`algEval A q = enc (multilinearExt F (oracleSlice A m) x)` for every Boolean oracle `A`. -/
theorem algEval_universal_finiteField (F : Type*) [Field F] [Fintype F] :
    ∃ enc : F → ℕ, Function.Injective enc ∧
      ∀ {m : ℕ} (x : Fin m → F), ∃ q : List Bool,
        ∀ A : Oracle, algEval A q = enc (multilinearExt F (oracleSlice A m) x) := by
  obtain ⟨p, f, hp, hf, _, hirr, ⟨e⟩⟩ := exists_monic_irreducible_equiv_adjoinRoot F
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun y => encodeAdjoinRoot hf (e y), (encodeAdjoinRoot_injective hf).comp e.injective, ?_⟩
  intro m x
  refine ⟨encodeFieldQuery hf (e ∘ x), fun A => ?_⟩
  rw [algEval_encodeFieldQuery A hp hf hirr (e ∘ x)]
  change encodeAdjoinRoot hf (multilinearExt (AdjoinRoot f) (oracleSlice A m) (e.toRingHom ∘ x)) = _
  rw [← map_multilinearExt e.toRingHom]
  rfl

/-- Explicit irreducible quadratic polynomial `X^2 + X + 1 ∈ (ZMod 2)[X]` defining `𝔽₄`. -/
noncomputable def f4Poly : Polynomial (ZMod 2) := monicPolyFromCoeffs 2 [1, 1]

theorem f4Poly_eq : f4Poly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [f4Poly, monicPolyFromCoeffs, Fin.sum_univ_two]
  · simp [f4Poly, monicPolyFromCoeffs, Fin.sum_univ_two, Polynomial.coeff_one]
  · simp [f4Poly, monicPolyFromCoeffs, Fin.sum_univ_two, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_monomial]
  · rw [f4Poly, monicPolyFromCoeffs_coeff_gt 2 [1, 1] (by simp)]
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]

theorem f4Poly_monic : f4Poly.Monic :=
  monicPolyFromCoeffs_monic Nat.prime_two [1, 1]

theorem f4Poly_natDegree : f4Poly.natDegree = 2 :=
  monicPolyFromCoeffs_natDegree Nat.prime_two [1, 1]

theorem f4Poly_irreducible : Irreducible f4Poly := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [f4Poly_natDegree] at h0
    omega
  · intro a b hab
    have hne0 : f4Poly ≠ 0 := f4Poly_monic.ne_zero
    have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
    have hdeg := Polynomial.natDegree_mul ha0 hb0
    rw [← hab, f4Poly_natDegree] at hdeg
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]))
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hroot : ∃ r : ZMod 2, a.eval r = 0 := by
          let c0 : ZMod 2 := a.coeff 0
          let c1 : ZMod 2 := a.coeff 1
          refine ⟨-(c0 / c1), ?_⟩
          have hlin : a = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
            ext k
            rcases k with _ | _ | k
            · simp [c0]
            · simp [c1]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
              simp
          have hlc : c1 ≠ 0 := by
            show a.coeff 1 ≠ 0
            rw [← ha1]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          rw [congrArg (fun q => q.eval (-(c0 / c1))) hlin]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C, mul_neg, mul_div_cancel₀ _ hlc,
            neg_add_cancel]
        obtain ⟨r, hr⟩ := hroot
        have hfroot : f4Poly.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        rw [f4Poly_eq] at hfroot
        have hr01 : r = 0 ∨ r = 1 := by
          have hlt : r.val < 2 := ZMod.val_lt r
          have hcast : (r.val : ZMod 2) = r := ZMod.natCast_zmod_val r
          interval_cases hv : r.val
          · left; simpa [hv] using hcast.symm
          · right; simpa [hv] using hcast.symm
        rcases hr01 with rfl | rfl
        · simp at hfroot
        · simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, one_pow] at hfroot
          have hval := congrArg ZMod.val hfroot
          have h1 : ((1 : ZMod 2) + 1 + 1).val = 1 := rfl
          have h0 : (0 : ZMod 2).val = 0 := rfl
          omega

/-- Concrete `𝔽₄` query theorem: `algEval` faithfully evaluates the multilinear extension over
`𝔽₄ = AdjoinRoot (X^2 + X + 1 : Polynomial (ZMod 2))` via `encodeFieldQuery f4Poly_monic`. -/
theorem algEval_F4 (A : Oracle) {m : ℕ} (x : Fin m → AdjoinRoot f4Poly) :
    algEval A (encodeFieldQuery f4Poly_monic x) =
      encodeAdjoinRoot f4Poly_monic (multilinearExt (AdjoinRoot f4Poly) (oracleSlice A m) x) :=
  algEval_encodeFieldQuery A Nat.prime_two f4Poly_monic f4Poly_irreducible x

/-! ## Section 3: Concrete Countable Algebraic Oracle Turing Machines -/

/-- A single-step instruction of a deterministic algebraic oracle Turing machine with `s` control
states and `r` unary counter registers. -/
inductive Instr (s r : ℕ) : Type
  | accept : Instr s r
  | reject : Instr s r
  | nop (next : Fin s) : Instr s r
  | readInput (onFalse onTrue onEnd : Fin s) : Instr s r
  | pushWork (tape : Bool) (b : Bool) (next : Fin s) : Instr s r
  | popWork (tape : Bool) (onFalse onTrue onEmpty : Fin s) : Instr s r
  | incReg (reg : Fin r) (next : Fin s) : Instr s r
  | decReg (reg : Fin r) (onZero onSucc : Fin s) : Instr s r
  | pushQuery (b : Bool) (next : Fin s) : Instr s r
  | clearQuery (next : Fin s) : Instr s r
  | queryOracle (next : Fin s) : Instr s r
  | popAns (onFalse onTrue onEmpty : Fin s) : Instr s r
  deriving DecidableEq

/-- Remap the target states of an instruction along `f : Fin s₁ → Fin s₂`. -/
def Instr.mapState {s₁ s₂ r : ℕ} (f : Fin s₁ → Fin s₂) : Instr s₁ r → Instr s₂ r
  | .accept => .accept
  | .reject => .reject
  | .nop next => .nop (f next)
  | .readInput onF onT onE => .readInput (f onF) (f onT) (f onE)
  | .pushWork tape b next => .pushWork tape b (f next)
  | .popWork tape onF onT onE => .popWork tape (f onF) (f onT) (f onE)
  | .incReg reg next => .incReg reg (f next)
  | .decReg reg onZ onS => .decReg reg (f onZ) (f onS)
  | .pushQuery b next => .pushQuery b (f next)
  | .clearQuery next => .clearQuery (f next)
  | .queryOracle next => .queryOracle (f next)
  | .popAns onF onT onE => .popAns (f onF) (f onT) (f onE)

/-- The data configuration (input tape, two work stacks, unary registers, query tape, and binary
oracle answer stack) of an algebraic oracle machine with `r` unary registers. -/
structure TapeConfig (r : ℕ) where
  input : List Bool
  workL : List Bool
  workR : List Bool
  regs : Fin r → ℕ
  query : List Bool
  ans : List Bool

/-- Initial tape configuration on input `x`, with empty stacks, zeroed registers, and empty
query and answer tapes. -/
def initTape (r : ℕ) (x : List Bool) : TapeConfig r where
  input := x
  workL := []
  workR := []
  regs := fun _ => 0
  query := []
  ans := []

/-- Execute one instruction on a tape configuration with numerical oracle `O`.
On `queryOracle`, loads the binary encoding `natToBits (O cfg.query)` onto `cfg.ans` in 1 step. -/
def stepInstr {s r : ℕ} (O : NumOracle) (instr : Instr s r) (cfg : TapeConfig r) :
    Sum Bool (Fin s × TapeConfig r) :=
  match instr with
  | .accept => Sum.inl true
  | .reject => Sum.inl false
  | .nop next => Sum.inr (next, cfg)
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
  | .queryOracle next => Sum.inr (next, { cfg with ans := natToBits (O cfg.query) })
  | .popAns onF onT onE =>
    match cfg.ans with
    | [] => Sum.inr (onE, cfg)
    | false :: rest => Sum.inr (onF, { cfg with ans := rest })
    | true :: rest => Sum.inr (onT, { cfg with ans := rest })

/-- Remapping states commutes with `stepInstr`. -/
theorem stepInstr_mapState {s₁ s₂ r : ℕ} (O : NumOracle) (f : Fin s₁ → Fin s₂)
    (instr : Instr s₁ r) (cfg : TapeConfig r) :
    stepInstr O (instr.mapState f) cfg =
      (stepInstr O instr cfg).map id (fun p => (f p.1, p.2)) := by
  cases instr with
  | accept | reject | nop _ | pushQuery _ _ | clearQuery _ | queryOracle _ | incReg _ _ => rfl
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
  | decReg reg _ _ =>
    simp only [Instr.mapState, stepInstr]
    cases cfg.regs reg <;> rfl
  | popAns _ _ _ =>
    simp only [Instr.mapState, stepInstr]
    cases cfg.ans with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Non-query instructions execute identically under any two numerical oracles. -/
theorem stepInstr_congr_nonQuery {s r : ℕ} (O₁ O₂ : NumOracle) (instr : Instr s r)
    (cfg : TapeConfig r) (h : ∀ next, instr ≠ .queryOracle next) :
    stepInstr O₁ instr cfg = stepInstr O₂ instr cfg := by
  cases instr with
  | accept | reject | nop _ | readInput _ _ _ | incReg _ _ | decReg _ _ _
  | pushQuery _ _ | clearQuery _ | popAns _ _ _ => rfl
  | pushWork tape _ _ => cases tape <;> rfl
  | popWork tape _ _ _ => cases tape <;> rfl
  | queryOracle next => exact absurd rfl (h next)

/-- A concrete deterministic algebraic oracle Turing machine with finite control, two work stacks,
unary counters, a query tape, and a binary answer stack. -/
structure AlgOracleTM where
  numStates : ℕ
  numRegs : ℕ
  start : Fin numStates
  trans : Fin numStates → Instr numStates numRegs

namespace AlgOracleTM

/-- Run machine `M` with numerical oracle `O` for at most `fuel` steps from `(st, cfg)`. -/
def runFrom (M : AlgOracleTM) (O : NumOracle) :
    ℕ → Fin M.numStates → TapeConfig M.numRegs → Option Bool
  | 0, _, _ => none
  | fuel + 1, st, cfg =>
    match stepInstr O (M.trans st) cfg with
    | Sum.inl b => some b
    | Sum.inr (st', cfg') => M.runFrom O fuel st' cfg'

theorem runFrom_succ (M : AlgOracleTM) (O : NumOracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) :
    M.runFrom O (fuel + 1) st cfg =
      match stepInstr O (M.trans st) cfg with
      | Sum.inl b => some b
      | Sum.inr (st', cfg') => M.runFrom O fuel st' cfg' := rfl

/-- Run machine `M` with numerical oracle `O` on input `x` for at most `t` steps. -/
def run (M : AlgOracleTM) (O : NumOracle) (t : ℕ) (x : List Bool) : Option Bool :=
  M.runFrom O t M.start (initTape M.numRegs x)

/-- Record the list of oracle queries made by `M` during up to `fuel` steps from `(st, cfg)`. -/
def queriesFrom (M : AlgOracleTM) (O : NumOracle) :
    ℕ → Fin M.numStates → TapeConfig M.numRegs → List (List Bool)
  | 0, _, _ => []
  | fuel + 1, st, cfg =>
    match M.trans st with
    | .queryOracle next =>
      cfg.query :: M.queriesFrom O fuel next { cfg with ans := natToBits (O cfg.query) }
    | instr =>
      match stepInstr O instr cfg with
      | Sum.inl _ => []
      | Sum.inr (st', cfg') => M.queriesFrom O fuel st' cfg'

/-- The list of oracle queries made by `M` on input `x` during up to `t` steps. -/
def queries (M : AlgOracleTM) (O : NumOracle) (t : ℕ) (x : List Bool) : List (List Bool) :=
  M.queriesFrom O t M.start (initTape M.numRegs x)

/-- Record the exact length-`fuel` transcript of numerical oracle answers received by `M` during
`fuel` steps from `(st, cfg)` (recording `0` on non-query or post-halting steps). -/
def traceAnswersFrom (M : AlgOracleTM) (O : NumOracle) :
    ℕ → Fin M.numStates → TapeConfig M.numRegs → List ℕ
  | 0, _, _ => []
  | fuel + 1, st, cfg =>
    match M.trans st with
    | .queryOracle next =>
      O cfg.query :: M.traceAnswersFrom O fuel next { cfg with ans := natToBits (O cfg.query) }
    | instr =>
      match stepInstr O instr cfg with
      | Sum.inl _ => List.replicate (fuel + 1) 0
      | Sum.inr (st', cfg') => 0 :: M.traceAnswersFrom O fuel st' cfg'

/-- Halting runs are monotone in the step budget. -/
theorem runFrom_mono (M : AlgOracleTM) (O : NumOracle) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) {b : Bool}
    (h : M.runFrom O t₁ st cfg = some b) :
    M.runFrom O t₂ st cfg = some b := by
  induction t₁ generalizing t₂ st cfg with
  | zero => simp [runFrom] at h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      simp only [runFrom] at h ⊢
      cases hstep : stepInstr O (M.trans st) cfg with
      | inl res => simpa [hstep] using h
      | inr nxt =>
        simp only [hstep] at h
        exact ih (Nat.le_of_succ_le_succ hle) nxt.1 nxt.2 h

/-- Halting runs from the initial configuration are monotone in the time bound. -/
theorem run_mono (M : AlgOracleTM) (O : NumOracle) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (x : List Bool) {b : Bool} (h : M.run O t₁ x = some b) :
    M.run O t₂ x = some b :=
  M.runFrom_mono O hle M.start (initTape M.numRegs x) h

/-- A single step increases the query tape length by at most `1`. -/
theorem stepInstr_query_length_le {s r : ℕ} (O : NumOracle) (instr : Instr s r)
    (cfg : TapeConfig r) {st' : Fin s} {cfg' : TapeConfig r}
    (h : stepInstr O instr cfg = Sum.inr (st', cfg')) :
    cfg'.query.length ≤ cfg.query.length + 1 := by
  cases instr with
  | accept | reject => simp [stepInstr] at h
  | nop _ => simp [stepInstr] at h; rcases h with ⟨_, rfl⟩; omega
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
  | queryOracle _ =>
    simp only [stepInstr, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    dsimp only; omega
  | popAns _ _ _ =>
    simp only [stepInstr] at h
    cases h_a : cfg.ans with
    | nil => simp [h_a] at h; rcases h with ⟨_, rfl⟩; omega
    | cons b rest =>
      cases b <;> (simp [h_a] at h; rcases h with ⟨_, rfl⟩; dsimp only; omega)

/-- Every oracle query made during `fuel` steps has length strictly less than
`cfg.query.length + fuel`. -/
theorem mem_queriesFrom_length_lt (M : AlgOracleTM) (O : NumOracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) {q : List Bool}
    (hq : q ∈ M.queriesFrom O fuel st cfg) :
    q.length < cfg.query.length + fuel := by
  induction fuel generalizing st cfg with
  | zero => simp [queriesFrom] at hq
  | succ fuel ih =>
    simp only [queriesFrom] at hq
    generalize M.trans st = instr at hq
    cases instr with
    | queryOracle next =>
      simp only [List.mem_cons] at hq
      rcases hq with rfl | htail
      · omega
      · have := ih next { cfg with ans := natToBits (O cfg.query) } htail
        dsimp only at this
        omega
    | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
    | decReg _ _ _ | pushQuery _ _ | clearQuery _ | popAns _ _ _ =>
      dsimp only at hq
      split at hq
      · simp at hq
      · rename_i st' cfg' hstep
        have hlen := stepInstr_query_length_le O _ cfg hstep
        have hlt := ih st' cfg' hq
        omega

/-- Every oracle query made during a `t`-step run has length strictly less than `t`. -/
theorem mem_queries_length_lt (M : AlgOracleTM) (O : NumOracle) (t : ℕ) (x : List Bool)
    {q : List Bool} (hq : q ∈ M.queries O t x) :
    q.length < t := by
  have := M.mem_queriesFrom_length_lt O t M.start (initTape M.numRegs x) hq
  simpa [initTape] using this

/-- The answer transcript has exact length `fuel`. -/
theorem length_traceAnswersFrom (M : AlgOracleTM) (O : NumOracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) :
    (M.traceAnswersFrom O fuel st cfg).length = fuel := by
  induction fuel generalizing st cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [traceAnswersFrom]
    generalize M.trans st = instr
    cases instr with
    | queryOracle next =>
      simp [ih]
    | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
    | decReg _ _ _ | pushQuery _ _ | clearQuery _ | popAns _ _ _ =>
      dsimp only
      split
      · simp
      · rename_i st' cfg' _
        simp [ih]

/-- Under an algebraic oracle `algEval A`, every entry in the `fuel`-step transcript from `cfg`
is strictly less than `2 ^ ((cfg.query.length + fuel) * (cfg.query.length + fuel))`. -/
theorem mem_traceAnswersFrom_lt (M : AlgOracleTM) (A : Oracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs) {a : ℕ}
    (ha : a ∈ M.traceAnswersFrom (algEval A) fuel st cfg) :
    a < 2 ^ ((cfg.query.length + fuel) * (cfg.query.length + fuel)) := by
  induction fuel generalizing st cfg with
  | zero => simp [traceAnswersFrom] at ha
  | succ fuel ih =>
    simp only [traceAnswersFrom] at ha
    generalize M.trans st = instr at ha
    cases instr with
    | queryOracle next =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | htail
      · exact lt_of_lt_of_le (algEval_lt_two_pow_sq A cfg.query)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      · have hsub := ih next { cfg with ans := natToBits (algEval A cfg.query) } htail
        dsimp only at hsub
        exact lt_of_lt_of_le hsub
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
    | decReg _ _ _ | pushQuery _ _ | clearQuery _ | popAns _ _ _ =>
      dsimp only at ha
      split at ha
      · simp only [List.mem_replicate, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, true_and] at ha
        subst ha
        exact Nat.two_pow_pos _
      · rename_i st' cfg' hstep
        simp only [List.mem_cons] at ha
        rcases ha with rfl | htail
        · exact Nat.two_pow_pos _
        · have hlen := stepInstr_query_length_le (algEval A) _ cfg hstep
          have hsub := ih st' cfg' htail
          exact lt_of_lt_of_le hsub
            (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (by omega)))

/-- If two numerical oracles agree on every query made by `M` under `O₁`, then `M` produces the
exact same result under `O₁` and `O₂`. -/
theorem runFrom_congr_queries (M : AlgOracleTM) (O₁ O₂ : NumOracle) (fuel : ℕ)
    (st : Fin M.numStates) (cfg : TapeConfig M.numRegs)
    (hagree : ∀ q ∈ M.queriesFrom O₁ fuel st cfg, O₁ q = O₂ q) :
    M.runFrom O₁ fuel st cfg = M.runFrom O₂ fuel st cfg := by
  induction fuel generalizing st cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [runFrom]
    by_cases hq : ∃ next, M.trans st = .queryOracle next
    · rcases hq with ⟨next, htr⟩
      have hhead : cfg.query ∈ M.queriesFrom O₁ (fuel + 1) st cfg := by
        simp [queriesFrom, htr]
      have hO : O₁ cfg.query = O₂ cfg.query := hagree cfg.query hhead
      simp only [htr, stepInstr, hO]
      apply ih
      intro q hmem
      apply hagree
      simp only [queriesFrom, htr, hO, List.mem_cons]
      exact Or.inr hmem
    · have hnq : ∀ next, M.trans st ≠ .queryOracle next := by
        intro next h; exact hq ⟨next, h⟩
      have heq : stepInstr O₁ (M.trans st) cfg = stepInstr O₂ (M.trans st) cfg :=
        stepInstr_congr_nonQuery O₁ O₂ (M.trans st) cfg hnq
      rw [heq]
      cases hstep : stepInstr O₂ (M.trans st) cfg with
      | inl _ => rfl
      | inr nxt =>
        apply ih
        intro q hmem
        apply hagree
        simp only [queriesFrom]
        generalize htr : M.trans st = instr
        rw [htr] at hnq heq hstep
        cases instr with
        | queryOracle next => exact absurd rfl (hnq next)
        | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _
        | incReg _ _ | decReg _ _ _ | pushQuery _ _ | clearQuery _ | popAns _ _ _ =>
          simpa [heq, hstep] using hmem

/-- If two numerical oracles agree on every query made during `M.run O₁ t x`, then `M` outputs
the same value under `O₁` and `O₂`. -/
theorem run_congr_queries (M : AlgOracleTM) (O₁ O₂ : NumOracle) (t : ℕ) (x : List Bool)
    (hagree : ∀ q ∈ M.queries O₁ t x, O₁ q = O₂ q) :
    M.run O₁ t x = M.run O₂ t x :=
  M.runFrom_congr_queries O₁ O₂ t M.start (initTape M.numRegs x) hagree

/-- If two numerical oracles agree on all query strings of length `< t`, then `M.run` for `t`
steps yields the exact same result under both oracles. -/
theorem run_congr_lt (M : AlgOracleTM) (O₁ O₂ : NumOracle) (t : ℕ) (x : List Bool)
    (hagree : ∀ q, q.length < t → O₁ q = O₂ q) :
    M.run O₁ t x = M.run O₂ t x :=
  M.run_congr_queries O₁ O₂ t x (fun q hq => hagree q (M.mem_queries_length_lt O₁ t x hq))

/-- Crucial algebraic locality theorem: if two Boolean oracles `A₁` and `A₂` agree on all strings
of length `< t`, then a `t`-step run of `M` with algebraic oracle `algEval A₁` produces the exact
same result as with `algEval A₂`. -/
theorem run_algEval_congr_lt (M : AlgOracleTM) (A₁ A₂ : Oracle) (t : ℕ) (x : List Bool)
    (hagree : ∀ w, w.length < t → A₁ w = A₂ w) :
    M.run (algEval A₁) t x = M.run (algEval A₂) t x :=
  M.run_congr_lt (algEval A₁) (algEval A₂) t x (fun _ hq =>
    algEval_congr_lt (fun w hw => hagree w (lt_trans hw hq)))

end AlgOracleTM

/-- Explicit equivalence between `Instr s r` and a nested sum of encodable types. -/
def instrEquiv (s r : ℕ) :
    Instr s r ≃
      Unit ⊕ Unit ⊕ Fin s ⊕ (Fin s × Fin s × Fin s) ⊕ (Bool × Bool × Fin s) ⊕
      (Bool × Fin s × Fin s × Fin s) ⊕ (Fin r × Fin s) ⊕ (Fin r × Fin s × Fin s) ⊕
      (Bool × Fin s) ⊕ Fin s ⊕ Fin s ⊕ (Fin s × Fin s × Fin s) where
  toFun
    | .accept => Sum.inl ()
    | .reject => Sum.inr (Sum.inl ())
    | .nop n => Sum.inr (Sum.inr (Sum.inl n))
    | .readInput a b c => Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b, c))))
    | .pushWork t b n => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, n)))))
    | .popWork t a b c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c))))))
    | .incReg g n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, n)))))))
    | .decReg g a b =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, a, b))))))))
    | .pushQuery b n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, n)))))))))
    | .clearQuery n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl n)))))))))
    | .queryOracle n =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl n))))))))))
    | .popAns a b c =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (a, b, c)))))))))))
  invFun
    | Sum.inl () => .accept
    | Sum.inr (Sum.inl ()) => .reject
    | Sum.inr (Sum.inr (Sum.inl n)) => .nop n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, b, c)))) => .readInput a b c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, n))))) => .pushWork t b n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, a, b, c)))))) => .popWork t a b c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, n))))))) => .incReg g n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, a, b)))))))) =>
      .decReg g a b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (b, n))))))))) => .pushQuery b n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl n))))))))) => .clearQuery n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl n)))))))))) => .queryOracle n
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (a, b, c))))))))))) => .popAns a b c
  left_inv i := by cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | n | ⟨a, b, c⟩ | ⟨t, b, n⟩ | ⟨t, a, b, c⟩ | ⟨g, n⟩ | ⟨g, a, b⟩ |
      ⟨b, n⟩ | n | n | ⟨a, b, c⟩ <;> rfl

instance (s r : ℕ) : Encodable (Instr s r) :=
  Encodable.ofEquiv _ (instrEquiv s r)

/-- Explicit equivalence packing an `AlgOracleTM` into a sigma type of encodable components. -/
def algOracleTMEquiv :
    AlgOracleTM ≃ (s : ℕ) × (r : ℕ) × Fin s × (Fin s → Instr s r) where
  toFun M := ⟨M.numStates, M.numRegs, M.start, M.trans⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by rcases p with ⟨s, r, st, tr⟩; rfl

instance : Encodable AlgOracleTM :=
  Encodable.ofEquiv _ algOracleTMEquiv

/-- A trivial 1-state rejecting machine, witnessing `Nonempty AlgOracleTM`. -/
def rejectTM : AlgOracleTM where
  numStates := 1
  numRegs := 0
  start := ⟨0, Nat.zero_lt_one⟩
  trans := fun _ => .reject

instance : Nonempty AlgOracleTM := ⟨rejectTM⟩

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

/-- There exists a surjection `ℕ → AlgOracleTM × Polynomial ℕ` enumerating all polynomial-time
algebraic oracle machine candidates. -/
theorem exists_surjective_enum :
    ∃ f : ℕ → AlgOracleTM × Polynomial ℕ, Function.Surjective f := by
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  exact exists_surjective_nat (AlgOracleTM × Polynomial ℕ)

/-! ## Section 4: Complexity Classes `P_O`, `NP_O`, `P_Alg`, `NP_Alg` and Inclusions -/

/-- Deterministic polynomial-time languages relative to an arbitrary numerical oracle `O`. -/
def P_With (O : NumOracle) : Set Language :=
  { L | ∃ (M : AlgOracleTM) (p : Polynomial ℕ),
    ∀ x : List Bool, M.run O (p.eval x.length) x = some (L x) }

/-- Nondeterministic polynomial-time languages relative to an arbitrary numerical oracle `O`. -/
def NP_With (O : NumOracle) : Set Language :=
  { L | ∃ (M : AlgOracleTM) (p q : Polynomial ℕ),
    ∀ x : List Bool,
      L x = true ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧
        M.run O (p.eval x.length) (encodePair x w) = some true }

/-- Standard relativized class `P^A` (Boolean oracle access). -/
def P_O (A : Oracle) : Set Language := P_With (boolOracle A)

/-- Standard relativized class `NP^A` (Boolean oracle access). -/
def NP_O (A : Oracle) : Set Language := NP_With (boolOracle A)

/-- Algebrized class `P^{\tilde{A}}` (multilinear extension oracle access over finite prime fields). -/
def P_Alg (A : Oracle) : Set Language := P_With (algEval A)

/-- Algebrized class `NP^{\tilde{A}}` (multilinear extension oracle access over finite prime fields). -/
def NP_Alg (A : Oracle) : Set Language := NP_With (algEval A)

/-- Helper machine simulating `M` on `x` when given `encodePair x []` on the input tape. -/
def ignoreWitnessTM (M : AlgOracleTM) : AlgOracleTM where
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

def ignoreWitnessDbl (M : AlgOracleTM) (st : Fin M.numStates) :
    Fin (ignoreWitnessTM M).numStates :=
  ⟨2 * st.val, by dsimp [ignoreWitnessTM]; omega⟩

def ignoreWitnessOdd (M : AlgOracleTM) (st : Fin M.numStates) :
    Fin (ignoreWitnessTM M).numStates :=
  ⟨2 * st.val + 1, by dsimp [ignoreWitnessTM]; omega⟩

theorem ignoreWitnessTM_trans_dbl (M : AlgOracleTM) (st : Fin M.numStates) :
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

theorem ignoreWitnessTM_trans_odd (M : AlgOracleTM) (st : Fin M.numStates) :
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

theorem stepInstr_nonReadInput {s r : ℕ} (O : NumOracle) (instr : Instr s r)
    (cfg cfg' : TapeConfig r) (hni : ∀ a b c, instr ≠ .readInput a b c)
    (hwL : cfg'.workL = cfg.workL) (hwR : cfg'.workR = cfg.workR)
    (hregs : cfg'.regs = cfg.regs) (hq : cfg'.query = cfg.query) (ha : cfg'.ans = cfg.ans) :
    stepInstr O instr cfg' =
      (stepInstr O instr cfg).map id (fun p => (p.1, { p.2 with input := cfg'.input })) ∧
    (∀ st' cfg₁, stepInstr O instr cfg = Sum.inr (st', cfg₁) → cfg₁.input = cfg.input) := by
  cases cfg with
  | mk in1 wL1 wR1 r1 q1 a1 =>
    cases cfg' with
    | mk in2 wL2 wR2 r2 q2 a2 =>
      dsimp only at hwL hwR hregs hq ha
      subst hwL hwR hregs hq ha
      cases instr with
      | readInput a b c => exact absurd rfl (hni a b c)
      | accept | reject | nop _ => simp [stepInstr]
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
      | queryOracle next => simp [stepInstr]
      | popAns onF onT onE =>
        cases a2 with
        | nil => simp [stepInstr]
        | cons b rest => cases b <;> simp [stepInstr]

def InputSim (x y : List Bool) : Prop :=
  y = encodePair x [] ∨ (x = [] ∧ y = [])

theorem ignoreWitnessTM_runFrom (M : AlgOracleTM) (O : NumOracle) :
    ∀ (t : ℕ) (st : Fin M.numStates) (cfg cfg' : TapeConfig M.numRegs) (b : Bool),
      InputSim cfg.input cfg'.input →
      cfg'.workL = cfg.workL → cfg'.workR = cfg.workR →
      cfg'.regs = cfg.regs → cfg'.query = cfg.query → cfg'.ans = cfg.ans →
      M.runFrom O t st cfg = some b →
      (ignoreWitnessTM M).runFrom O (2 * t) (ignoreWitnessDbl M st) cfg' = some b := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [AlgOracleTM.runFrom] at h
  | succ t ih =>
    intro st cfg cfg' b hsim hwL hwR hregs hq ha hrun
    simp only [AlgOracleTM.runFrom] at hrun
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
              (ignoreWitnessTM M).runFrom O (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
              (ignoreWitnessTM M).runFrom O (2 * t + 1) (ignoreWitnessDbl M onE)
                { cfg' with input := [] } := by
            simp [AlgOracleTM.runFrom, htr_dbl, stepInstr, hy, hxin]
          rw [hstep1]
          exact (ignoreWitnessTM M).runFrom_mono O (by omega) _ _
            (ih onE cfg { cfg' with input := [] } b (Or.inr ⟨hxin, rfl⟩) hwL hwR hregs hq ha hrun)
        | cons bit rest =>
          have hstep1 :
              (ignoreWitnessTM M).runFrom O (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
              (ignoreWitnessTM M).runFrom O (2 * t + 1) (ignoreWitnessOdd M st)
                { cfg' with input := bit :: encodePair rest [] } := by
            simp [AlgOracleTM.runFrom, htr_dbl, stepInstr, hy, hxin]
          rw [hstep1]
          cases bit with
          | false =>
            simp only [stepInstr, hxin] at hrun
            have hstep2 :
                (ignoreWitnessTM M).runFrom O (2 * t + 1) (ignoreWitnessOdd M st)
                  { cfg' with input := false :: encodePair rest [] } =
                (ignoreWitnessTM M).runFrom O (2 * t) (ignoreWitnessDbl M onF)
                  { cfg' with input := encodePair rest [] } := by
              simp [AlgOracleTM.runFrom, htr_odd, stepInstr]
            rw [hstep2]
            exact ih onF { cfg with input := rest } { cfg' with input := encodePair rest [] } b
              (Or.inl rfl) hwL hwR hregs hq ha hrun
          | true =>
            simp only [stepInstr, hxin] at hrun
            have hstep2 :
                (ignoreWitnessTM M).runFrom O (2 * t + 1) (ignoreWitnessOdd M st)
                  { cfg' with input := true :: encodePair rest [] } =
                (ignoreWitnessTM M).runFrom O (2 * t) (ignoreWitnessDbl M onT)
                  { cfg' with input := encodePair rest [] } := by
              simp [AlgOracleTM.runFrom, htr_odd, stepInstr]
            rw [hstep2]
            exact ih onT { cfg with input := rest } { cfg' with input := encodePair rest [] } b
              (Or.inl rfl) hwL hwR hregs hq ha hrun
      · simp only [stepInstr, hx] at hrun
        have hstep1 :
            (ignoreWitnessTM M).runFrom O (2 * t + 1 + 1) (ignoreWitnessDbl M st) cfg' =
            (ignoreWitnessTM M).runFrom O (2 * t + 1) (ignoreWitnessDbl M onE) cfg' := by
          simp [AlgOracleTM.runFrom, htr_dbl, stepInstr, hy]
        rw [hstep1]
        exact (ignoreWitnessTM M).runFrom_mono O (by omega) _ _
          (ih onE cfg cfg' b (Or.inr ⟨hx, hy⟩) hwL hwR hregs hq ha hrun)
    · have hni : ∀ a b c, M.trans st ≠ .readInput a b c := by
        intro a b c h; exact hri ⟨a, b, c, h⟩
      have htr_map : (ignoreWitnessTM M).trans (ignoreWitnessDbl M st) =
          (M.trans st).mapState (ignoreWitnessDbl M) := by
        rw [htr_dbl]
        generalize htr : M.trans st = instr
        rw [htr] at hni
        cases instr with
        | readInput a b c => exact absurd rfl (hni a b c)
        | accept | reject | nop _ | pushWork _ _ _ | popWork _ _ _ _ | incReg _ _
        | decReg _ _ _ | pushQuery _ _ | clearQuery _ | queryOracle _ | popAns _ _ _ => rfl
      obtain ⟨hrel, hin_pres⟩ := stepInstr_nonReadInput O (M.trans st) cfg cfg' hni
        hwL hwR hregs hq ha
      have hmap : stepInstr O ((M.trans st).mapState (ignoreWitnessDbl M)) cfg' =
          (stepInstr O (M.trans st) cfg).map id
            (fun p => (ignoreWitnessDbl M p.1, { p.2 with input := cfg'.input })) := by
        rw [stepInstr_mapState, hrel]
        cases stepInstr O (M.trans st) cfg <;> rfl
      have hstep_full :
          stepInstr O ((ignoreWitnessTM M).trans (ignoreWitnessDbl M st))
            (cfg' : TapeConfig (ignoreWitnessTM M).numRegs) =
          (stepInstr O (M.trans st) cfg).map id
            (fun p => (ignoreWitnessDbl M p.1,
              ({ p.2 with input := cfg'.input } : TapeConfig (ignoreWitnessTM M).numRegs))) :=
        (congrArg (fun i => stepInstr O i cfg') htr_map).trans hmap
      have ht2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [ht2]
      refine (AlgOracleTM.runFrom_succ (ignoreWitnessTM M) O (2 * t + 1)
        (ignoreWitnessDbl M st) cfg').trans ?_
      rw [hstep_full]
      cases hst : stepInstr O (M.trans st) cfg with
      | inl res => simpa [hst] using hrun
      | inr nxt =>
        simp only [hst, Sum.map_inr] at hrun ⊢
        have hin : nxt.2.input = cfg.input := hin_pres nxt.1 nxt.2 hst
        exact (ignoreWitnessTM M).runFrom_mono O (by omega) _ _
          (ih nxt.1 nxt.2 { nxt.2 with input := cfg'.input } b
            (hin.symm ▸ hsim) rfl rfl rfl rfl rfl hrun)

/-- For every numerical oracle `O`, `P_With O ⊆ NP_With O`. -/
theorem P_With_subset_NP_With (O : NumOracle) : P_With O ⊆ NP_With O := by
  rintro L ⟨M, p, hM⟩
  refine ⟨ignoreWitnessTM M, Polynomial.C 2 * p, 0, fun x => ?_⟩
  have hsim : (ignoreWitnessTM M).run O ((Polynomial.C 2 * p).eval x.length) (encodePair x []) =
      some (L x) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact ignoreWitnessTM_runFrom M O (p.eval x.length) M.start
      (initTape M.numRegs x) (initTape M.numRegs (encodePair x [])) (L x)
      (Or.inl rfl) rfl rfl rfl rfl rfl (hM x)
  constructor
  · intro hL
    refine ⟨[], by simp, ?_⟩
    simpa [hL] using hsim
  · rintro ⟨w, hw, hacc⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    rw [hsim] at hacc
    exact Option.some.inj hacc

/-- For every oracle `A`, `P^A ⊆ NP^A`. -/
theorem P_O_subset_NP_O (A : Oracle) : P_O A ⊆ NP_O A :=
  P_With_subset_NP_With (boolOracle A)

/-- For every oracle `A`, `P^{\tilde{A}} ⊆ NP^{\tilde{A}}`. -/
theorem P_Alg_subset_NP_Alg (A : Oracle) : P_Alg A ⊆ NP_Alg A :=
  P_With_subset_NP_With (algEval A)

/-- Exact-step simulation translating any `AlgOracleTM` using `boolOracle A` into an `AlgOracleTM`
using `algEval A`: 7 startup states initialize the query tape with `algBoolPrefix` (`𝔽₂ = AdjoinRoot X`),
and each original state `s` expands to an exact 8-step slot `[8*s .. 8*s+7]` maintaining the
invariant `cfg'.query = encodeBoolAsAlg cfg.query`. -/
def boolToAlgTM (M : AlgOracleTM) : AlgOracleTM where
  numStates := 8 * M.numStates + 7
  numRegs := M.numRegs
  start := ⟨8 * M.numStates, by omega⟩
  trans := fun st =>
    if h : st.val < 8 * M.numStates then
      let orig : Fin M.numStates := ⟨st.val / 8, by omega⟩
      let off : ℕ := st.val % 8
      let main : Fin M.numStates → Fin (8 * M.numStates + 7) := fun j => ⟨8 * j.val, by omega⟩
      let slot : Fin 8 → Fin (8 * M.numStates + 7) := fun k => ⟨8 * orig.val + k.val, by omega⟩
      match M.trans orig with
      | .pushQuery true next =>
        match off with
        | 0 => .nop (slot 1)
        | 1 => .nop (slot 2)
        | 2 => .nop (slot 3)
        | 3 => .nop (slot 4)
        | 4 => .nop (slot 5)
        | 5 => .pushQuery true (slot 6)
        | 6 => .pushQuery true (slot 7)
        | _ => .pushQuery false (main next)
      | .clearQuery next =>
        match off with
        | 0 => .clearQuery (slot 1)
        | 1 => .pushQuery true (slot 2)
        | 2 => .pushQuery false (slot 3)
        | 3 => .pushQuery true (slot 4)
        | 4 => .pushQuery true (slot 5)
        | 5 => .pushQuery false (slot 6)
        | 6 => .pushQuery false (slot 7)
        | _ => .pushQuery false (main next)
      | instr =>
        match off with
        | 0 => .nop (slot 1)
        | 1 => .nop (slot 2)
        | 2 => .nop (slot 3)
        | 3 => .nop (slot 4)
        | 4 => .nop (slot 5)
        | 5 => .nop (slot 6)
        | 6 => .nop (slot 7)
        | _ => instr.mapState main
    else
      let rem := st.val - 8 * M.numStates
      match rem with
      | 0 => .pushQuery true ⟨8 * M.numStates + 1, by omega⟩
      | 1 => .pushQuery false ⟨8 * M.numStates + 2, by omega⟩
      | 2 => .pushQuery true ⟨8 * M.numStates + 3, by omega⟩
      | 3 => .pushQuery true ⟨8 * M.numStates + 4, by omega⟩
      | 4 => .pushQuery false ⟨8 * M.numStates + 5, by omega⟩
      | 5 => .pushQuery false ⟨8 * M.numStates + 6, by omega⟩
      | _ => .pushQuery false ⟨8 * M.start.val, by omega⟩

def boolToAlgSlot (M : AlgOracleTM) (st : Fin M.numStates) (k : Fin 8) :
    Fin (boolToAlgTM M).numStates :=
  ⟨8 * st.val + k.val, by dsimp [boolToAlgTM]; omega⟩

def boolToAlgMain (M : AlgOracleTM) (st : Fin M.numStates) :
    Fin (boolToAlgTM M).numStates :=
  boolToAlgSlot M st 0

theorem stepInstr_encodeBoolAsAlg {s r : ℕ} (A : Oracle) (instr : Instr s r) (cfg : TapeConfig r)
    (h1 : ∀ next, instr ≠ .pushQuery true next) (h2 : ∀ next, instr ≠ .clearQuery next) :
    stepInstr (algEval A) instr { cfg with query := encodeBoolAsAlg cfg.query } =
      (stepInstr (boolOracle A) instr cfg).map id
        (fun p => (p.1, { p.2 with query := encodeBoolAsAlg p.2.query })) := by
  cases cfg with
  | mk inp wL wR regs qry ans =>
    cases instr with
    | accept | reject | nop _ | incReg _ _ => simp [stepInstr]
    | readInput _ _ _ =>
      cases inp with
      | nil => simp [stepInstr]
      | cons b _ => cases b <;> simp [stepInstr]
    | pushWork tape _ _ => cases tape <;> simp [stepInstr]
    | popWork tape _ _ _ =>
      cases tape with
      | false =>
        cases wL with
        | nil => simp [stepInstr]
        | cons b _ => cases b <;> simp [stepInstr]
      | true =>
        cases wR with
        | nil => simp [stepInstr]
        | cons b _ => cases b <;> simp [stepInstr]
    | decReg reg _ _ =>
      cases hrv : regs reg <;> simp [stepInstr, hrv]
    | pushQuery b next =>
      cases b with
      | true => exact absurd rfl (h1 next)
      | false =>
        simp only [stepInstr, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq, true_and]
        congr 1
        simp [encodeBoolAsAlg, encodeBoolBits, List.append_assoc]
    | clearQuery next => exact absurd rfl (h2 next)
    | queryOracle next =>
      simp [stepInstr, algEval_encodeBoolAsAlg]
    | popAns _ _ _ =>
      cases ans with
      | nil => simp [stepInstr]
      | cons b _ => cases b <;> simp [stepInstr]

theorem boolToAlgTM_trans_slot (M : AlgOracleTM) (st : Fin M.numStates) (k : Fin 8) :
    (boolToAlgTM M).trans (boolToAlgSlot M st k) =
      match M.trans st with
      | .pushQuery true next =>
        match k.val with
        | 0 => .nop (boolToAlgSlot M st 1)
        | 1 => .nop (boolToAlgSlot M st 2)
        | 2 => .nop (boolToAlgSlot M st 3)
        | 3 => .nop (boolToAlgSlot M st 4)
        | 4 => .nop (boolToAlgSlot M st 5)
        | 5 => .pushQuery true (boolToAlgSlot M st 6)
        | 6 => .pushQuery true (boolToAlgSlot M st 7)
        | _ => .pushQuery false (boolToAlgMain M next)
      | .clearQuery next =>
        match k.val with
        | 0 => .clearQuery (boolToAlgSlot M st 1)
        | 1 => .pushQuery true (boolToAlgSlot M st 2)
        | 2 => .pushQuery false (boolToAlgSlot M st 3)
        | 3 => .pushQuery true (boolToAlgSlot M st 4)
        | 4 => .pushQuery true (boolToAlgSlot M st 5)
        | 5 => .pushQuery false (boolToAlgSlot M st 6)
        | 6 => .pushQuery false (boolToAlgSlot M st 7)
        | _ => .pushQuery false (boolToAlgMain M next)
      | instr =>
        match k.val with
        | 0 => .nop (boolToAlgSlot M st 1)
        | 1 => .nop (boolToAlgSlot M st 2)
        | 2 => .nop (boolToAlgSlot M st 3)
        | 3 => .nop (boolToAlgSlot M st 4)
        | 4 => .nop (boolToAlgSlot M st 5)
        | 5 => .nop (boolToAlgSlot M st 6)
        | 6 => .nop (boolToAlgSlot M st 7)
        | _ => instr.mapState (boolToAlgMain M) := by
  have hlt : 8 * st.val + k.val < 8 * M.numStates := by omega
  have hdiv : (8 * st.val + k.val) / 8 = st.val := by omega
  have hmod : (8 * st.val + k.val) % 8 = k.val := by omega
  dsimp only [boolToAlgTM, boolToAlgSlot, boolToAlgMain]
  simp only [hlt, ↓reduceDIte, hdiv, hmod, Fin.val_zero, Nat.add_zero]
  cases M.trans st <;> rfl

theorem boolToAlgTM_runFrom_exact (M : AlgOracleTM) (A : Oracle) :
    ∀ (t : ℕ) (st : Fin M.numStates) (cfg : TapeConfig M.numRegs),
      (boolToAlgTM M).runFrom (algEval A) (8 * t) (boolToAlgMain M st)
        { cfg with query := encodeBoolAsAlg cfg.query } =
      M.runFrom (boolOracle A) t st cfg := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro st cfg
    have h8 : 8 * (t + 1) = 8 * t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h8]
    by_cases hpt : ∃ next, M.trans st = .pushQuery true next
    · rcases hpt with ⟨next, htr⟩
      have h0 : (boolToAlgTM M).trans (boolToAlgSlot M st 0) = .nop (boolToAlgSlot M st 1) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 0
      have h1 : (boolToAlgTM M).trans (boolToAlgSlot M st 1) = .nop (boolToAlgSlot M st 2) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 1
      have h2 : (boolToAlgTM M).trans (boolToAlgSlot M st 2) = .nop (boolToAlgSlot M st 3) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 2
      have h3 : (boolToAlgTM M).trans (boolToAlgSlot M st 3) = .nop (boolToAlgSlot M st 4) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 3
      have h4 : (boolToAlgTM M).trans (boolToAlgSlot M st 4) = .nop (boolToAlgSlot M st 5) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 4
      have h5 : (boolToAlgTM M).trans (boolToAlgSlot M st 5) =
          .pushQuery true (boolToAlgSlot M st 6) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 5
      have h6 : (boolToAlgTM M).trans (boolToAlgSlot M st 6) =
          .pushQuery true (boolToAlgSlot M st 7) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 6
      have h7 : (boolToAlgTM M).trans (boolToAlgSlot M st 7) =
          .pushQuery false (boolToAlgMain M next) := by
        simpa [htr] using boolToAlgTM_trans_slot M st 7
      change (boolToAlgTM M).runFrom (algEval A) (8 * t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
        (boolToAlgSlot M st 0) { cfg with query := encodeBoolAsAlg cfg.query } = _
      rw [AlgOracleTM.runFrom_succ, h0]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h1]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h2]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h3]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h4]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h5]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h6]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, h7]; dsimp only [stepInstr]
      rw [AlgOracleTM.runFrom_succ, htr]; dsimp only [stepInstr]
      have hq : encodeBoolAsAlg cfg.query ++ [true] ++ [true] ++ [false] =
          encodeBoolAsAlg (cfg.query ++ [true]) := by
        simp [encodeBoolAsAlg, encodeBoolBits, List.append_assoc]
      rw [hq]
      exact ih next { cfg with query := cfg.query ++ [true] }
    · by_cases hcl : ∃ next, M.trans st = .clearQuery next
      · rcases hcl with ⟨next, htr⟩
        have h0 : (boolToAlgTM M).trans (boolToAlgSlot M st 0) =
            .clearQuery (boolToAlgSlot M st 1) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 0
        have h1 : (boolToAlgTM M).trans (boolToAlgSlot M st 1) =
            .pushQuery true (boolToAlgSlot M st 2) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 1
        have h2 : (boolToAlgTM M).trans (boolToAlgSlot M st 2) =
            .pushQuery false (boolToAlgSlot M st 3) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 2
        have h3 : (boolToAlgTM M).trans (boolToAlgSlot M st 3) =
            .pushQuery true (boolToAlgSlot M st 4) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 3
        have h4 : (boolToAlgTM M).trans (boolToAlgSlot M st 4) =
            .pushQuery true (boolToAlgSlot M st 5) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 4
        have h5 : (boolToAlgTM M).trans (boolToAlgSlot M st 5) =
            .pushQuery false (boolToAlgSlot M st 6) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 5
        have h6 : (boolToAlgTM M).trans (boolToAlgSlot M st 6) =
            .pushQuery false (boolToAlgSlot M st 7) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 6
        have h7 : (boolToAlgTM M).trans (boolToAlgSlot M st 7) =
            .pushQuery false (boolToAlgMain M next) := by
          simpa [htr] using boolToAlgTM_trans_slot M st 7
        change (boolToAlgTM M).runFrom (algEval A) (8 * t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
          (boolToAlgSlot M st 0) { cfg with query := encodeBoolAsAlg cfg.query } = _
        rw [AlgOracleTM.runFrom_succ, h0]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h1]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h2]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h3]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h4]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h5]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h6]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, h7]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, htr]; dsimp only [stepInstr]
        have hq : ([] : List Bool) ++ [true] ++ [false] ++ [true] ++ [true] ++ [false] ++
            [false] ++ [false] = encodeBoolAsAlg [] := by
          simp [encodeBoolAsAlg, algBoolPrefix, encodeBoolBits]
        rw [hq]
        exact ih next { cfg with query := [] }
      · have h1 : ∀ next, M.trans st ≠ .pushQuery true next := fun next h => hpt ⟨next, h⟩
        have h2 : ∀ next, M.trans st ≠ .clearQuery next := fun next h => hcl ⟨next, h⟩
        have hslot_other : ∀ k : Fin 8,
            (boolToAlgTM M).trans (boolToAlgSlot M st k) =
              match k.val with
              | 0 => .nop (boolToAlgSlot M st 1)
              | 1 => .nop (boolToAlgSlot M st 2)
              | 2 => .nop (boolToAlgSlot M st 3)
              | 3 => .nop (boolToAlgSlot M st 4)
              | 4 => .nop (boolToAlgSlot M st 5)
              | 5 => .nop (boolToAlgSlot M st 6)
              | 6 => .nop (boolToAlgSlot M st 7)
              | _ => (M.trans st).mapState (boolToAlgMain M) := by
          intro k
          rw [boolToAlgTM_trans_slot]
          generalize htr : M.trans st = instr
          rw [htr] at h1 h2
          cases instr with
          | pushQuery b next =>
            cases b with
            | true => exact absurd rfl (h1 next)
            | false => rfl
          | clearQuery next => exact absurd rfl (h2 next)
          | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _
          | incReg _ _ | decReg _ _ _ | queryOracle _ | popAns _ _ _ => rfl
        have hs0 : (boolToAlgTM M).trans (boolToAlgSlot M st 0) = .nop (boolToAlgSlot M st 1) := by
          simpa using hslot_other 0
        have hs1 : (boolToAlgTM M).trans (boolToAlgSlot M st 1) = .nop (boolToAlgSlot M st 2) := by
          simpa using hslot_other 1
        have hs2 : (boolToAlgTM M).trans (boolToAlgSlot M st 2) = .nop (boolToAlgSlot M st 3) := by
          simpa using hslot_other 2
        have hs3 : (boolToAlgTM M).trans (boolToAlgSlot M st 3) = .nop (boolToAlgSlot M st 4) := by
          simpa using hslot_other 3
        have hs4 : (boolToAlgTM M).trans (boolToAlgSlot M st 4) = .nop (boolToAlgSlot M st 5) := by
          simpa using hslot_other 4
        have hs5 : (boolToAlgTM M).trans (boolToAlgSlot M st 5) = .nop (boolToAlgSlot M st 6) := by
          simpa using hslot_other 5
        have hs6 : (boolToAlgTM M).trans (boolToAlgSlot M st 6) = .nop (boolToAlgSlot M st 7) := by
          simpa using hslot_other 6
        have hs7 : (boolToAlgTM M).trans (boolToAlgSlot M st 7) =
            (M.trans st).mapState (boolToAlgMain M) := hslot_other 7
        change (boolToAlgTM M).runFrom (algEval A) (8 * t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
          (boolToAlgSlot M st 0) { cfg with query := encodeBoolAsAlg cfg.query } = _
        rw [AlgOracleTM.runFrom_succ, hs0]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs1]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs2]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs3]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs4]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs5]; dsimp only [stepInstr]
        rw [AlgOracleTM.runFrom_succ, hs6]; dsimp only [stepInstr]
        refine (AlgOracleTM.runFrom_succ (boolToAlgTM M) (algEval A) (8 * t)
          (boolToAlgSlot M st 7) { cfg with query := encodeBoolAsAlg cfg.query }).trans ?_
        have hmap :
            stepInstr (algEval A) ((M.trans st).mapState (boolToAlgMain M))
              { cfg with query := encodeBoolAsAlg cfg.query } =
            (stepInstr (boolOracle A) (M.trans st) cfg).map id
              (fun p => (boolToAlgMain M p.1, { p.2 with query := encodeBoolAsAlg p.2.query })) := by
          rw [stepInstr_mapState, stepInstr_encodeBoolAsAlg A (M.trans st) cfg h1 h2]
          cases stepInstr (boolOracle A) (M.trans st) cfg <;> rfl
        have hstep_full :
            stepInstr (algEval A) ((boolToAlgTM M).trans (boolToAlgSlot M st 7))
              ({ cfg with query := encodeBoolAsAlg cfg.query } :
                TapeConfig (boolToAlgTM M).numRegs) =
            (stepInstr (boolOracle A) (M.trans st) cfg).map id
              (fun p => (boolToAlgMain M p.1,
                ({ p.2 with query := encodeBoolAsAlg p.2.query } :
                  TapeConfig (boolToAlgTM M).numRegs))) :=
          (congrArg (fun i => stepInstr (algEval A) i
            ({ cfg with query := encodeBoolAsAlg cfg.query } :
              TapeConfig (boolToAlgTM M).numRegs)) hs7).trans hmap
        rw [hstep_full, AlgOracleTM.runFrom_succ]
        cases hstep : stepInstr (boolOracle A) (M.trans st) cfg with
        | inl b => rfl
        | inr nxt =>
          simp only [Sum.map_inr]
          exact ih nxt.1 nxt.2

def boolToAlgInit (M : AlgOracleTM) (k : Fin 7) : Fin (boolToAlgTM M).numStates :=
  ⟨8 * M.numStates + k.val, by dsimp [boolToAlgTM]; omega⟩

/-- Exact simulation of `M.run (boolOracle A) t x` by `(boolToAlgTM M).run (algEval A) (8 * t + 7) x`. -/
theorem boolToAlgTM_run (M : AlgOracleTM) (A : Oracle) (t : ℕ) (x : List Bool) :
    (boolToAlgTM M).run (algEval A) (8 * t + 7) x = M.run (boolOracle A) t x := by
  unfold AlgOracleTM.run
  have h0 : (boolToAlgTM M).trans (boolToAlgInit M 0) =
      .pushQuery true (boolToAlgInit M 1) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h1 : (boolToAlgTM M).trans (boolToAlgInit M 1) =
      .pushQuery false (boolToAlgInit M 2) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h2 : (boolToAlgTM M).trans (boolToAlgInit M 2) =
      .pushQuery true (boolToAlgInit M 3) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h3 : (boolToAlgTM M).trans (boolToAlgInit M 3) =
      .pushQuery true (boolToAlgInit M 4) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h4 : (boolToAlgTM M).trans (boolToAlgInit M 4) =
      .pushQuery false (boolToAlgInit M 5) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h5 : (boolToAlgTM M).trans (boolToAlgInit M 5) =
      .pushQuery false (boolToAlgInit M 6) := by
    simp [boolToAlgTM, boolToAlgInit]
  have h6 : (boolToAlgTM M).trans (boolToAlgInit M 6) =
      .pushQuery false (boolToAlgMain M M.start) := by
    simp [boolToAlgTM, boolToAlgInit, boolToAlgMain, boolToAlgSlot]
  have ht : 8 * t + 7 = 8 * t + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  rw [ht]
  have hstart : (boolToAlgTM M).start = boolToAlgInit M 0 := by
    apply Fin.ext; simp [boolToAlgTM, boolToAlgInit]
  rw [hstart]
  rw [AlgOracleTM.runFrom_succ, h0]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h1]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h2]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h3]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h4]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h5]; dsimp only [stepInstr]
  rw [AlgOracleTM.runFrom_succ, h6]; dsimp only [stepInstr]
  have hq : (initTape (boolToAlgTM M).numRegs x).query ++ [true] ++ [false] ++ [true] ++
      [true] ++ [false] ++ [false] ++ [false] =
      encodeBoolAsAlg (initTape M.numRegs x).query := by
    simp [initTape, encodeBoolAsAlg, algBoolPrefix, encodeBoolBits]
  rw [hq]
  exact boolToAlgTM_runFrom_exact M A t M.start (initTape M.numRegs x)

/-- Every language in `P^A` belongs to `P^{\tilde{A}}`. -/
theorem P_O_subset_P_Alg (A : Oracle) : P_O A ⊆ P_Alg A := by
  rintro L ⟨M, p, hM⟩
  refine ⟨boolToAlgTM M, Polynomial.C 8 * p + Polynomial.C 7, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [boolToAlgTM_run]
  exact hM x

/-- Every language in `NP^A` belongs to `NP^{\tilde{A}}`. -/
theorem NP_O_subset_NP_Alg (A : Oracle) : NP_O A ⊆ NP_Alg A := by
  rintro L ⟨M, p, q, hM⟩
  refine ⟨boolToAlgTM M, Polynomial.C 8 * p + Polynomial.C 7, q, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, boolToAlgTM_run]
  exact hM x

/-! ## Section 5: Composable Machine Blocks and Polynomial Evaluation -/

/-- A composable finite-state subroutine with `size` internal states (`0 .. size - 1`)
and a single distinguished exit state `Fin.last size`. -/
structure Block (r : ℕ) where
  size : ℕ
  body : Fin size → Instr (size + 1) r

namespace Block

/-- Exact multi-step execution relation within a `Block r`. -/
inductive Steps {r : ℕ} (O : NumOracle) (B : Block r) :
    ℕ → Fin (B.size + 1) → TapeConfig r → Fin (B.size + 1) → TapeConfig r → Prop
  | zero (st : Fin (B.size + 1)) (cfg : TapeConfig r) :
      Steps O B 0 st cfg st cfg
  | step {n : ℕ} {st st₁ st₂ : Fin (B.size + 1)} {cfg cfg₁ cfg₂ : TapeConfig r}
      (hlt : st.val < B.size)
      (hstep : stepInstr O (B.body ⟨st.val, hlt⟩) cfg = Sum.inr (st₁, cfg₁))
      (hrest : Steps O B n st₁ cfg₁ st₂ cfg₂) :
      Steps O B (n + 1) st cfg st₂ cfg₂

theorem Steps.step' {r : ℕ} {O : NumOracle} {B : Block r} {n : ℕ}
    (st : Fin B.size) {st₁ st₂ : Fin (B.size + 1)} {cfg cfg₁ cfg₂ : TapeConfig r}
    (hstep : stepInstr O (B.body st) cfg = Sum.inr (st₁, cfg₁))
    (hrest : Steps O B n st₁ cfg₁ st₂ cfg₂) :
    Steps O B (n + 1) ⟨st.val, Nat.lt_succ_of_lt st.isLt⟩ cfg st₂ cfg₂ :=
  Steps.step st.isLt hstep hrest

theorem Steps.trans {r : ℕ} {O : NumOracle} {B : Block r} {n₁ n₂ : ℕ}
    {st₀ st₁ st₂ : Fin (B.size + 1)} {cfg₀ cfg₁ cfg₂ : TapeConfig r}
    (h₁ : Steps O B n₁ st₀ cfg₀ st₁ cfg₁) (h₂ : Steps O B n₂ st₁ cfg₁ st₂ cfg₂) :
    Steps O B (n₁ + n₂) st₀ cfg₀ st₂ cfg₂ := by
  induction h₁ with
  | zero => simpa using h₂
  | step hlt hstep _ ih =>
    rw [Nat.add_right_comm]
    exact Steps.step hlt hstep (ih h₂)

/-- Complete execution of a `Block r` from entry state `0` to exit state `Fin.last B.size`
in exactly `n` steps. -/
def Exec {r : ℕ} (O : NumOracle) (B : Block r) (cfg₁ : TapeConfig r) (n : ℕ)
    (cfg₂ : TapeConfig r) : Prop :=
  Steps O B n ⟨0, Nat.zero_lt_succ B.size⟩ cfg₁ (Fin.last B.size) cfg₂

/-- Empty no-op block (`0` states, `0` steps). -/
def nop (r : ℕ) : Block r where
  size := 0
  body := fun i => Fin.elim0 i

theorem exec_nop {r : ℕ} (O : NumOracle) (cfg : TapeConfig r) :
    Exec O (nop r) cfg 0 cfg :=
  Steps.zero _ _

/-- Sequential composition of two blocks `B₁` and `B₂`. -/
def seq {r : ℕ} (B₁ B₂ : Block r) : Block r where
  size := B₁.size + B₂.size
  body := fun st =>
    if h : st.val < B₁.size then
      (B₁.body ⟨st.val, h⟩).mapState (fun j => ⟨j.val, by omega⟩)
    else
      (B₂.body ⟨st.val - B₁.size, by omega⟩).mapState (fun j => ⟨B₁.size + j.val, by omega⟩)

theorem steps_seq_left {r : ℕ} {O : NumOracle} (B₁ B₂ : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B₁.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps O B₁ n st₁ cfg₁ st₂ cfg₂) :
    Steps O (B₁.seq B₂) n ⟨st₁.val, by dsimp [seq]; omega⟩ cfg₁
      ⟨st₂.val, by dsimp [seq]; omega⟩ cfg₂ := by
  induction h with
  | zero st cfg => exact Steps.zero _ _
  | @step m st st' st'' cfg cfg' cfg'' hlt hstep _ ih =>
    have hlt' : st.val < (B₁.seq B₂).size := by dsimp [seq]; omega
    refine Steps.step hlt' ?_ ih
    simp only [seq, hlt, ↓reduceDIte, stepInstr_mapState, hstep, Sum.map_inr]

theorem steps_seq_right {r : ℕ} {O : NumOracle} (B₁ B₂ : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B₂.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps O B₂ n st₁ cfg₁ st₂ cfg₂) :
    Steps O (B₁.seq B₂) n ⟨B₁.size + st₁.val, by dsimp [seq]; omega⟩ cfg₁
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

theorem Exec.seq {r : ℕ} {O : NumOracle} {B₁ B₂ : Block r} {n₁ n₂ : ℕ}
    {cfg₀ cfg₁ cfg₂ : TapeConfig r}
    (h₁ : Exec O B₁ cfg₀ n₁ cfg₁) (h₂ : Exec O B₂ cfg₁ n₂ cfg₂) :
    Exec O (B₁.seq B₂) cfg₀ (n₁ + n₂) cfg₂ := by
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

/-- Convert a `Block r` into an `AlgOracleTM` that executes `B`, queries the oracle on the
resulting query tape, reads the response via `popAns`, and accepts iff the Boolean oracle
returned `true`. -/
def toQueryOracleTM {r : ℕ} (B : Block r) : AlgOracleTM where
  numStates := B.size + 4
  numRegs := r
  start := ⟨0, by omega⟩
  trans := fun st =>
    if h : st.val < B.size then
      (B.body ⟨st.val, h⟩).mapState (fun j => ⟨j.val, by omega⟩)
    else if st.val = B.size then
      .queryOracle ⟨B.size + 1, by omega⟩
    else if st.val = B.size + 1 then
      .popAns ⟨B.size + 2, by omega⟩ ⟨B.size + 3, by omega⟩ ⟨B.size + 2, by omega⟩
    else if st.val = B.size + 2 then
      .reject
    else
      .accept

theorem toQueryOracleTM_steps {r : ℕ} {O : NumOracle} (B : Block r) {n : ℕ}
    {st₁ st₂ : Fin (B.size + 1)} {cfg₁ cfg₂ : TapeConfig r}
    (h : Steps O B n st₁ cfg₁ st₂ cfg₂) (fuel : ℕ) :
    B.toQueryOracleTM.runFrom O (n + fuel) ⟨st₁.val, by dsimp [toQueryOracleTM]; omega⟩ cfg₁ =
      B.toQueryOracleTM.runFrom O fuel ⟨st₂.val, by dsimp [toQueryOracleTM]; omega⟩ cfg₂ := by
  induction h with
  | zero => simp
  | @step m st st' st'' cfg cfg' cfg'' hlt hstep _ ih =>
    rw [Nat.add_right_comm]
    simp only [AlgOracleTM.runFrom, toQueryOracleTM, hlt, ↓reduceDIte, stepInstr_mapState, hstep,
      Sum.map_inr]
    exact ih

/-- If `B` transforms `initTape r x` into `cfg` in `t` steps under `boolOracle A`, then
`B.toQueryOracleTM` outputs `some (A cfg.query)` within any budget `fuel ≥ t + 3`. -/
theorem toQueryOracleTM_run {r : ℕ} {A : Oracle} (B : Block r) {x : List Bool} {t : ℕ}
    {cfg : TapeConfig r} (h : Exec (boolOracle A) B (initTape r x) t cfg)
    {fuel : ℕ} (hfuel : t + 3 ≤ fuel) :
    B.toQueryOracleTM.run (boolOracle A) fuel x = some (A cfg.query) := by
  apply B.toQueryOracleTM.run_mono (boolOracle A) hfuel
  unfold AlgOracleTM.run
  have h1 := toQueryOracleTM_steps B h 3
  have hstart : (⟨0, by dsimp [toQueryOracleTM]; omega⟩ : Fin B.toQueryOracleTM.numStates) =
      B.toQueryOracleTM.start := rfl
  rw [hstart] at h1
  change B.toQueryOracleTM.runFrom (boolOracle A) (t + 3)
    B.toQueryOracleTM.start (initTape r x) = _
  rw [h1]
  cases hA : A cfg.query <;>
    simp [AlgOracleTM.runFrom, toQueryOracleTM, Fin.last, stepInstr, boolOracle, hA]

/-- Single-state block that pushes bit `b` onto the query tape in `1` step. -/
def pushQuery (r : ℕ) (b : Bool) : Block r where
  size := 1
  body := fun _ => .pushQuery b (Fin.last 1)

theorem exec_pushQuery {r : ℕ} (O : NumOracle) (b : Bool) (cfg : TapeConfig r) :
    Exec O (pushQuery r b) cfg 1 { cfg with query := cfg.query ++ [b] } :=
  Steps.step (by simp [pushQuery]) rfl (Steps.zero _ _)

/-- Single-state block that increments register `reg` in `1` step. -/
def incReg {r : ℕ} (reg : Fin r) : Block r where
  size := 1
  body := fun _ => .incReg reg (Fin.last 1)

theorem exec_incReg {r : ℕ} (O : NumOracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec O (incReg reg) cfg 1
      { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 1) } :=
  Steps.step (by simp [incReg]) rfl (Steps.zero _ _)

/-- Block that adds a fixed constant `c` to register `reg` in `c` steps. -/
def addConst {r : ℕ} (reg : Fin r) : ℕ → Block r
  | 0 => nop r
  | c + 1 => (incReg reg).seq (addConst reg c)

theorem exec_addConst {r : ℕ} (O : NumOracle) (reg : Fin r) (c : ℕ) (cfg : TapeConfig r) :
    Exec O (addConst reg c) cfg c
      { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + c) } := by
  induction c generalizing cfg with
  | zero =>
    have hcfg : { cfg with regs := Function.update cfg.regs reg (cfg.regs reg + 0) } = cfg := by
      cases cfg; simp
    rw [hcfg]
    exact exec_nop O cfg
  | succ c ih =>
    have h1 := exec_incReg O reg cfg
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

theorem exec_pushConstUnary {r : ℕ} (O : NumOracle) (k : ℕ) (cfg : TapeConfig r) :
    Exec O (pushConstUnary r k) cfg (k + 1)
      { cfg with query := cfg.query ++ List.replicate k true ++ [false] } := by
  induction k generalizing cfg with
  | zero => simpa [pushConstUnary] using exec_pushQuery O false cfg
  | succ k ih =>
    have h1 := exec_pushQuery O true cfg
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

theorem exec_pushUnary {r : ℕ} (O : NumOracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec O (pushUnary reg) cfg (2 * cfg.regs reg + 1)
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
    have hstep : stepInstr O ((pushUnary reg).body ⟨0, by simp [pushUnary]⟩) cfg =
        Sum.inr (Fin.last 2, cfg) := by
      simp [pushUnary, stepInstr, hk]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ k ih =>
    have hstep1 : stepInstr O ((pushUnary reg).body ⟨0, by simp [pushUnary]⟩) cfg =
        Sum.inr (⟨1, by simp [pushUnary]⟩, { cfg with regs := Function.update cfg.regs reg k }) := by
      simp [pushUnary, stepInstr, hk]
    let cfg1 : TapeConfig r := { cfg with regs := Function.update cfg.regs reg k }
    have hstep2 : stepInstr O ((pushUnary reg).body ⟨1, by simp [pushUnary]⟩) cfg1 =
        Sum.inr (⟨0, by simp [pushUnary]⟩, { cfg1 with query := cfg1.query ++ [true] }) := by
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

theorem exec_scanInput {r : ℕ} (O : NumOracle) (reg : Fin r) (cfg : TapeConfig r) :
    Exec O (scanInput reg) cfg (4 * cfg.input.length + 2)
      { cfg with
        input := []
        regs := Function.update cfg.regs reg (cfg.regs reg + cfg.input.length)
        query := cfg.query ++ (cfg.input.flatMap fun b => [true, b]) ++ [false] } := by
  generalize hx : cfg.input = x
  induction x generalizing cfg with
  | nil =>
    have hstep1 : stepInstr O ((scanInput reg).body ⟨0, by simp [scanInput]⟩) cfg =
        Sum.inr (⟨6, by simp [scanInput]⟩, cfg) := by
      simp [scanInput, stepInstr, hx]
    have hstep2 : stepInstr O ((scanInput reg).body ⟨6, by simp [scanInput]⟩) cfg =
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
      have hstep1 : stepInstr O ((scanInput reg).body ⟨0, by simp [scanInput]⟩) cfg =
          Sum.inr (⟨1, by simp [scanInput]⟩, { cfg with input := rest }) := by
        simp [scanInput, stepInstr, hx]
      let c1 : TapeConfig r := { cfg with input := rest }
      have hstep2 : stepInstr O ((scanInput reg).body ⟨1, by simp [scanInput]⟩) c1 =
          Sum.inr (⟨3, by simp [scanInput]⟩, { c1 with query := c1.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c2 : TapeConfig r := { c1 with query := c1.query ++ [true] }
      have hstep3 : stepInstr O ((scanInput reg).body ⟨3, by simp [scanInput]⟩) c2 =
          Sum.inr (⟨5, by simp [scanInput]⟩, { c2 with query := c2.query ++ [false] }) := by
        simp [scanInput, stepInstr]
      let c3 : TapeConfig r := { c2 with query := c2.query ++ [false] }
      have hstep4 : stepInstr O ((scanInput reg).body ⟨5, by simp [scanInput]⟩) c3 =
          Sum.inr (⟨0, by simp [scanInput]⟩,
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
      have hstep1 : stepInstr O ((scanInput reg).body ⟨0, by simp [scanInput]⟩) cfg =
          Sum.inr (⟨2, by simp [scanInput]⟩, { cfg with input := rest }) := by
        simp [scanInput, stepInstr, hx]
      let c1 : TapeConfig r := { cfg with input := rest }
      have hstep2 : stepInstr O ((scanInput reg).body ⟨2, by simp [scanInput]⟩) c1 =
          Sum.inr (⟨4, by simp [scanInput]⟩, { c1 with query := c1.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c2 : TapeConfig r := { c1 with query := c1.query ++ [true] }
      have hstep3 : stepInstr O ((scanInput reg).body ⟨4, by simp [scanInput]⟩) c2 =
          Sum.inr (⟨5, by simp [scanInput]⟩, { c2 with query := c2.query ++ [true] }) := by
        simp [scanInput, stepInstr]
      let c3 : TapeConfig r := { c2 with query := c2.query ++ [true] }
      have hstep4 : stepInstr O ((scanInput reg).body ⟨5, by simp [scanInput]⟩) c3 =
          Sum.inr (⟨0, by simp [scanInput]⟩,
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

abbrev rN : Fin 4 := 0
abbrev rAcc : Fin 4 := 1
abbrev rTmp : Fin 4 := 2
abbrev rNCopy : Fin 4 := 3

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

theorem mulAccByN_loop1 (O : NumOracle) (cfg : TapeConfig 4) (n a t : ℕ)
    (hregs : cfg.regs = regs4 n a t 0) :
    Steps O mulAccByN (2 * a + 1) ⟨0, by decide⟩ cfg
      ⟨2, by decide⟩ { cfg with regs := regs4 n 0 (t + a) 0 } := by
  induction a generalizing cfg t with
  | zero =>
    have hstep : stepInstr O (mulAccByN.body ⟨0, by decide⟩) cfg =
        Sum.inr (⟨2, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 n 0 (t + 0) 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ a ih =>
    have hstep1 : stepInstr O (mulAccByN.body ⟨0, by decide⟩) cfg =
        Sum.inr (⟨1, by decide⟩, { cfg with regs := regs4 n a t 0 }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rAcc]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t 0 }
    have hstep2 : stepInstr O (mulAccByN.body ⟨1, by decide⟩) c1 =
        Sum.inr (⟨0, by decide⟩, { c1 with regs := regs4 n a (t + 1) 0 }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rTmp]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n a (t + 1) 0 }
    have hrest := ih c2 (t + 1) rfl
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 hrest)
    have ht : 2 * a + 1 + 1 + 1 = 2 * (a + 1) + 1 := by omega
    have ha : t + 1 + a = t + (a + 1) := by omega
    rw [ht] at hcomb
    simpa [c2, c1, ha] using hcomb

theorem mulAccByN_loop2a (O : NumOracle) (cfg : TapeConfig 4) (n a t c : ℕ)
    (hregs : cfg.regs = regs4 n a t c) :
    Steps O mulAccByN (3 * n + 1) ⟨3, by decide⟩ cfg
      ⟨6, by decide⟩ { cfg with regs := regs4 0 (a + n) t (c + n) } := by
  induction n generalizing cfg a c with
  | zero =>
    have hstep : stepInstr O (mulAccByN.body ⟨3, by decide⟩) cfg =
        Sum.inr (⟨6, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 0 (a + 0) t (c + 0) } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ n ih =>
    have hstep1 : stepInstr O (mulAccByN.body ⟨3, by decide⟩) cfg =
        Sum.inr (⟨4, by decide⟩, { cfg with regs := regs4 n a t c }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rN]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t c }
    have hstep2 : stepInstr O (mulAccByN.body ⟨4, by decide⟩) c1 =
        Sum.inr (⟨5, by decide⟩, { c1 with regs := regs4 n a t (c + 1) }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rNCopy]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n a t (c + 1) }
    have hstep3 : stepInstr O (mulAccByN.body ⟨5, by decide⟩) c2 =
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

theorem mulAccByN_loop2b (O : NumOracle) (cfg : TapeConfig 4) (n a t c : ℕ)
    (hregs : cfg.regs = regs4 n a t c) :
    Steps O mulAccByN (2 * c + 1) ⟨6, by decide⟩ cfg
      ⟨2, by decide⟩ { cfg with regs := regs4 (n + c) a t 0 } := by
  induction c generalizing cfg n with
  | zero =>
    have hstep : stepInstr O (mulAccByN.body ⟨6, by decide⟩) cfg =
        Sum.inr (⟨2, by decide⟩, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 (n + 0) a t 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ c ih =>
    have hstep1 : stepInstr O (mulAccByN.body ⟨6, by decide⟩) cfg =
        Sum.inr (⟨7, by decide⟩, { cfg with regs := regs4 n a t c }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rNCopy]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t c }
    have hstep2 : stepInstr O (mulAccByN.body ⟨7, by decide⟩) c1 =
        Sum.inr (⟨6, by decide⟩, { c1 with regs := regs4 (n + 1) a t c }) := by
      simp [mulAccByN, stepInstr, c1, update_regs4_rN]
    let c2 : TapeConfig 4 := { c1 with regs := regs4 (n + 1) a t c }
    have hrest := ih c2 (n + 1) rfl
    have hcomb := Steps.step' _ hstep1 (Steps.step' _ hstep2 hrest)
    have ht : 2 * c + 1 + 1 + 1 = 2 * (c + 1) + 1 := by omega
    have hn : n + 1 + c = n + (c + 1) := by omega
    rw [ht] at hcomb
    simpa [c2, c1, hn] using hcomb

theorem mulAccByN_loop2 (O : NumOracle) (cfg : TapeConfig 4) (n a t : ℕ)
    (hregs : cfg.regs = regs4 n a t 0) :
    Steps O mulAccByN (t * (5 * n + 3) + 1) ⟨2, by decide⟩ cfg
      (Fin.last 8) { cfg with regs := regs4 n (a + t * n) 0 0 } := by
  induction t generalizing cfg a with
  | zero =>
    have hstep : stepInstr O (mulAccByN.body ⟨2, by decide⟩) cfg =
        Sum.inr (Fin.last 8, cfg) := by
      simp [mulAccByN, stepInstr, hregs]
    have hcfg : { cfg with regs := regs4 n (a + 0 * n) 0 0 } = cfg := by
      cases cfg; simp_all
    rw [hcfg, Nat.zero_mul]
    exact Steps.step' _ hstep (Steps.zero _ _)
  | succ t ih =>
    have hstep1 : stepInstr O (mulAccByN.body ⟨2, by decide⟩) cfg =
        Sum.inr (⟨3, by decide⟩, { cfg with regs := regs4 n a t 0 }) := by
      simp [mulAccByN, stepInstr, hregs, update_regs4_rTmp]
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n a t 0 }
    have h2a := mulAccByN_loop2a O c1 n a t 0 rfl
    let c2 : TapeConfig 4 := { c1 with regs := regs4 0 (a + n) t (0 + n) }
    have h2b := mulAccByN_loop2b O c2 0 (a + n) t (0 + n) rfl
    let c3 : TapeConfig 4 := { c2 with regs := regs4 (0 + (0 + n)) (a + n) t 0 }
    have hrest := ih c3 (a + n) (by simp [c3])
    have h12 := Steps.step' _ hstep1 (h2a.trans (h2b.trans hrest))
    have ht : 3 * n + 1 + (2 * (0 + n) + 1 + (t * (5 * n + 3) + 1)) + 1 =
        (t + 1) * (5 * n + 3) + 1 := by ring
    have ha : a + n + t * n = a + (t + 1) * n := by ring
    rw [ht] at h12
    simpa [c3, c2, c1, ha] using h12

theorem exec_mulAccByN (O : NumOracle) (cfg : TapeConfig 4) (n a : ℕ)
    (hregs : cfg.regs = regs4 n a 0 0) :
    Exec O mulAccByN cfg (a * (5 * n + 5) + 2)
      { cfg with regs := regs4 n (a * n) 0 0 } := by
  have h1 := mulAccByN_loop1 O cfg n a 0 hregs
  let c1 : TapeConfig 4 := { cfg with regs := regs4 n 0 (0 + a) 0 }
  have h2 := mulAccByN_loop2 O c1 n 0 (0 + a) rfl
  have hcomb := h1.trans h2
  have ht : 2 * a + 1 + ((0 + a) * (5 * n + 3) + 1) = a * (5 * n + 5) + 2 := by ring
  rw [ht] at hcomb
  have hzero : 0 + (0 + a) * n = a * n := by ring
  dsimp only [c1] at hcomb
  rw [hzero] at hcomb
  exact hcomb

noncomputable def evalPolyVal : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * evalPolyVal cs

noncomputable def evalPolySteps : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs =>
    evalPolySteps cs + evalPolyVal cs * (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) +
      Polynomial.C (2 + c)

def evalCoeffs : List ℕ → Block 4
  | [] => nop 4
  | c :: cs => ((evalCoeffs cs).seq mulAccByN).seq (addConst rAcc c)

theorem exec_evalCoeffs (O : NumOracle) (cs : List ℕ) (cfg : TapeConfig 4) (n : ℕ)
    (hregs : cfg.regs = regs4 n 0 0 0) :
    Exec O (evalCoeffs cs) cfg ((evalPolySteps cs).eval n)
      { cfg with regs := regs4 n ((evalPolyVal cs).eval n) 0 0 } := by
  induction cs generalizing cfg with
  | nil =>
    have hcfg : { cfg with regs := regs4 n 0 0 0 } = cfg := by cases cfg; simp_all
    simpa [evalCoeffs, evalPolySteps, evalPolyVal, hcfg] using exec_nop O cfg
  | cons c cs ih =>
    have h1 := ih cfg hregs
    let c1 : TapeConfig 4 := { cfg with regs := regs4 n ((evalPolyVal cs).eval n) 0 0 }
    have h2 := exec_mulAccByN O c1 n ((evalPolyVal cs).eval n) rfl
    let c2 : TapeConfig 4 := { c1 with regs := regs4 n ((evalPolyVal cs).eval n * n) 0 0 }
    have h3 := exec_addConst O rAcc c c2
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

noncomputable def evalPoly (p : Polynomial ℕ) : Block 4 :=
  evalCoeffs (polyCoeffs p)

noncomputable def polyEvalSteps (p : Polynomial ℕ) : Polynomial ℕ :=
  evalPolySteps (polyCoeffs p)

theorem exec_evalPoly (O : NumOracle) (p : Polynomial ℕ) (cfg : TapeConfig 4) (n : ℕ)
    (hregs : cfg.regs = regs4 n 0 0 0) :
    Exec O (evalPoly p) cfg ((polyEvalSteps p).eval n)
      { cfg with regs := regs4 n (p.eval n) 0 0 } := by
  simpa [evalPoly, polyEvalSteps, evalPolyVal_polyCoeffs_eval] using
    exec_evalCoeffs O (polyCoeffs p) cfg n hregs

end Block

/-! ## Section 6: Half 1 — Collapsing Algebraic Oracle (`aaronson_wigderson_collapse`) -/

/-- Prefix-free unary-padded encoding of `(e, x, m, t)` for the stratified universal algebraic
oracle. Its length is `e + 2 * x.length + m + t + 4 > t`, ensuring non-circular well-founded
recursion on length. -/
def encodeUni (e : ℕ) (x : List Bool) (m t : ℕ) : List Bool :=
  List.replicate e true ++ [false] ++
  (x.flatMap fun b => [true, b]) ++ [false] ++
  List.replicate m true ++ [false] ++
  List.replicate t true ++ [false]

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

/-- The stratified Aaronson–Wigderson collapsing universal oracle, defined by well-founded
recursion on query length `q.length`. On an encoded query `encodeUni e x m t`, it decides
whether the algebraic oracle machine `M_e` accepts `(x, w)` within `t` steps under
`algEval algUnivOracle` for some witness `w` of length `≤ m`. Because a `t`-step algebraic
run only depends on the oracle on strings of length `< t < |encodeUni e x m t|`, the recursion
is completely non-circular. -/
noncomputable def algUnivOracle (q : List Bool) : Bool :=
  match decodeUni q with
  | none => false
  | some (e, x, m, t) =>
    match Encodable.decode (α := AlgOracleTM) e with
    | none => false
    | some M =>
      let A_prev : Oracle := fun q' =>
        if q'.length < q.length then algUnivOracle q' else false
      @decide (∃ w : List Bool, w.length ≤ m ∧
        M.run (algEval A_prev) t (encodePair x w) = some true)
        (Classical.propDecidable _)
termination_by q.length

/-- Characterization of `algUnivOracle` on encoded universal queries via `run_algEval_congr_lt`. -/
theorem algUnivOracle_encodeUni (M : AlgOracleTM) (x : List Bool) (m t : ℕ) :
    algUnivOracle (encodeUni (Encodable.encode M) x m t) = true ↔
      ∃ w : List Bool, w.length ≤ m ∧
        M.run (algEval algUnivOracle) t (encodePair x w) = some true := by
  rw [algUnivOracle]
  simp only [decodeUni_encodeUni, Encodable.encodek, decide_eq_true_eq]
  have hlt : t < (encodeUni (Encodable.encode M) x m t).length :=
    lt_length_encodeUni (Encodable.encode M) x m t
  constructor <;> rintro ⟨w, hw, hrun⟩ <;> refine ⟨w, hw, ?_⟩
  · rwa [M.run_algEval_congr_lt _ algUnivOracle t (encodePair x w) (fun q hq => by
      have : q.length < (encodeUni (Encodable.encode M) x m t).length := lt_trans hq hlt
      simp [this])] at hrun
  · rwa [M.run_algEval_congr_lt _ algUnivOracle t (encodePair x w) (fun q hq => by
      have : q.length < (encodeUni (Encodable.encode M) x m t).length := lt_trans hq hlt
      simp [this])]

/-- Deterministic polynomial-time block constructing `encodeUni e x (q(|x|)) (p(|x|))` on the
query tape. -/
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
  Polynomial.C 3

theorem exec_uniQueryBlock (O : NumOracle) (e : ℕ) (p q : Polynomial ℕ) (x : List Bool) :
    ∃ cfg : TapeConfig 4,
      cfg.query = encodeUni e x (q.eval x.length) (p.eval x.length) ∧
      Block.Exec O (uniQueryBlock e p q) (initTape 4 x)
        ((uniQueryTimePoly e p q).eval x.length - 3) cfg := by
  have hinit : (initTape 4 x).regs = Block.regs4 0 0 0 0 := by
    funext ⟨i, hi⟩; interval_cases i <;> rfl
  have h1 := Block.exec_pushConstUnary O e (initTape 4 x)
  set c1 : TapeConfig 4 :=
    { initTape 4 x with query := (initTape 4 x).query ++ List.replicate e true ++ [false] }
  have h2 := Block.exec_scanInput O Block.rN c1
  set c2 : TapeConfig 4 :=
    { c1 with
      input := []
      regs := Function.update c1.regs Block.rN (c1.regs Block.rN + c1.input.length)
      query := c1.query ++ (c1.input.flatMap fun b => [true, b]) ++ [false] }
  have hc2_regs : c2.regs = Block.regs4 x.length 0 0 0 := by
    have hc1r : c1.regs = Block.regs4 0 0 0 0 := hinit
    have hc1i : c1.input = x := rfl
    simp [c2, hc1r, hc1i, Block.update_regs4_rN]
  have h3 := Block.exec_evalPoly O q c2 x.length hc2_regs
  set c3 : TapeConfig 4 := { c2 with regs := Block.regs4 x.length (q.eval x.length) 0 0 }
  have h4 := Block.exec_pushUnary O Block.rAcc c3
  set c4 : TapeConfig 4 :=
    { c3 with
      regs := Function.update c3.regs Block.rAcc 0
      query := c3.query ++ List.replicate (c3.regs Block.rAcc) true }
  have h5 := Block.exec_pushQuery O false c4
  set c5 : TapeConfig 4 := { c4 with query := c4.query ++ [false] }
  have hc5_regs : c5.regs = Block.regs4 x.length 0 0 0 := by
    simp [c5, c4, c3, Block.update_regs4_rAcc]
  have h6 := Block.exec_evalPoly O p c5 x.length hc5_regs
  set c6 : TapeConfig 4 := { c5 with regs := Block.regs4 x.length (p.eval x.length) 0 0 }
  have h7 := Block.exec_pushUnary O Block.rAcc c6
  set c7 : TapeConfig 4 :=
    { c6 with
      regs := Function.update c6.regs Block.rAcc 0
      query := c6.query ++ List.replicate (c6.regs Block.rAcc) true }
  have h8 := Block.exec_pushQuery O false c7
  set c8 : TapeConfig 4 := { c7 with query := c7.query ++ [false] }
  have hcomb := ((((((h1.seq h2).seq h3).seq h4).seq h5).seq h6).seq h7).seq h8
  refine ⟨c8, ?_, ?_⟩
  · simp [c8, c7, c6, c5, c4, c3, c2, c1, initTape, encodeUni, List.append_assoc]
  · have ht : e + 1 + (4 * c1.input.length + 2) + (Block.polyEvalSteps q).eval x.length +
        (2 * c3.regs Block.rAcc + 1) + 1 + (Block.polyEvalSteps p).eval x.length +
        (2 * c6.regs Block.rAcc + 1) + 1 =
        (uniQueryTimePoly e p q).eval x.length - 3 := by
      simp only [c1, c3, c6, initTape, Block.regs4_1, uniQueryTimePoly,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    rw [ht] at hcomb
    exact hcomb

/-- Every language in `NP^{\widetilde{algUnivOracle}}` is already in `P^{algUnivOracle}`. -/
theorem NP_Alg_subset_P_O_algUnivOracle :
    NP_Alg algUnivOracle ⊆ P_O algUnivOracle := by
  rintro L ⟨M, p, q, hL⟩
  let e := Encodable.encode M
  refine ⟨(uniQueryBlock e p q).toQueryOracleTM, uniQueryTimePoly e p q, fun x => ?_⟩
  obtain ⟨cfg, hq, hexec⟩ := exec_uniQueryBlock (boolOracle algUnivOracle) e p q x
  have hge3 : 3 ≤ (uniQueryTimePoly e p q).eval x.length := by
    simp only [uniQueryTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hrun := Block.toQueryOracleTM_run (uniQueryBlock e p q) hexec
    (fuel := (uniQueryTimePoly e p q).eval x.length) (by omega)
  rw [hrun, hq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [algUnivOracle_encodeUni M x (q.eval x.length) (p.eval x.length), ← hL x]

/-- Under `algUnivOracle`, `P^{\tilde{A}} = NP^{\tilde{A}}`. -/
theorem P_Alg_eq_NP_Alg_algUnivOracle : P_Alg algUnivOracle = NP_Alg algUnivOracle :=
  Set.Subset.antisymm (P_Alg_subset_NP_Alg algUnivOracle)
    (NP_Alg_subset_P_O_algUnivOracle.trans (P_O_subset_P_Alg algUnivOracle))

/-- Under `algUnivOracle`, `NP^A ⊆ P^{\tilde{A}}`. -/
theorem NP_O_subset_P_Alg_algUnivOracle : NP_O algUnivOracle ⊆ P_Alg algUnivOracle :=
  (NP_O_subset_NP_Alg algUnivOracle).trans P_Alg_eq_NP_Alg_algUnivOracle.symm.subset

/-- Aaronson–Wigderson (2009), Collapsing Direction (Definition 2.3 and Theorem 5.1; No Algebrizing
Proof of `P ≠ NP`): there exists an oracle `A` such that `NP^{\tilde{A}} ⊆ P^A` (placing the
extension oracle on the `NP` side and the Boolean oracle on the `P` side) and, as an additional
conclusion, `P^{\tilde{A}} = NP^{\tilde{A}}`. -/
theorem aaronson_wigderson_collapse :
    ∃ A : Oracle, NP_Alg A ⊆ P_O A ∧ P_Alg A = NP_Alg A :=
  ⟨algUnivOracle, NP_Alg_subset_P_O_algUnivOracle, P_Alg_eq_NP_Alg_algUnivOracle⟩

/-! ## Section 7: Half 2 — Separating Algebraic Oracle (`aaronson_wigderson_separation`) -/

/-- The canonical Aaronson–Wigderson `NP^B` language:
`x ∈ pairDiffLang B` iff there exists a bitstring `w` of length `|x|` such that
`B (false :: w) ≠ B (true :: w)`. -/
def pairDiffLang (B : Oracle) : Language :=
  fun x => decide (∃ f : Fin x.length → Bool,
    B (false :: List.ofFn f) ≠ B (true :: List.ofFn f))

theorem pairDiffLang_eq_true_iff (B : Oracle) (x : List Bool) :
    pairDiffLang B x = true ↔
      ∃ w : List Bool, w.length = x.length ∧ B (false :: w) ≠ B (true :: w) := by
  simp only [pairDiffLang, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn f, List.length_ofFn, hf⟩
  · rintro ⟨w, hw, hne⟩
    refine ⟨fun i => w.get (i.cast hw.symm), ?_⟩
    have hof : List.ofFn (fun i : Fin x.length => w.get (i.cast hw.symm)) = w := by
      apply List.ext_getElem (by simp [hw])
      intro i hi₁ hi₂
      simp
    rwa [hof]

/-- Explicit 28-state `AlgOracleTM` verifier for `pairDiffLang B` using `boolOracle B`.
Given `encodePair x w`:
1. Counts `|x|` into register `0`.
2. Checks `|w| = |x|` while building `false :: w` on `query` and `w.reverse` on `workL`.
3. Queries `B (false :: w)` and stores the bit in register `1`.
4. Reverses `workL` into `workR`, copies `workR` onto `query` after `true` (yielding `true :: w`),
   queries `B (true :: w)`, and accepts iff `B (false :: w) ≠ B (true :: w)`. -/
def pairDiffVerifier : AlgOracleTM where
  numStates := 28
  numRegs := 2
  start := 0
  trans := fun st =>
    match st.val with
    | 0 => .readInput 2 1 27
    | 1 => .readInput 3 3 27
    | 2 => .pushQuery false 4
    | 3 => .incReg 0 0
    | 4 => .readInput 5 6 10
    | 5 => .pushQuery false 7
    | 6 => .pushQuery true 8
    | 7 => .pushWork false false 9
    | 8 => .pushWork false true 9
    | 9 => .decReg 0 27 4
    | 10 => .decReg 0 11 27
    | 11 => .queryOracle 12
    | 12 => .popAns 27 13 14
    | 13 => .incReg 1 14
    | 14 => .clearQuery 15
    | 15 => .pushQuery true 16
    | 16 => .popWork false 17 18 19
    | 17 => .pushWork true false 16
    | 18 => .pushWork true true 16
    | 19 => .popWork true 20 21 22
    | 20 => .pushQuery false 19
    | 21 => .pushQuery true 19
    | 22 => .queryOracle 23
    | 23 => .popAns 27 24 25
    | 24 => .decReg 1 26 27
    | 25 => .decReg 1 27 26
    | 26 => .accept
    | _ => .reject

theorem pairDiffVerifier_reject (O : NumOracle) (fuel : ℕ) (cfg : TapeConfig 2) :
    pairDiffVerifier.runFrom O fuel (27 : Fin 28) cfg ≠ some true := by
  cases fuel with
  | zero => simp [AlgOracleTM.runFrom]
  | succ fuel => simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]

theorem pairDiffVerifier_phase1 (O : NumOracle) (x w : List Bool) (k fuel : ℕ)
    (cfg : TapeConfig 2) (hin : cfg.input = encodePair x w) (hreg : cfg.regs (0 : Fin 2) = k) :
    pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel) (0 : Fin 28) cfg =
      pairDiffVerifier.runFrom O fuel (2 : Fin 28)
        ⟨w, cfg.workL, cfg.workR,
          Function.update cfg.regs (0 : Fin 2) (k + x.length), cfg.query, cfg.ans⟩ := by
  induction x generalizing k cfg with
  | nil =>
    have hupd : cfg.regs = Function.update cfg.regs (0 : Fin 2) (k + ([] : List Bool).length) := by
      funext i
      fin_cases i
      · simp [hreg]
      · simp
    have ht : 3 * ([] : List Bool).length + 1 + fuel = fuel + 1 := by simp; omega
    rw [ht]
    have h1 : pairDiffVerifier.runFrom O (fuel + 1) (0 : Fin 28) cfg =
        pairDiffVerifier.runFrom O fuel (2 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
    exact h1.trans (congrArg (pairDiffVerifier.runFrom O fuel (2 : Fin 28))
      (congrArg (fun r => TapeConfig.mk w cfg.workL cfg.workR r cfg.query cfg.ans) hupd))
  | cons b x ih =>
    have ht : 3 * (b :: x).length + 1 + fuel = 3 * x.length + 1 + fuel + 1 + 1 + 1 := by
      simp; omega
    rw [ht]
    have h1 : pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel + 1 + 1 + 1) (0 : Fin 28) cfg =
        pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel + 1 + 1) (1 : Fin 28)
          ⟨b :: encodePair x w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
    have h2 : pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel + 1 + 1) (1 : Fin 28)
          ⟨b :: encodePair x w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ =
        pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel + 1) (3 : Fin 28)
          ⟨encodePair x w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]
    have h3 : pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel + 1) (3 : Fin 28)
          ⟨encodePair x w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ =
        pairDiffVerifier.runFrom O (3 * x.length + 1 + fuel) (0 : Fin 28)
          ⟨encodePair x w, cfg.workL, cfg.workR,
            Function.update cfg.regs (0 : Fin 2) (k + 1), cfg.query, cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hreg]
    rw [h1, h2, h3]
    have hrec := ih (k + 1)
      ⟨encodePair x w, cfg.workL, cfg.workR,
        Function.update cfg.regs (0 : Fin 2) (k + 1), cfg.query, cfg.ans⟩ rfl (by simp)
    have hupd : Function.update (Function.update cfg.regs (0 : Fin 2) (k + 1)) (0 : Fin 2)
        (k + 1 + x.length) =
        Function.update cfg.regs (0 : Fin 2) (k + (b :: x).length) := by
      funext i
      fin_cases i
      · simp; omega
      · simp
    exact hrec.trans (congrArg (pairDiffVerifier.runFrom O fuel (2 : Fin 28))
      (congrArg (fun r => TapeConfig.mk w cfg.workL cfg.workR r cfg.query cfg.ans) hupd))

theorem pairDiffVerifier_step2_cons (O : NumOracle) (b : Bool) (w : List Bool) (k f : ℕ)
    (cfg : TapeConfig 2) (hin : cfg.input = b :: w) (hreg : cfg.regs (0 : Fin 2) = k + 1) :
    pairDiffVerifier.runFrom O (f + 4) (4 : Fin 28) cfg =
      pairDiffVerifier.runFrom O f (4 : Fin 28)
        ⟨w, b :: cfg.workL, cfg.workR,
          Function.update cfg.regs (0 : Fin 2) k, cfg.query ++ [b], cfg.ans⟩ := by
  cases b with
  | false =>
    have h1 : pairDiffVerifier.runFrom O (f + 4) (4 : Fin 28) cfg =
        pairDiffVerifier.runFrom O (f + 3) (5 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
    have h2 : pairDiffVerifier.runFrom O (f + 3) (5 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ =
        pairDiffVerifier.runFrom O (f + 2) (7 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [false], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]
    have h3 : pairDiffVerifier.runFrom O (f + 2) (7 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [false], cfg.ans⟩ =
        pairDiffVerifier.runFrom O (f + 1) (9 : Fin 28)
          ⟨w, false :: cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [false], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]
    have h4 : pairDiffVerifier.runFrom O (f + 1) (9 : Fin 28)
          ⟨w, false :: cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [false], cfg.ans⟩ =
        pairDiffVerifier.runFrom O f (4 : Fin 28)
          ⟨w, false :: cfg.workL, cfg.workR,
            Function.update cfg.regs (0 : Fin 2) k, cfg.query ++ [false], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hreg]
    rw [h1, h2, h3, h4]
  | true =>
    have h1 : pairDiffVerifier.runFrom O (f + 4) (4 : Fin 28) cfg =
        pairDiffVerifier.runFrom O (f + 3) (6 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
    have h2 : pairDiffVerifier.runFrom O (f + 3) (6 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ =
        pairDiffVerifier.runFrom O (f + 2) (8 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [true], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]
    have h3 : pairDiffVerifier.runFrom O (f + 2) (8 : Fin 28)
          ⟨w, cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [true], cfg.ans⟩ =
        pairDiffVerifier.runFrom O (f + 1) (9 : Fin 28)
          ⟨w, true :: cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [true], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr]
    have h4 : pairDiffVerifier.runFrom O (f + 1) (9 : Fin 28)
          ⟨w, true :: cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [true], cfg.ans⟩ =
        pairDiffVerifier.runFrom O f (4 : Fin 28)
          ⟨w, true :: cfg.workL, cfg.workR,
            Function.update cfg.regs (0 : Fin 2) k, cfg.query ++ [true], cfg.ans⟩ := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hreg]
    rw [h1, h2, h3, h4]

theorem pairDiffVerifier_phase2_eq (O : NumOracle) (w : List Bool) (fuel : ℕ)
    (cfg : TapeConfig 2) (hin : cfg.input = w) (hreg : cfg.regs (0 : Fin 2) = w.length) :
    pairDiffVerifier.runFrom O (4 * w.length + 2 + fuel) (4 : Fin 28) cfg =
      pairDiffVerifier.runFrom O fuel (11 : Fin 28)
        ⟨[], w.reverse ++ cfg.workL, cfg.workR,
          Function.update cfg.regs (0 : Fin 2) 0, cfg.query ++ w, cfg.ans⟩ := by
  induction w generalizing cfg with
  | nil =>
    have ht : 4 * ([] : List Bool).length + 2 + fuel = fuel + 1 + 1 := by simp; omega
    rw [ht]
    have hupd : cfg.regs = Function.update cfg.regs (0 : Fin 2) 0 := by
      funext i
      fin_cases i
      · simp [hreg]
      · simp
    have h1 : pairDiffVerifier.runFrom O (fuel + 1 + 1) (4 : Fin 28) cfg =
        pairDiffVerifier.runFrom O fuel (11 : Fin 28) cfg := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin, hreg]
    have hcfg : cfg = ⟨[], ([] : List Bool).reverse ++ cfg.workL, cfg.workR,
        Function.update cfg.regs (0 : Fin 2) 0, cfg.query ++ [], cfg.ans⟩ := by
      cases cfg
      simp only [List.reverse_nil, List.nil_append, List.append_nil, TapeConfig.mk.injEq,
        true_and, and_true]
      exact ⟨hin, hupd⟩
    exact h1.trans (congrArg (pairDiffVerifier.runFrom O fuel (11 : Fin 28)) hcfg)
  | cons b w ih =>
    have ht : 4 * (b :: w).length + 2 + fuel = (4 * w.length + 2 + fuel) + 4 := by simp; omega
    rw [ht]
    rw [pairDiffVerifier_step2_cons O b w w.length (4 * w.length + 2 + fuel) cfg hin
      (by simpa using hreg)]
    let c1 : TapeConfig 2 :=
      ⟨w, b :: cfg.workL, cfg.workR,
        Function.update cfg.regs (0 : Fin 2) w.length, cfg.query ++ [b], cfg.ans⟩
    have hrec := ih c1 rfl (by simp [c1])
    have hcfg : (⟨[], w.reverse ++ c1.workL, c1.workR,
          Function.update c1.regs (0 : Fin 2) 0, c1.query ++ w, c1.ans⟩ : TapeConfig 2) =
        ⟨[], (b :: w).reverse ++ cfg.workL, cfg.workR,
          Function.update cfg.regs (0 : Fin 2) 0, cfg.query ++ (b :: w), cfg.ans⟩ := by
      simp only [c1, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        TapeConfig.mk.injEq, true_and, and_true]
      funext i
      fin_cases i <;> simp
    exact hrec.trans (congrArg (pairDiffVerifier.runFrom O fuel (11 : Fin 28)) hcfg)

theorem pairDiffVerifier_phase2_ne (O : NumOracle) (w : List Bool) (k fuel : ℕ)
    (cfg : TapeConfig 2) (hin : cfg.input = w) (hreg : cfg.regs (0 : Fin 2) = k)
    (hne : w.length ≠ k) :
    pairDiffVerifier.runFrom O fuel (4 : Fin 28) cfg ≠ some true := by
  induction w generalizing k fuel cfg with
  | nil =>
    cases k with
    | zero => exact absurd rfl hne
    | succ k =>
      cases fuel with
      | zero => simp [AlgOracleTM.runFrom]
      | succ f1 =>
        have hs1 : pairDiffVerifier.runFrom O (f1 + 1) (4 : Fin 28) cfg =
            pairDiffVerifier.runFrom O f1 (10 : Fin 28) cfg := by
          simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
        rw [hs1]
        cases f1 with
        | zero => simp [AlgOracleTM.runFrom]
        | succ f2 =>
          have hs2 : pairDiffVerifier.runFrom O (f2 + 1) (10 : Fin 28) cfg =
              pairDiffVerifier.runFrom O f2 (27 : Fin 28)
                ⟨cfg.input, cfg.workL, cfg.workR,
                  Function.update cfg.regs (0 : Fin 2) k, cfg.query, cfg.ans⟩ := by
            simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hreg]
          rw [hs2]
          exact pairDiffVerifier_reject O f2 _
  | cons b w ih =>
    cases fuel with
    | zero => simp [AlgOracleTM.runFrom]
    | succ f1 =>
      cases f1 with
      | zero =>
        have hs1 : pairDiffVerifier.runFrom O 1 (4 : Fin 28) cfg = none := by
          cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
        simp [hs1]
      | succ f2 =>
        cases f2 with
        | zero =>
          have hs2 : pairDiffVerifier.runFrom O 2 (4 : Fin 28) cfg = none := by
            cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
          simp [hs2]
        | succ f3 =>
          cases f3 with
          | zero =>
            have hs3 : pairDiffVerifier.runFrom O 3 (4 : Fin 28) cfg = none := by
              cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin]
            simp [hs3]
          | succ f4 =>
            cases k with
            | zero =>
              have hs4 : pairDiffVerifier.runFrom O (f4 + 4) (4 : Fin 28) cfg =
                  pairDiffVerifier.runFrom O f4 (27 : Fin 28)
                    ⟨w, b :: cfg.workL, cfg.workR, cfg.regs, cfg.query ++ [b], cfg.ans⟩ := by
                cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hin, hreg]
              rw [hs4]
              exact pairDiffVerifier_reject O f4 _
            | succ k =>
              rw [pairDiffVerifier_step2_cons O b w k f4 cfg hin hreg]
              exact ih k f4 _ rfl (Function.update_self (0 : Fin 2) k cfg.regs)
                (by simp at hne; omega)

theorem pairDiffVerifier_rev (O : NumOracle) (l : List Bool) (fuel : ℕ) (cfg : TapeConfig 2)
    (hwL : cfg.workL = l) :
    pairDiffVerifier.runFrom O (2 * l.length + 1 + fuel) (16 : Fin 28) cfg =
      pairDiffVerifier.runFrom O fuel (19 : Fin 28)
        ⟨cfg.input, [], l.reverse ++ cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
  induction l generalizing cfg with
  | nil =>
    have ht : 2 * ([] : List Bool).length + 1 + fuel = fuel + 1 := by simp; omega
    rw [ht]
    have h1 : pairDiffVerifier.runFrom O (fuel + 1) (16 : Fin 28) cfg =
        pairDiffVerifier.runFrom O fuel (19 : Fin 28) cfg := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hwL]
    have hcfg : cfg = ⟨cfg.input, [], ([] : List Bool).reverse ++ cfg.workR,
        cfg.regs, cfg.query, cfg.ans⟩ := by
      cases cfg; simp_all
    exact h1.trans (congrArg (pairDiffVerifier.runFrom O fuel (19 : Fin 28)) hcfg)
  | cons b l ih =>
    have ht : 2 * (b :: l).length + 1 + fuel = (2 * l.length + 1 + fuel) + 1 + 1 := by simp; omega
    rw [ht]
    have hstep : pairDiffVerifier.runFrom O ((2 * l.length + 1 + fuel) + 1 + 1) (16 : Fin 28) cfg =
        pairDiffVerifier.runFrom O (2 * l.length + 1 + fuel) (16 : Fin 28)
          ⟨cfg.input, l, b :: cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hwL]
    rw [hstep]
    have hrec := ih ⟨cfg.input, l, b :: cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ rfl
    have hcfg : (⟨cfg.input, [], l.reverse ++ (b :: cfg.workR),
          cfg.regs, cfg.query, cfg.ans⟩ : TapeConfig 2) =
        ⟨cfg.input, [], (b :: l).reverse ++ cfg.workR, cfg.regs, cfg.query, cfg.ans⟩ := by
      simp [List.reverse_cons, List.append_assoc]
    exact hrec.trans (congrArg (pairDiffVerifier.runFrom O fuel (19 : Fin 28)) hcfg)

theorem pairDiffVerifier_copy (O : NumOracle) (l : List Bool) (fuel : ℕ) (cfg : TapeConfig 2)
    (hwR : cfg.workR = l) :
    pairDiffVerifier.runFrom O (2 * l.length + 1 + fuel) (19 : Fin 28) cfg =
      pairDiffVerifier.runFrom O fuel (22 : Fin 28)
        ⟨cfg.input, cfg.workL, [], cfg.regs, cfg.query ++ l, cfg.ans⟩ := by
  induction l generalizing cfg with
  | nil =>
    have ht : 2 * ([] : List Bool).length + 1 + fuel = fuel + 1 := by simp; omega
    rw [ht]
    have h1 : pairDiffVerifier.runFrom O (fuel + 1) (19 : Fin 28) cfg =
        pairDiffVerifier.runFrom O fuel (22 : Fin 28) cfg := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hwR]
    have hcfg : cfg = ⟨cfg.input, cfg.workL, [], cfg.regs, cfg.query ++ [], cfg.ans⟩ := by
      cases cfg; simp_all
    exact h1.trans (congrArg (pairDiffVerifier.runFrom O fuel (22 : Fin 28)) hcfg)
  | cons b l ih =>
    have ht : 2 * (b :: l).length + 1 + fuel = (2 * l.length + 1 + fuel) + 1 + 1 := by simp; omega
    rw [ht]
    have hstep : pairDiffVerifier.runFrom O ((2 * l.length + 1 + fuel) + 1 + 1) (19 : Fin 28) cfg =
        pairDiffVerifier.runFrom O (2 * l.length + 1 + fuel) (19 : Fin 28)
          ⟨cfg.input, cfg.workL, l, cfg.regs, cfg.query ++ [b], cfg.ans⟩ := by
      cases b <;> simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, hwR]
    rw [hstep]
    have hrec := ih ⟨cfg.input, cfg.workL, l, cfg.regs, cfg.query ++ [b], cfg.ans⟩ rfl
    have hcfg : (⟨cfg.input, cfg.workL, [], cfg.regs, cfg.query ++ [b] ++ l, cfg.ans⟩ :
          TapeConfig 2) =
        ⟨cfg.input, cfg.workL, [], cfg.regs, cfg.query ++ (b :: l), cfg.ans⟩ := by
      simp [List.append_assoc]
    exact hrec.trans (congrArg (pairDiffVerifier.runFrom O fuel (22 : Fin 28)) hcfg)

theorem pairDiffVerifier_phase3 (B : Oracle) (w : List Bool) (cfg : TapeConfig 2)
    (hwL : cfg.workL = w.reverse) (hwR : cfg.workR = [])
    (hreg1 : cfg.regs (1 : Fin 2) = 0) (hq : cfg.query = false :: w)
    {fuel : ℕ} (hfuel : 4 * w.length + 11 ≤ fuel) :
    pairDiffVerifier.runFrom (boolOracle B) fuel (11 : Fin 28) cfg =
      some (decide (B (false :: w) ≠ B (true :: w))) := by
  cases hB1 : B (false :: w) with
  | false =>
    apply pairDiffVerifier.runFrom_mono (boolOracle B) (t₁ := 4 * w.length + 10) (by omega)
    have ht1 : 4 * w.length + 10 = (2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) + 4 := by
      simp; omega
    rw [ht1]
    let c1 : TapeConfig 2 := ⟨cfg.input, cfg.workL, cfg.workR, cfg.regs, [true], []⟩
    have hs : pairDiffVerifier.runFrom (boolOracle B)
          ((2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) + 4) (11 : Fin 28) cfg =
        pairDiffVerifier.runFrom (boolOracle B)
          (2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) (16 : Fin 28) c1 := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, boolOracle, hq, hB1, c1]
    rw [hs, pairDiffVerifier_rev (boolOracle B) w.reverse (2 * w.length + 1 + 4) c1 hwL]
    let c2 : TapeConfig 2 := ⟨c1.input, [], w.reverse.reverse ++ c1.workR, c1.regs, c1.query, c1.ans⟩
    have hwR' : c2.workR = w := by simp [c2, c1, hwR]
    change pairDiffVerifier.runFrom (boolOracle B) (2 * w.length + 1 + 4) (19 : Fin 28) c2 = _
    rw [pairDiffVerifier_copy (boolOracle B) w 4 c2 hwR']
    let c3 : TapeConfig 2 := ⟨c2.input, c2.workL, [], c2.regs, c2.query ++ w, c2.ans⟩
    have hq3 : c3.query = true :: w := by simp [c3, c2, c1]
    have hr3 : c3.regs (1 : Fin 2) = 0 := hreg1
    change pairDiffVerifier.runFrom (boolOracle B) 4 (22 : Fin 28) c3 = _
    cases hB2 : B (true :: w) <;>
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, boolOracle, hq3, hr3, hB2]
  | true =>
    apply pairDiffVerifier.runFrom_mono (boolOracle B) (t₁ := 4 * w.length + 11) (by omega)
    have ht1 : 4 * w.length + 11 = (2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) + 5 := by
      simp; omega
    rw [ht1]
    let c1 : TapeConfig 2 :=
      ⟨cfg.input, cfg.workL, cfg.workR, Function.update cfg.regs (1 : Fin 2) 1, [true], []⟩
    have hs : pairDiffVerifier.runFrom (boolOracle B)
          ((2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) + 5) (11 : Fin 28) cfg =
        pairDiffVerifier.runFrom (boolOracle B)
          (2 * w.reverse.length + 1 + (2 * w.length + 1 + 4)) (16 : Fin 28) c1 := by
      generalize 2 * w.reverse.length + 1 + (2 * w.length + 1 + 4) = rem
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, boolOracle, hq, hB1, hreg1, c1]
      rfl
    rw [hs, pairDiffVerifier_rev (boolOracle B) w.reverse (2 * w.length + 1 + 4) c1 hwL]
    let c2 : TapeConfig 2 := ⟨c1.input, [], w.reverse.reverse ++ c1.workR, c1.regs, c1.query, c1.ans⟩
    have hwR' : c2.workR = w := by simp [c2, c1, hwR]
    change pairDiffVerifier.runFrom (boolOracle B) (2 * w.length + 1 + 4) (19 : Fin 28) c2 = _
    rw [pairDiffVerifier_copy (boolOracle B) w 4 c2 hwR']
    let c3 : TapeConfig 2 := ⟨c2.input, c2.workL, [], c2.regs, c2.query ++ w, c2.ans⟩
    have hq3 : c3.query = true :: w := by simp [c3, c2, c1]
    have hr3 : c3.regs (1 : Fin 2) = 1 := by simp [c3, c2, c1]
    change pairDiffVerifier.runFrom (boolOracle B) 4 (22 : Fin 28) c3 = _
    cases hB2 : B (true :: w) <;>
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, boolOracle, hq3, hr3, hB2]

/-- For every oracle `B`, `pairDiffLang B` belongs to `NP^B`. -/
theorem pairDiffLang_mem_NP_O (B : Oracle) : pairDiffLang B ∈ NP_O B := by
  refine ⟨pairDiffVerifier, Polynomial.C 11 * Polynomial.X + Polynomial.C 16, Polynomial.X,
    fun x => ?_⟩
  rw [pairDiffLang_eq_true_iff]
  have htime : (Polynomial.C 11 * Polynomial.X + Polynomial.C 16).eval x.length =
      3 * x.length + 1 + ((4 * x.length + 2 + (4 * x.length + 12)) + 1) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  constructor
  · rintro ⟨w, hlen, hne⟩
    refine ⟨w, by simpa using hlen.le, ?_⟩
    change pairDiffVerifier.runFrom (boolOracle B)
      ((Polynomial.C 11 * Polynomial.X + Polynomial.C 16).eval x.length)
      (0 : Fin 28) (initTape 2 (encodePair x w)) = some true
    rw [htime, pairDiffVerifier_phase1 (boolOracle B) x w 0 _ _ rfl rfl]
    let c1 : TapeConfig 2 :=
      ⟨w, [], [], Function.update (initTape 2 (encodePair x w)).regs (0 : Fin 2) (0 + x.length),
        [], []⟩
    let c2 : TapeConfig 2 := ⟨w, [], [], c1.regs, [false], []⟩
    have hstep2 :
        pairDiffVerifier.runFrom (boolOracle B) ((4 * x.length + 2 + (4 * x.length + 12)) + 1)
          (2 : Fin 28) c1 =
        pairDiffVerifier.runFrom (boolOracle B) (4 * x.length + 2 + (4 * x.length + 12))
          (4 : Fin 28) c2 := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, c1, c2]
    change pairDiffVerifier.runFrom (boolOracle B) ((4 * x.length + 2 + (4 * x.length + 12)) + 1)
      (2 : Fin 28) c1 = some true
    rw [hstep2, ← hlen]
    have hreg2 : c2.regs (0 : Fin 2) = w.length := by simp [c2, c1, hlen]
    rw [pairDiffVerifier_phase2_eq (boolOracle B) w (4 * w.length + 12) c2 rfl hreg2]
    let c3 : TapeConfig 2 :=
      ⟨[], w.reverse ++ c2.workL, c2.workR, Function.update c2.regs (0 : Fin 2) 0,
        c2.query ++ w, c2.ans⟩
    have hr3 : c3.regs (1 : Fin 2) = 0 := by simp [c3, c2, c1, initTape]
    change pairDiffVerifier.runFrom (boolOracle B) (4 * w.length + 12) (11 : Fin 28) c3 = some true
    rw [pairDiffVerifier_phase3 B w c3 (by simp [c3, c2]) rfl hr3 (by simp [c3, c2]) (by omega)]
    simp [hne]
  · rintro ⟨w, _, hacc⟩
    change pairDiffVerifier.runFrom (boolOracle B)
      ((Polynomial.C 11 * Polynomial.X + Polynomial.C 16).eval x.length)
      (0 : Fin 28) (initTape 2 (encodePair x w)) = some true at hacc
    rw [htime, pairDiffVerifier_phase1 (boolOracle B) x w 0 _ _ rfl rfl] at hacc
    let c1 : TapeConfig 2 :=
      ⟨w, [], [], Function.update (initTape 2 (encodePair x w)).regs (0 : Fin 2) (0 + x.length),
        [], []⟩
    let c2 : TapeConfig 2 := ⟨w, [], [], c1.regs, [false], []⟩
    have hstep2 :
        pairDiffVerifier.runFrom (boolOracle B) ((4 * x.length + 2 + (4 * x.length + 12)) + 1)
          (2 : Fin 28) c1 =
        pairDiffVerifier.runFrom (boolOracle B) (4 * x.length + 2 + (4 * x.length + 12))
          (4 : Fin 28) c2 := by
      simp [AlgOracleTM.runFrom, pairDiffVerifier, stepInstr, c1, c2]
    change pairDiffVerifier.runFrom (boolOracle B) ((4 * x.length + 2 + (4 * x.length + 12)) + 1)
      (2 : Fin 28) c1 = some true at hacc
    rw [hstep2] at hacc
    by_cases hlen : w.length = x.length
    · have hreg2 : c2.regs (0 : Fin 2) = w.length := by simp [c2, c1, hlen]
      rw [← hlen] at hacc
      rw [pairDiffVerifier_phase2_eq (boolOracle B) w (4 * w.length + 12) c2 rfl hreg2] at hacc
      let c3 : TapeConfig 2 :=
        ⟨[], w.reverse ++ c2.workL, c2.workR, Function.update c2.regs (0 : Fin 2) 0,
          c2.query ++ w, c2.ans⟩
      have hr3 : c3.regs (1 : Fin 2) = 0 := by simp [c3, c2, c1, initTape]
      change pairDiffVerifier.runFrom (boolOracle B) (4 * w.length + 12) (11 : Fin 28) c3 =
        some true at hacc
      rw [pairDiffVerifier_phase3 B w c3 (by simp [c3, c2]) rfl hr3
        (by simp [c3, c2]) (by omega)] at hacc
      simp only [Option.some.injEq, decide_eq_true_eq] at hacc
      exact ⟨w, hlen, hacc⟩
    · exfalso
      have hreg2 : c2.regs (0 : Fin 2) = x.length := by simp [c2, c1]
      exact pairDiffVerifier_phase2_ne (boolOracle B) w x.length _ c2 rfl hreg2 hlen hacc

/-- Patch oracle `B₀` on strings of length `n + 1` with `pairSlice f₁ f₂`, leaving all other
lengths unchanged. -/
def patchOracle (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool) : Oracle :=
  fun q =>
    if h : q.length = n + 1 then
      pairSlice f₁ f₂ (fun i => q[i.val]'(by omega))
    else
      B₀ q

theorem patchOracle_eq_of_ne (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool)
    {q : List Bool} (hne : q.length ≠ n + 1) :
    patchOracle B₀ n f₁ f₂ q = B₀ q := by
  simp [patchOracle, hne]

theorem patchOracle_cons_false (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool)
    (u : Fin n → Bool) :
    patchOracle B₀ n f₁ f₂ (false :: List.ofFn u) = f₁ u := by
  have hlen : (false :: List.ofFn u).length = n + 1 := by simp
  simp only [patchOracle, hlen, ↓reduceDIte, pairSlice]
  have h0 : (false :: List.ofFn u)[0] = false := rfl
  simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext i
  simp [Function.comp_apply]

theorem patchOracle_cons_true (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool)
    (u : Fin n → Bool) :
    patchOracle B₀ n f₁ f₂ (true :: List.ofFn u) = f₂ u := by
  have hlen : (true :: List.ofFn u).length = n + 1 := by simp
  simp only [patchOracle, hlen, ↓reduceDIte, pairSlice]
  have h0 : (true :: List.ofFn u)[0] = true := rfl
  simp only [Fin.val_zero, h0, ↓reduceIte]
  congr 1
  funext i
  simp [Function.comp_apply]

theorem oracleSlice_patchOracle_eq (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool) :
    oracleSlice (patchOracle B₀ n f₁ f₂) (n + 1) = pairSlice f₁ f₂ := by
  funext w
  simp only [oracleSlice, patchOracle, List.length_ofFn, ↓reduceDIte]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem oracleSlice_patchOracle_ne (B₀ : Oracle) (n m : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool)
    (hne : m ≠ n + 1) :
    oracleSlice (patchOracle B₀ n f₁ f₂) m = oracleSlice B₀ m := by
  funext w
  simp [oracleSlice, patchOracle, hne]

/-- Core algebraic hybrid lemma over every finite field `𝔽_{p^e} ≃ AdjoinRoot f`:
if `algEval` gives the same answer on `patchOracle B₀ n f₁ f₁` and `patchOracle B₀ n f₂ f₂` at
query `q`, then it gives that exact same answer on the asymmetric oracle `patchOracle B₀ n f₁ f₂`. -/
theorem algEval_patchOracle_eq_of_diag_eq (B₀ : Oracle) (n : ℕ)
    (f₁ f₂ : (Fin n → Bool) → Bool) (q : List Bool)
    (h : algEval (patchOracle B₀ n f₁ f₁) q = algEval (patchOracle B₀ n f₂ f₂) q) :
    algEval (patchOracle B₀ n f₁ f₁) q = algEval (patchOracle B₀ n f₁ f₂) q := by
  unfold algEval at h ⊢
  cases hd : decodeAlgQuery q with
  | none => rfl
  | some aq =>
    simp only [hd] at h ⊢
    split_ifs at h ⊢ with hpf
    · have : NeZero aq.p := ⟨hpf.1.ne_zero⟩
      have : Fact aq.p.Prime := ⟨hpf.1⟩
      let f := monicPolyFromCoeffs aq.p aq.cs
      have hf : f.Monic := monicPolyFromCoeffs_monic hpf.1 aq.cs
      by_cases hm : aq.rem.length / aq.e = n + 1
      · have hstep : ∀ (m : ℕ) (hm : m = n + 1) (x : Fin m → AdjoinRoot f),
            encodeAdjoinRoot hf
                (multilinearExt (AdjoinRoot f) (oracleSlice (patchOracle B₀ n f₁ f₁) m) x) =
              encodeAdjoinRoot hf
                (multilinearExt (AdjoinRoot f) (oracleSlice (patchOracle B₀ n f₂ f₂) m) x) →
            encodeAdjoinRoot hf
                (multilinearExt (AdjoinRoot f) (oracleSlice (patchOracle B₀ n f₁ f₁) m) x) =
              encodeAdjoinRoot hf
                (multilinearExt (AdjoinRoot f) (oracleSlice (patchOracle B₀ n f₁ f₂) m) x) := by
          intro m hm x hval
          subst hm
          rw [oracleSlice_patchOracle_eq, oracleSlice_patchOracle_eq,
            multilinearExt_pairSlice_diag, multilinearExt_pairSlice_diag] at hval
          have heq : multilinearExt (AdjoinRoot f) f₁ (x ∘ Fin.succ) =
              multilinearExt (AdjoinRoot f) f₂ (x ∘ Fin.succ) :=
            encodeAdjoinRoot_injective hf hval
          rw [oracleSlice_patchOracle_eq, oracleSlice_patchOracle_eq,
            multilinearExt_pairSlice_diag,
            multilinearExt_pairSlice_eq_of_eq (AdjoinRoot f) f₁ f₂ x heq]
        exact hstep (aq.rem.length / aq.e) hm
          (fun i => AdjoinRoot.mk f (coordPolyFromList aq.p aq.e aq.rem i)) h
      · rw [oracleSlice_patchOracle_ne B₀ n (aq.rem.length / aq.e) f₁ f₁ hm,
          oracleSlice_patchOracle_ne B₀ n (aq.rem.length / aq.e) f₁ f₂ hm]
    · rfl

/-- Aaronson–Wigderson hybrid execution lemma: if `M` receives the exact same length-`fuel`
transcript of algebraic oracle answers under `patchOracle B₀ n f₁ f₁` and `patchOracle B₀ n f₂ f₂`,
then `M` produces the exact same output under `patchOracle B₀ n f₁ f₁` and
`patchOracle B₀ n f₁ f₂`. -/
theorem runFrom_patchOracle_eq_of_trace_eq
    (M : AlgOracleTM) (B₀ : Oracle) (n : ℕ) (f₁ f₂ : (Fin n → Bool) → Bool)
    (fuel : ℕ) (st : Fin M.numStates) (cfg : TapeConfig M.numRegs)
    (htrace : M.traceAnswersFrom (algEval (patchOracle B₀ n f₁ f₁)) fuel st cfg =
              M.traceAnswersFrom (algEval (patchOracle B₀ n f₂ f₂)) fuel st cfg) :
    M.runFrom (algEval (patchOracle B₀ n f₁ f₁)) fuel st cfg =
      M.runFrom (algEval (patchOracle B₀ n f₁ f₂)) fuel st cfg := by
  induction fuel generalizing st cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [AlgOracleTM.runFrom]
    by_cases hq : ∃ next, M.trans st = .queryOracle next
    · rcases hq with ⟨next, htr⟩
      simp only [AlgOracleTM.traceAnswersFrom, htr, List.cons.injEq] at htrace
      obtain ⟨hval, hrest⟩ := htrace
      have hmid : algEval (patchOracle B₀ n f₁ f₁) cfg.query =
          algEval (patchOracle B₀ n f₁ f₂) cfg.query :=
        algEval_patchOracle_eq_of_diag_eq B₀ n f₁ f₂ cfg.query hval
      rw [← hval] at hrest
      simp only [htr, stepInstr, ← hmid]
      exact ih next { cfg with ans := natToBits (algEval (patchOracle B₀ n f₁ f₁) cfg.query) }
        hrest
    · have hnq : ∀ next, M.trans st ≠ .queryOracle next := fun next h => hq ⟨next, h⟩
      have hst12 : stepInstr (algEval (patchOracle B₀ n f₁ f₁)) (M.trans st) cfg =
          stepInstr (algEval (patchOracle B₀ n f₁ f₂)) (M.trans st) cfg :=
        stepInstr_congr_nonQuery _ _ _ _ hnq
      have hst13 : stepInstr (algEval (patchOracle B₀ n f₁ f₁)) (M.trans st) cfg =
          stepInstr (algEval (patchOracle B₀ n f₂ f₂)) (M.trans st) cfg :=
        stepInstr_congr_nonQuery _ _ _ _ hnq
      rw [← hst12]
      cases hstep : stepInstr (algEval (patchOracle B₀ n f₁ f₁)) (M.trans st) cfg with
      | inl _ => rfl
      | inr nxt =>
        apply ih nxt.1 nxt.2
        simp only [AlgOracleTM.traceAnswersFrom] at htrace
        generalize htr : M.trans st = instr at hnq hst13 hstep htrace
        cases instr with
        | queryOracle next => exact absurd rfl (hnq next)
        | accept | reject | nop _ | readInput _ _ _ | pushWork _ _ _ | popWork _ _ _ _
        | incReg _ _ | decReg _ _ _ | pushQuery _ _ | clearQuery _ | popAns _ _ _ =>
          simp only [hstep, ← hst13, List.cons.injEq, true_and] at htrace
          exact htrace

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

/-- For every polynomial `p : Polynomial ℕ` and threshold `bound`, there exists `n > bound`
such that `(p.eval n) ^ 3 < 2 ^ n`. -/
theorem exists_gt_and_poly_cube_lt_two_pow (p : Polynomial ℕ) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧ p.eval n * p.eval n * p.eval n < 2 ^ n := by
  obtain ⟨n, hgt, hlt⟩ := exists_gt_and_poly_lt_two_pow (p * p * p) bound
  exact ⟨n, hgt, by simpa [Polynomial.eval_mul] using hlt⟩

/-- Transcript pigeonhole theorem over arbitrary finite fields `𝔽_{p^e}`:
whenever `T * T * T < 2 ^ n`, there exist distinct Boolean slices `f₁ ≠ f₂ : (Fin n → Bool) → Bool`
such that `M` produces the exact same output in `T` steps under
`algEval (patchOracle B₀ n f₁ f₁)` and `algEval (patchOracle B₀ n f₁ f₂)`. -/
theorem exists_colliding_slices (M : AlgOracleTM) (B₀ : Oracle) (n T : ℕ) (x : List Bool)
    (hcard : T * T * T < 2 ^ n) :
    ∃ f₁ f₂ : (Fin n → Bool) → Bool, f₁ ≠ f₂ ∧
      M.run (algEval (patchOracle B₀ n f₁ f₁)) T x =
        M.run (algEval (patchOracle B₀ n f₁ f₂)) T x := by
  let traceMap : ((Fin n → Bool) → Bool) → (Fin T → Fin (2 ^ (T * T))) := fun f j =>
    let tr := M.traceAnswersFrom (algEval (patchOracle B₀ n f f)) T M.start (initTape M.numRegs x)
    ⟨tr[j.val]'(by rw [M.length_traceAnswersFrom]; exact j.isLt), by
      have hmem : tr[j.val]'(by rw [M.length_traceAnswersFrom]; exact j.isLt) ∈ tr :=
        List.getElem_mem _
      have hlt := M.mem_traceAnswersFrom_lt (patchOracle B₀ n f f) T M.start
        (initTape M.numRegs x) hmem
      simpa [initTape] using hlt⟩
  have hlt_card :
      Fintype.card (Fin T → Fin (2 ^ (T * T))) < Fintype.card ((Fin n → Bool) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) hcard
  obtain ⟨f₁, f₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt traceMap hlt_card
  have htrace :
      M.traceAnswersFrom (algEval (patchOracle B₀ n f₁ f₁)) T M.start (initTape M.numRegs x) =
      M.traceAnswersFrom (algEval (patchOracle B₀ n f₂ f₂)) T M.start (initTape M.numRegs x) := by
    apply List.ext_getElem (by rw [M.length_traceAnswersFrom, M.length_traceAnswersFrom])
    intro i hi₁ hi₂
    have hiT : i < T := by rwa [M.length_traceAnswersFrom] at hi₁
    have hval := congrArg (fun g => (g ⟨i, hiT⟩).val) heq
    exact hval
  exact ⟨f₁, f₂, hne,
    runFrom_patchOracle_eq_of_trace_eq M B₀ n f₁ f₂ T M.start (initTape M.numRegs x) htrace⟩

/-- State of the stage-by-stage Aaronson–Wigderson diagonalization construction. -/
structure DiagState where
  bound : ℕ
  oracle : Oracle

/-- Chosen surjective enumeration of all candidate `(AlgOracleTM, Polynomial ℕ)` pairs. -/
noncomputable def diagEnum : ℕ → AlgOracleTM × Polynomial ℕ :=
  Classical.choose exists_surjective_enum

theorem diagEnum_surjective : Function.Surjective diagEnum :=
  Classical.choose_spec exists_surjective_enum

/-- Stage `k` of the Aaronson–Wigderson algebraic diagonalization construction. -/
noncomputable def diagStage : ℕ → DiagState
  | 0 => ⟨0, fun _ => false⟩
  | k + 1 =>
    let st := diagStage k
    let M := (diagEnum k).1
    let p := (diagEnum k).2
    let n := Classical.choose (exists_gt_and_poly_cube_lt_two_pow p st.bound)
    let hn := Classical.choose_spec (exists_gt_and_poly_cube_lt_two_pow p st.bound)
    let x := List.replicate n false
    let T := p.eval n
    let hcoll := exists_colliding_slices M st.oracle n T x hn.2
    let f₁ := Classical.choose hcoll
    let f₂ := Classical.choose (Classical.choose_spec hcoll)
    let newOracle : Oracle :=
      if M.run (algEval (patchOracle st.oracle n f₁ f₁)) T x = some true then
        patchOracle st.oracle n f₁ f₁
      else
        patchOracle st.oracle n f₁ f₂
    ⟨max (n + 1) T + 1, newOracle⟩

noncomputable def diagLen (k : ℕ) : ℕ :=
  Classical.choose (exists_gt_and_poly_cube_lt_two_pow (diagEnum k).2 (diagStage k).bound)

theorem diagLen_gt_bound (k : ℕ) : (diagStage k).bound < diagLen k :=
  (Classical.choose_spec (exists_gt_and_poly_cube_lt_two_pow (diagEnum k).2 (diagStage k).bound)).1

theorem diagLen_poly_cube_lt (k : ℕ) :
    (diagEnum k).2.eval (diagLen k) * (diagEnum k).2.eval (diagLen k) *
      (diagEnum k).2.eval (diagLen k) < 2 ^ diagLen k :=
  (Classical.choose_spec (exists_gt_and_poly_cube_lt_two_pow (diagEnum k).2 (diagStage k).bound)).2

noncomputable def diagF1 (k : ℕ) : (Fin (diagLen k) → Bool) → Bool :=
  Classical.choose (exists_colliding_slices (diagEnum k).1 (diagStage k).oracle
    (diagLen k) ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false)
    (diagLen_poly_cube_lt k))

noncomputable def diagF2 (k : ℕ) : (Fin (diagLen k) → Bool) → Bool :=
  Classical.choose (Classical.choose_spec (exists_colliding_slices (diagEnum k).1
    (diagStage k).oracle (diagLen k) ((diagEnum k).2.eval (diagLen k))
    (List.replicate (diagLen k) false) (diagLen_poly_cube_lt k)))

theorem diagF1_ne_diagF2 (k : ℕ) : diagF1 k ≠ diagF2 k :=
  (Classical.choose_spec (Classical.choose_spec (exists_colliding_slices (diagEnum k).1
    (diagStage k).oracle (diagLen k) ((diagEnum k).2.eval (diagLen k))
    (List.replicate (diagLen k) false) (diagLen_poly_cube_lt k)))).1

theorem diagF_run_eq (k : ℕ) :
    (diagEnum k).1.run (algEval (patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF1 k)))
        ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) =
      (diagEnum k).1.run (algEval (patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF2 k)))
        ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) :=
  (Classical.choose_spec (Classical.choose_spec (exists_colliding_slices (diagEnum k).1
    (diagStage k).oracle (diagLen k) ((diagEnum k).2.eval (diagLen k))
    (List.replicate (diagLen k) false) (diagLen_poly_cube_lt k)))).2

theorem diagStage_bound_succ (k : ℕ) :
    (diagStage (k + 1)).bound = max (diagLen k + 1) ((diagEnum k).2.eval (diagLen k)) + 1 := rfl

theorem diagStage_oracle_succ (k : ℕ) :
    (diagStage (k + 1)).oracle =
      if (diagEnum k).1.run
          (algEval (patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF1 k)))
          ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) = some true then
        patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF1 k)
      else
        patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF2 k) := rfl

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
    have hne : q.length ≠ diagLen m + 1 := by omega
    rw [diagStage_oracle_succ]
    split_ifs <;> exact patchOracle_eq_of_ne _ _ _ _ hne

/-- The limiting Aaronson–Wigderson separating oracle `B`. -/
noncomputable def diagOracle : Oracle :=
  fun q => (diagStage (q.length + 1)).oracle q

/-- `diagOracle` agrees with `(diagStage k).oracle` on all strings of length
`< (diagStage k).bound`. -/
theorem diagOracle_eq_stage (k : ℕ) (q : List Bool) (hq : q.length < (diagStage k).bound) :
    diagOracle q = (diagStage k).oracle q := by
  unfold diagOracle
  have hqm : q.length < (diagStage (q.length + 1)).bound := by
    have := le_diagStage_bound (q.length + 1)
    omega
  rcases le_total k (q.length + 1) with hle | hle
  · exact diagStage_oracle_stable hle q hq
  · exact (diagStage_oracle_stable hle q hqm).symm

/-- `pairDiffLang diagOracle` does not belong to `P^{\widetilde{diagOracle}}`. -/
theorem pairDiffLang_not_mem_P_Alg_diagOracle :
    pairDiffLang diagOracle ∉ P_Alg diagOracle := by
  rintro ⟨M, p, hM⟩
  obtain ⟨k, hk⟩ := diagEnum_surjective (M, p)
  have hM_eq : (diagEnum k).1 = M := congrArg Prod.fst hk
  have hp_eq : (diagEnum k).2 = p := congrArg Prod.snd hk
  let n := diagLen k
  let x := List.replicate n false
  let T := p.eval n
  have hT_eq : (diagEnum k).2.eval (diagLen k) = T := by simp [T, n, hp_eq]
  have hbound_n1 : n + 1 < (diagStage (k + 1)).bound := by
    rw [diagStage_bound_succ]; omega
  have hbound_T : T < (diagStage (k + 1)).bound := by
    rw [diagStage_bound_succ, hT_eq]; omega
  have hrun_diag :
      M.run (algEval (diagStage (k + 1)).oracle) T x = M.run (algEval diagOracle) T x :=
    M.run_algEval_congr_lt (diagStage (k + 1)).oracle diagOracle T x (fun w hw =>
      (diagOracle_eq_stage (k + 1) w (lt_trans hw hbound_T)).symm)
  have hMx : M.run (algEval diagOracle) T x = some (pairDiffLang diagOracle x) := by
    simpa [x, T] using hM x
  let f₁ := diagF1 k
  let f₂ := diagF2 k
  have hrun_f12 :
      M.run (algEval (patchOracle (diagStage k).oracle n f₁ f₁)) T x =
        M.run (algEval (patchOracle (diagStage k).oracle n f₁ f₂)) T x := by
    simpa [hM_eq, hT_eq, x, n, f₁, f₂] using diagF_run_eq k
  by_cases hacc : M.run (algEval (patchOracle (diagStage k).oracle n f₁ f₁)) T x = some true
  · -- Case 1: `M` accepted on `(f₁, f₁)`, so stage `k+1` chose `(f₁, f₁)`, forcing `pairDiffLang = false`
    have horacle : (diagStage (k + 1)).oracle = patchOracle (diagStage k).oracle n f₁ f₁ := by
      rw [diagStage_oracle_succ]
      have hcond : (diagEnum k).1.run
          (algEval (patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF1 k)))
          ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) = some true := by
        simpa [hM_eq, hT_eq, x, n, f₁] using hacc
      simp [hcond, n, f₁]
    have hlang_true : pairDiffLang diagOracle x = true := by
      have : some (pairDiffLang diagOracle x) = some true := by
        rw [← hMx, ← hrun_diag, horacle, hacc]
      exact Option.some.inj this
    rw [pairDiffLang_eq_true_iff] at hlang_true
    obtain ⟨w, hwlen, hdiff⟩ := hlang_true
    have hwlen' : w.length = n := by simpa [x] using hwlen
    let u : Fin n → Bool := fun i => w[i.val]'(by omega)
    have hof : List.ofFn u = w := by
      apply List.ext_getElem (by simp [hwlen'])
      intro i hi₁ hi₂
      simp [u]
    have hf_eq : diagOracle (false :: w) = f₁ u := by
      rw [diagOracle_eq_stage (k + 1) (false :: w) (by simp [hwlen', hbound_n1]), horacle, ← hof]
      exact patchOracle_cons_false _ n f₁ f₁ u
    have ht_eq : diagOracle (true :: w) = f₁ u := by
      rw [diagOracle_eq_stage (k + 1) (true :: w) (by simp [hwlen', hbound_n1]), horacle, ← hof]
      exact patchOracle_cons_true _ n f₁ f₁ u
    exact hdiff (hf_eq.trans ht_eq.symm)
  · -- Case 2: `M` did not accept on `(f₁, f₁)`, so stage `k+1` chose `(f₁, f₂)` with `f₁ ≠ f₂`
    have horacle : (diagStage (k + 1)).oracle = patchOracle (diagStage k).oracle n f₁ f₂ := by
      rw [diagStage_oracle_succ]
      have hcond : (diagEnum k).1.run
          (algEval (patchOracle (diagStage k).oracle (diagLen k) (diagF1 k) (diagF1 k)))
          ((diagEnum k).2.eval (diagLen k)) (List.replicate (diagLen k) false) ≠ some true := by
        simpa [hM_eq, hT_eq, x, n, f₁] using hacc
      simp [hcond, n, f₁, f₂]
    have hne : f₁ ≠ f₂ := diagF1_ne_diagF2 k
    have hex : ∃ u : Fin n → Bool, f₁ u ≠ f₂ u := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨u, hu⟩ := hex
    let w := List.ofFn u
    have hwlen : w.length = x.length := by simp [w, x]
    have hf_eq : diagOracle (false :: w) = f₁ u := by
      rw [diagOracle_eq_stage (k + 1) (false :: w) (by simp [w, hbound_n1]), horacle]
      exact patchOracle_cons_false _ n f₁ f₂ u
    have ht_eq : diagOracle (true :: w) = f₂ u := by
      rw [diagOracle_eq_stage (k + 1) (true :: w) (by simp [w, hbound_n1]), horacle]
      exact patchOracle_cons_true _ n f₁ f₂ u
    have hlang_true : pairDiffLang diagOracle x = true := by
      rw [pairDiffLang_eq_true_iff]
      exact ⟨w, hwlen, by rw [hf_eq, ht_eq]; exact hu⟩
    rw [hlang_true] at hMx
    have hfinal : M.run (algEval (patchOracle (diagStage k).oracle n f₁ f₁)) T x = some true := by
      rw [hrun_f12, ← horacle, hrun_diag, hMx]
    exact hacc hfinal

/-- Aaronson–Wigderson (2009), Separating Direction (No Algebrizing Proof of `P = NP`):
there exists an oracle `B` such that `¬ (NP^B ⊆ P^{\tilde{B}})`, where `\tilde{B}` (`algEval B`)
answers multilinear-extension queries over every finite field `𝔽_{p^e} ≃ AdjoinRoot f` (including
prime fields `ZMod p` and proper extension fields such as `𝔽₄`; see `algEval_universal_finiteField`).
The separating witness in `NP^B \ P^{\tilde{B}}` is the paired-slice difference language
`pairDiffLang B = { x | ∃ w, |w| = |x| ∧ B (false :: w) ≠ B (true :: w) }` (distinct from the
slice-nonemptiness language used in Aaronson–Wigderson Theorem 5.3). -/
theorem aaronson_wigderson_separation : ∃ B : Oracle, ¬ (NP_O B ⊆ P_Alg B) := by
  refine ⟨diagOracle, fun hsub => ?_⟩
  exact pairDiffLang_not_mem_P_Alg_diagOracle (hsub (pairDiffLang_mem_NP_O diagOracle))

/-! ## Section 8: The Aaronson–Wigderson Algebrization Barrier -/

/-- The Aaronson–Wigderson (2009) Algebrization Barrier over arbitrary finite fields `𝔽_{p^e}`
(Definition 2.3, Theorem 5.1, and the separating direction): there exists a Boolean oracle `A`
with `NP^{\tilde{A}} ⊆ P^A` and `P^{\tilde{A}} = NP^{\tilde{A}}`, and a Boolean oracle `B` with
`¬ (NP^B ⊆ P^{\tilde{B}})`, where `\tilde{O}` (`algEval O`) answers low-degree (multilinear)
extension queries over every finite field `𝔽_{p^e}` (including `𝔽₄`; see
`algEval_universal_finiteField` and `algEval_F4`).
Consequently, no algebrizing proof technique can resolve `P =? NP`. -/
theorem aaronson_wigderson_algebrization_barrier :
    (∃ A : Oracle, NP_Alg A ⊆ P_O A ∧ P_Alg A = NP_Alg A) ∧
    (∃ B : Oracle, ¬ (NP_O B ⊆ P_Alg B)) :=
  ⟨aaronson_wigderson_collapse, aaronson_wigderson_separation⟩

end ComplexityTheory
