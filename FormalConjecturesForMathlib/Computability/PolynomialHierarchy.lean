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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Polynomial Hierarchy, Sipser–Gács–Lautemann, and Karp–Lipton

This module formalizes three foundational cornerstones of structural complexity theory:

1. **Lautemann's (1983) XOR-Translation Covering Lemma and Exact Majority Amplification**:
   - `vecXor`: bitwise XOR on `Fin m → Bool` and its bijection / cardinality-invariance lemmas.
   - `lautemann_cover_exists`: if `2 ^ m * (2 ^ m - A.card) ^ k < (2 ^ m) ^ k`, then there exist
     `k` shifts `t : Fin k → (Fin m → Bool)` whose XOR-translates cover all of `{0, 1} ^ m`.
   - `lautemann_no_cover`: if `k * A.card < 2 ^ m`, then no `k` shifts can cover `{0, 1} ^ m`.
   - `majority_amplification_sharp` and `majority_amplification`: exact `ℕ`-valued exponential
     Chernoff bound `3 * 9 ^ t * (badMajSet bad t).card ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1)`
     for `(2 * t + 1)`-fold majority voting on any `2/3`-accurate randomized predicate, together with
     explicit polynomial parameter bounds (`lautemann_params_cover`, `lautemann_params_no_cover`).
2. **Abstract Polynomial Hierarchy (`SigmaP`, `PiP`, `PH`) and Abstract Sipser–Gács–Lautemann**:
   - `PolyPredClass`: an abstract closure interface for polynomial-time languages and
     polynomial-time computable functions, together with the consistency witness
     `PolyPredClass.allPolyBounded` (which admits every Boolean language).
   - `SigmaP C k`, `PiP C k`, and `PH C := ⋃ k, SigmaP C k`, with full structural properties
     (`complement_mem_piP_iff`, `sigmaP_subset_sigmaP_succ`, `sigmaP_subset_piP_succ`,
     `piP_subset_sigmaP_succ`, `ph_eq_union_piP`).
   - `ph_collapse_of_sigma_eq_pi`: upward collapse theorem — for every `k ≥ 1`,
     `SigmaP C k = PiP C k` (equivalently `PiP C k ⊆ SigmaP C k`) implies
     `∀ j ≥ k, SigmaP C j = SigmaP C k ∧ PiP C j = SigmaP C k` and `PH C = SigmaP C k`.
   - `sipser_gacs_lautemann`: abstract inclusion `BPP_in C ⊆ SigmaP C 2 ∩ PiP C 2` for any
     `C : PolyPredClass`.
3. **Concrete Boolean Circuits, SAT Self-Reducibility, and Abstract Karp–Lipton (1980)**:
   - Concrete straight-line Boolean circuits `PHCircuit n s` and multi-output circuits
     `PHMultiCircuit n s m`, together with `HasPolyCircuits` (`P/poly`), circuit composition,
     wire restriction, and polynomial-length bitstring encoding `encodeCircuit` / `decodeCircuit`.
   - Concrete CNF formulas `SATFormula v c`, `evalCNF`, `isSat`, and `SATLang`.
   - `exists_witness_circuit_of_decision_circuit`: a 100% concrete, assumption-free non-uniform
     self-reduction transforming any `s`-gate decision circuit for `SATFormula v (c + v)` into an
     explicit `(2 + v * (s + 2))`-gate multi-output witness-finding circuit for `SATFormula v c`.
   - `sat_search_circuit_of_decision`: polynomial-size SAT decision circuits yield polynomial-size
     SAT witness-finding circuits.
   - `karp_lipton_pi2_subset_sigma2` and `karp_lipton_ph_collapse`: abstract collapse — for any
     `C : PolyPredClass`, if `SigmaP C 1 ⊆ HasPolyCircuits`, then `PiP C 2 ⊆ SigmaP C 2` and
     `PH C = SigmaP C 2`.
   - `karp_lipton_of_sat_in_ppoly`: abstract SAT-formulated collapse — assuming the separate
     hardness hypothesis `IsCircuitNPComplete C SATLang` together with `HasPolyCircuits SATLang`,
     `PH C = SigmaP C 2`.

## Scope and Remaining Specialization Obligations

The combinatorial lemmas (Section 1) and the concrete circuit/SAT self-reduction results
(`exists_witness_circuit_of_decision_circuit`, `sat_search_circuit_of_decision`) are completely
concrete. By contrast, the two headline complexity-class theorems (`sipser_gacs_lautemann` and
`karp_lipton_of_sat_in_ppoly`) are proved **abstractly** over an arbitrary `C : PolyPredClass`,
with the following specialization obligations still outstanding to recover the standard concrete
statements:

- **Polynomial-time instance of `PolyPredClass`:** The only instance supplied in this file,
  `PolyPredClass.allPolyBounded`, admits every Boolean language (serving only as a consistency
  witness for the axioms). Recovering standard `PH` requires constructing a concrete
  polynomial-time `PolyPredClass` instance (e.g., backed by
  `FormalConjecturesForMathlib.Computability.Complexity.IsPolyTime`).
- **Bridge to `ComplexityTheory.BPP`:** `sipser_gacs_lautemann` is stated for `BPP_in C`, whose
  verifier operates on paired bitstrings `pairBits x (List.ofFn r)`. Recovering the standard
  inclusion for the existing `ComplexityTheory.BPP` (whose verifier takes a pair) requires both
  the polynomial-time `PolyPredClass` instance above and a bridge between the two verifier forms.
- **Circuit NP-completeness of `SATLang`:** `karp_lipton_of_sat_in_ppoly` takes
  `IsCircuitNPComplete C SATLang` as an explicit hypothesis; the concrete CNF search-to-decision
  construction in this file does not discharge that Cook–Levin / hardness hypothesis.

## References

- Clemens Lautemann, *BPP and the polynomial hierarchy*, Information Processing Letters 17(4),
  1983, pp. 215–217.
- Michael Sipser, *A complexity theoretic approach to randomness*, STOC 1983, pp. 330–335.
- Richard M. Karp and Richard J. Lipton, *Some connections between nonuniform and uniform
  complexity classes*, STOC 1980, pp. 302–309.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009 (Chapters 5, 6, 7).
-/

@[expose] public section

namespace ComplexityTheory

/-!
## Section 1: Lautemann's (1983) XOR-Translation Covering Lemma & Majority Amplification
-/

/-- Coordinatewise XOR on `m`-bit Boolean vectors `Fin m → Bool`. -/
def vecXor {m : ℕ} (u v : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (u i) (v i)

@[simp]
theorem vecXor_apply {m : ℕ} (u v : Fin m → Bool) (i : Fin m) :
    vecXor u v i = xor (u i) (v i) := rfl

theorem vecXor_comm {m : ℕ} (u v : Fin m → Bool) : vecXor u v = vecXor v u := by
  funext i
  simp [vecXor, Bool.xor_comm]

theorem vecXor_assoc {m : ℕ} (u v w : Fin m → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i
  simp [vecXor]

@[simp]
theorem vecXor_self {m : ℕ} (u : Fin m → Bool) : vecXor u u = fun _ => false := by
  funext i
  simp [vecXor]

@[simp]
theorem vecXor_involutive {m : ℕ} (u v : Fin m → Bool) : vecXor (vecXor u v) v = u := by
  funext i
  simp only [vecXor]
  cases u i <;> cases v i <;> rfl

@[simp]
theorem vecXor_left_involutive {m : ℕ} (u v : Fin m → Bool) : vecXor u (vecXor u v) = v := by
  funext i
  simp only [vecXor]
  cases u i <;> cases v i <;> rfl

/-- Left XOR translation `t ↦ r ⊕ t` is a bijection on `Fin m → Bool`. -/
def vecXorEquivLeft {m : ℕ} (r : Fin m → Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := vecXor r
  invFun := vecXor r
  left_inv := vecXor_left_involutive r
  right_inv := vecXor_left_involutive r

/-- Right XOR translation `r ↦ r ⊕ t` is a bijection on `Fin m → Bool`. -/
def vecXorEquivRight {m : ℕ} (t : Fin m → Bool) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := fun r => vecXor r t
  invFun := fun r => vecXor r t
  left_inv := fun r => vecXor_involutive r t
  right_inv := fun r => vecXor_involutive r t

theorem card_filter_vecXor_left_mem {m : ℕ} (A : Finset (Fin m → Bool)) (r : Fin m → Bool) :
    (Finset.univ.filter fun t => vecXor r t ∈ A).card = A.card := by
  refine Finset.card_bij (fun t _ => vecXor r t) ?_ ?_ ?_
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t₁ _ t₂ _ h
    have := congrArg (vecXor r) h
    simpa using this
  · intro a ha
    refine ⟨vecXor r a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, ?_⟩
    simp

theorem card_filter_vecXor_right_mem {m : ℕ} (A : Finset (Fin m → Bool)) (t : Fin m → Bool) :
    (Finset.univ.filter fun r => vecXor r t ∈ A).card = A.card := by
  have hEq : (Finset.univ.filter fun r => vecXor r t ∈ A) =
      (Finset.univ.filter fun r => vecXor t r ∈ A) := by
    ext r
    simp [vecXor_comm]
  rw [hEq, card_filter_vecXor_left_mem]

theorem card_filter_vecXor_left_not_mem {m : ℕ} (A : Finset (Fin m → Bool)) (r : Fin m → Bool) :
    (Finset.univ.filter fun t => vecXor r t ∉ A).card = 2 ^ m - A.card := by
  have hCompl :
      (Finset.univ.filter fun t => vecXor r t ∈ A).card +
      (Finset.univ.filter fun t => vecXor r t ∉ A).card =
      (Finset.univ : Finset (Fin m → Bool)).card :=
    Finset.card_filter_add_card_filter_not (fun t => vecXor r t ∈ A)
  rw [card_filter_vecXor_left_mem, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hCompl
  omega

/-- **Lautemann's (1983) Covering Lemma (Existence of a Cover):**
If `A ⊆ {0, 1}^m` is sufficiently dense that `2 ^ m * (2 ^ m - A.card) ^ k < (2 ^ m) ^ k`,
then there exist `k` shifts `t : Fin k → (Fin m → Bool)` such that every `r : Fin m → Bool`
satisfies `vecXor r (t i) ∈ A` for some `i : Fin k`. -/
theorem lautemann_cover_exists {m k : ℕ} (A : Finset (Fin m → Bool))
    (h : 2 ^ m * (2 ^ m - A.card) ^ k < (2 ^ m) ^ k) :
    ∃ t : Fin k → (Fin m → Bool), ∀ r : Fin m → Bool, ∃ i : Fin k, vecXor r (t i) ∈ A := by
  let badFor : (Fin m → Bool) → Finset (Fin k → (Fin m → Bool)) :=
    fun r => Fintype.piFinset (fun _ : Fin k => Finset.univ.filter fun u => vecXor r u ∉ A)
  let bad : Finset (Fin k → (Fin m → Bool)) :=
    Finset.univ.biUnion badFor
  have hBadCard : bad.card ≤ 2 ^ m * (2 ^ m - A.card) ^ k := by
    calc bad.card
        ≤ ∑ r : Fin m → Bool, (badFor r).card := Finset.card_biUnion_le
      _ = ∑ r : Fin m → Bool, (2 ^ m - A.card) ^ k := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [badFor, Fintype.card_piFinset, card_filter_vecXor_left_not_mem,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ m * (2 ^ m - A.card) ^ k := by
          simp [Fintype.card_bool, Fintype.card_fin]
  have hUnivCard : (Finset.univ : Finset (Fin k → (Fin m → Bool))).card = (2 ^ m) ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hLt : bad.card < (Finset.univ : Finset (Fin k → (Fin m → Bool))).card := by
    omega
  obtain ⟨t, _, htNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hLt
  refine ⟨t, fun r => ?_⟩
  by_contra hNone
  push Not at hNone
  apply htNotBad
  refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
  simp only [badFor, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hNone

/-- **Lautemann's (1983) Non-Covering Lemma:**
If `A ⊆ {0, 1}^m` is sufficiently sparse that `k * A.card < 2 ^ m`, then no `k` shifts
`t : Fin k → (Fin m → Bool)` can cover `{0, 1}^m` via XOR-translation. -/
theorem lautemann_no_cover {m k : ℕ} (A : Finset (Fin m → Bool))
    (h : k * A.card < 2 ^ m) :
    ∀ t : Fin k → (Fin m → Bool), ∃ r : Fin m → Bool, ∀ i : Fin k, vecXor r (t i) ∉ A := by
  intro t
  let covered : Finset (Fin m → Bool) :=
    Finset.univ.biUnion fun i : Fin k => Finset.univ.filter fun r => vecXor r (t i) ∈ A
  have hCovCard : covered.card ≤ k * A.card := by
    calc covered.card
        ≤ ∑ i : Fin k, (Finset.univ.filter fun r => vecXor r (t i) ∈ A).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin k, A.card := by
          refine Finset.sum_congr rfl fun i _ => card_filter_vecXor_right_mem A (t i)
      _ = k * A.card := by simp
  have hUnivCard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hLt : covered.card < (Finset.univ : Finset (Fin m → Bool)).card := by
    omega
  obtain ⟨r, _, hrNotCov⟩ := Finset.exists_mem_notMem_of_card_lt_card hLt
  refine ⟨r, fun i hi => hrNotCov ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩⟩

/-- The set of `(2 * t + 1)`-tuples in `α` for which strictly more than `t` coordinates
fall in `bad` (i.e., the majority vote lands in `bad`). -/
def badMajSet {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) (t : ℕ) :
    Finset (Fin (2 * t + 1) → α) :=
  Finset.univ.filter fun f => t < (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card

/-- Helper: product of `{1, 2}`-indicators equals `2` raised to the count of `true` positions. -/
private lemma prod_ite_two_one {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i : ι, if p i then (2 : ℕ) else 1) = 2 ^ (Finset.univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Helper: sum of `{1, 2}`-indicators over `α` equals `bad.card + Fintype.card α`. -/
private lemma sum_ite_two_one {α : Type*} [Fintype α] [DecidableEq α] (bad : Finset α) :
    (∑ x : α, if x ∈ bad then (2 : ℕ) else 1) = bad.card + Fintype.card α := by
  have hEq : ∀ x : α, (if x ∈ bad then (2 : ℕ) else 1) = (if x ∈ bad then 1 else 0) + 1 := by
    intro x
    split_ifs <;> rfl
  simp_rw [hEq, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ]
  have hFilter : (Finset.univ.filter fun x : α => x ∈ bad) = bad := by
    ext x
    simp
  rw [hFilter]

/-- **Sharp Exact Majority Amplification (`ℕ` Chernoff Bound):**
If `bad ⊆ α` has density at most `1/3` (`3 * bad.card ≤ Fintype.card α`), then the set
`badMajSet bad t` of `(2 * t + 1)`-tuples with a majority of coordinates in `bad` satisfies
`3 * 9 ^ t * (badMajSet bad t).card ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1)`.
Equivalently, the majority error probability is at most `(2 / 3) * (8 / 9) ^ t`. -/
theorem majority_amplification_sharp {α : Type*} [Fintype α] [DecidableEq α]
    (bad : Finset α) (t : ℕ) (hbad : 3 * bad.card ≤ Fintype.card α) :
    3 * 9 ^ t * (badMajSet bad t).card ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  let w : (Fin (2 * t + 1) → α) → ℕ := fun f =>
    ∏ i : Fin (2 * t + 1), if f i ∈ bad then 2 else 1
  have hWeightStep : 2 ^ (t + 1) * (badMajSet bad t).card ≤
      (bad.card + Fintype.card α) ^ (2 * t + 1) := by
    calc 2 ^ (t + 1) * (badMajSet bad t).card
        = ∑ _f ∈ badMajSet bad t, 2 ^ (t + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ badMajSet bad t, w f := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hCard : t + 1 ≤ (Finset.univ.filter fun i : Fin (2 * t + 1) => f i ∈ bad).card :=
              (Finset.mem_filter.mp hf).2
            dsimp only [w]
            rw [prod_ite_two_one]
            exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hCard
      _ ≤ ∑ f : Fin (2 * t + 1) → α, w f := by
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∏ _i : Fin (2 * t + 1), ∑ x : α, (if x ∈ bad then (2 : ℕ) else 1) := by
            symm
            exact Fintype.prod_sum (fun (_ : Fin (2 * t + 1)) (x : α) =>
              if x ∈ bad then (2 : ℕ) else 1)
      _ = (bad.card + Fintype.card α) ^ (2 * t + 1) := by
            simp [sum_ite_two_one]
  have hLin : 3 * (bad.card + Fintype.card α) ≤ 4 * Fintype.card α := by omega
  have hPow : 3 ^ (2 * t + 1) * (bad.card + Fintype.card α) ^ (2 * t + 1) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hLin (2 * t + 1)
  have hCombined :
      3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) ≤
      4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) :=
    le_trans (Nat.mul_le_mul_left _ hWeightStep) hPow
  have hLHS : 3 ^ (2 * t + 1) * (2 ^ (t + 1) * (badMajSet bad t).card) =
      2 ^ (t + 1) * (3 * 9 ^ t * (badMajSet bad t).card) := by
    have h3 : (3 : ℕ) ^ (2 * t + 1) = 3 * 9 ^ t := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [h3]
    ring
  have hRHS : 4 ^ (2 * t + 1) * (Fintype.card α) ^ (2 * t + 1) =
      2 ^ (t + 1) * (2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    have h4 : (4 : ℕ) ^ (2 * t + 1) = 2 ^ (t + 1) * (2 * 8 ^ t) := by
      have : (4 : ℕ) ^ (2 * t + 1) = 4 * 16 ^ t := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      have h16 : (16 : ℕ) ^ t = 2 ^ t * 8 ^ t := by
        rw [← mul_pow]
        rfl
      rw [this, h16, pow_succ]
      ring
    rw [h4]
    ring
  rw [hLHS, hRHS] at hCombined
  exact Nat.le_of_mul_le_mul_left hCombined (by positivity)

/-- **Exact Majority Error Amplification:**
If `3 * bad.card ≤ Fintype.card α` (equivalently success density `≥ 2/3`), then
`9 ^ t * (badMajSet bad t).card ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1)`. -/
theorem majority_amplification {α : Type*} [Fintype α] [DecidableEq α]
    (bad : Finset α) (t : ℕ) (hbad : 3 * bad.card ≤ Fintype.card α) :
    9 ^ t * (badMajSet bad t).card ≤ 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := by
  have h := majority_amplification_sharp bad t hbad
  have h2 : 2 * (9 ^ t * (badMajSet bad t).card) ≤
      2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by
    calc 2 * (9 ^ t * (badMajSet bad t).card)
        ≤ 3 * (9 ^ t * (badMajSet bad t).card) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 * 9 ^ t * (badMajSet bad t).card := by ring
      _ ≤ 2 * 8 ^ t * (Fintype.card α) ^ (2 * t + 1) := h
      _ = 2 * (8 ^ t * (Fintype.card α) ^ (2 * t + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

/-- Majority amplification stated for a Boolean predicate `R : (Fin r → Bool) → Bool`
whose agreement density with `target` is at least `2/3`. -/
theorem majority_amplification_pred {r : ℕ} (R : (Fin r → Bool) → Bool) (target : Bool) (t : ℕ)
    (hgood : 2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun u : Fin r → Bool => R u = target).card) :
    9 ^ t *
      (Finset.univ.filter fun fs : Fin (2 * t + 1) → (Fin r → Bool) =>
        t < (Finset.univ.filter fun i : Fin (2 * t + 1) => R (fs i) ≠ target).card).card ≤
    8 ^ t * (2 ^ r) ^ (2 * t + 1) := by
  let bad : Finset (Fin r → Bool) := Finset.univ.filter fun u => R u ≠ target
  have hCompl : (Finset.univ.filter fun u : Fin r → Bool => R u = target).card + bad.card =
      2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r → Bool))) (p := fun u => R u = target)
    have hUniv : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hUniv] at h
    exact h
  have hbad : 3 * bad.card ≤ Fintype.card (Fin r → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hAmp := majority_amplification bad t hbad
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hAmp
  have hSetEq :
      (Finset.univ.filter fun fs : Fin (2 * t + 1) → (Fin r → Bool) =>
        t < (Finset.univ.filter fun i : Fin (2 * t + 1) => R (fs i) ≠ target).card) =
      badMajSet bad t := by
    ext fs
    simp [badMajSet, bad]
  rw [hSetEq]
  exact hAmp

/-! ### Explicit Polynomial Parameter Bounds for Lautemann Amplification -/

/-- Elementary Bernoulli inequality in `ℕ`: `(8 + t) * 8 ^ t ≤ 8 * 9 ^ t` for all `t : ℕ`. -/
theorem bernoulli_nine_eight (t : ℕ) : (8 + t) * 8 ^ t ≤ 8 * 9 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc (8 + (t + 1)) * 8 ^ (t + 1)
        = (72 + 8 * t) * 8 ^ t := by rw [pow_succ]; ring
      _ ≤ (72 + 9 * t) * 8 ^ t := by
            exact Nat.mul_le_mul_right _ (by omega)
      _ = 9 * ((8 + t) * 8 ^ t) := by ring
      _ ≤ 9 * (8 * 9 ^ t) := Nat.mul_le_mul_left 9 ih
      _ = 8 * 9 ^ (t + 1) := by rw [pow_succ]; ring

/-- Since `2 * 8 ^ 6 = 524288 < 531441 = 9 ^ 6`, raising to `s + 1` gives
`2 ^ (s + 1) * 8 ^ (6 * (s + 1)) < 9 ^ (6 * (s + 1))`. -/
theorem two_pow_mul_eight_lt_nine (s : ℕ) :
    2 ^ (s + 1) * 8 ^ (6 * (s + 1)) < 9 ^ (6 * (s + 1)) := by
  have hBase : 2 * 8 ^ 6 < 9 ^ 6 := by norm_num
  have hPow : (2 * 8 ^ 6) ^ (s + 1) < (9 ^ 6) ^ (s + 1) :=
    Nat.pow_lt_pow_left hBase (Nat.succ_ne_zero s)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hPow
  exact hPow

/-- Explicit Lautemann shift count as a linear function of the base randomness length `r`. -/
abbrev lautemannK (r : ℕ) : ℕ := 18 * r + 6

/-- Explicit Lautemann majority-repetition parameter `t` (giving `2 * t + 1` repetitions). -/
abbrev lautemannT (r : ℕ) : ℕ := 8 * lautemannK r

/-- Explicit total amplified randomness length `(2 * t + 1) * r`. -/
abbrev lautemannM (r : ℕ) : ℕ := (2 * lautemannT r + 1) * r

/-- With `k = lautemannK r`, `t = lautemannT r`, `m = lautemannM r`, we have
`2 ^ m * 8 ^ (t * k) < 9 ^ (t * k)`. -/
theorem lautemann_params_cover_arith (r : ℕ) :
    2 ^ lautemannM r * 8 ^ (lautemannT r * lautemannK r) <
      9 ^ (lautemannT r * lautemannK r) := by
  let k := lautemannK r
  let t := lautemannT r
  let m := lautemannM r
  have ht1 : 1 ≤ t := by
    dsimp only [t, lautemannT, lautemannK]
    omega
  have hExp : 6 * (m + 1) ≤ t * k := by
    dsimp only [m, k, t, lautemannM, lautemannT, lautemannK]
    nlinarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hExp
  have hStep1 : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)
  have hStep2 : 2 ^ (m + 1) * 8 ^ (6 * (m + 1)) < 9 ^ (6 * (m + 1)) :=
    two_pow_mul_eight_lt_nine m
  have hStep3 : 8 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by decide : 8 ≤ 9) d
  have h8pos : 0 < 8 ^ d := by positivity
  calc 2 ^ m * 8 ^ (t * k)
      = 2 ^ m * 8 ^ (6 * (m + 1) + d) := by rw [hd]
    _ < 2 ^ (m + 1) * 8 ^ (6 * (m + 1) + d) := Nat.mul_lt_mul_of_pos_right hStep1 (by positivity)
    _ = (2 ^ (m + 1) * 8 ^ (6 * (m + 1))) * 8 ^ d := by rw [pow_add]; ring
    _ < 9 ^ (6 * (m + 1)) * 8 ^ d := Nat.mul_lt_mul_of_pos_right hStep2 h8pos
    _ ≤ 9 ^ (6 * (m + 1)) * 9 ^ d := Nat.mul_le_mul_left _ hStep3
    _ = 9 ^ (t * k) := by rw [← pow_add, hd]

/-- With `k = lautemannK r` and `t = lautemannT r`, we have `k * 8 ^ t < 9 ^ t`. -/
theorem lautemann_params_no_cover_arith (r : ℕ) :
    lautemannK r * 8 ^ lautemannT r < 9 ^ lautemannT r := by
  have hBern := bernoulli_nine_eight (lautemannT r)
  have hLt : 8 * lautemannK r < 8 + lautemannT r := by
    dsimp only [lautemannT]
    omega
  have h8 : 8 * (lautemannK r * 8 ^ lautemannT r) < 8 * 9 ^ lautemannT r := by
    calc 8 * (lautemannK r * 8 ^ lautemannT r)
        = (8 * lautemannK r) * 8 ^ lautemannT r := by ring
      _ < (8 + lautemannT r) * 8 ^ lautemannT r :=
          Nat.mul_lt_mul_of_pos_right hLt (by positivity)
      _ ≤ 8 * 9 ^ lautemannT r := hBern
  omega

/-- **Lautemann Parameter Bridge (Coverage):**
If `A ⊆ {0, 1} ^ (lautemannM r)` satisfies the amplified high-density bound
`9 ^ t * (2 ^ m - A.card) ≤ 8 ^ t * 2 ^ m`, then Lautemann's covering condition holds
and `A` has a `k`-shift XOR-cover. -/
theorem lautemann_cover_of_amplified {r : ℕ} (A : Finset (Fin (lautemannM r) → Bool))
    (hDense : 9 ^ lautemannT r * (2 ^ lautemannM r - A.card) ≤
      8 ^ lautemannT r * 2 ^ lautemannM r) :
    ∃ s : Fin (lautemannK r) → (Fin (lautemannM r) → Bool),
      ∀ u : Fin (lautemannM r) → Bool, ∃ i : Fin (lautemannK r), vecXor u (s i) ∈ A := by
  apply lautemann_cover_exists
  let k := lautemannK r
  let t := lautemannT r
  let m := lautemannM r
  have hPow : (9 ^ t) ^ k * (2 ^ m - A.card) ^ k ≤ (8 ^ t) ^ k * (2 ^ m) ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hDense k
  rw [← pow_mul, ← pow_mul] at hPow
  have hArith := lautemann_params_cover_arith r
  have hMul : 9 ^ (t * k) * (2 ^ m * (2 ^ m - A.card) ^ k) < 9 ^ (t * k) * (2 ^ m) ^ k := by
    calc 9 ^ (t * k) * (2 ^ m * (2 ^ m - A.card) ^ k)
        = 2 ^ m * (9 ^ (t * k) * (2 ^ m - A.card) ^ k) := mul_left_comm _ _ _
      _ ≤ 2 ^ m * (8 ^ (t * k) * (2 ^ m) ^ k) := Nat.mul_le_mul_left _ hPow
      _ = (2 ^ m * 8 ^ (t * k)) * (2 ^ m) ^ k := (mul_assoc _ _ _).symm
      _ < 9 ^ (t * k) * (2 ^ m) ^ k := Nat.mul_lt_mul_of_pos_right hArith (by positivity)
  exact Nat.lt_of_mul_lt_mul_left hMul

/-- **Lautemann Parameter Bridge (Non-Coverage):**
If `A ⊆ {0, 1} ^ (lautemannM r)` satisfies the amplified low-density bound
`9 ^ t * A.card ≤ 8 ^ t * 2 ^ m`, then no `k` shifts can cover `{0, 1} ^ m`. -/
theorem lautemann_no_cover_of_amplified {r : ℕ} (A : Finset (Fin (lautemannM r) → Bool))
    (hSparse : 9 ^ lautemannT r * A.card ≤ 8 ^ lautemannT r * 2 ^ lautemannM r) :
    ∀ s : Fin (lautemannK r) → (Fin (lautemannM r) → Bool),
      ∃ u : Fin (lautemannM r) → Bool, ∀ i : Fin (lautemannK r), vecXor u (s i) ∉ A := by
  apply lautemann_no_cover
  let k := lautemannK r
  let t := lautemannT r
  let m := lautemannM r
  have hArith := lautemann_params_no_cover_arith r
  have hMul : 9 ^ t * (k * A.card) < 9 ^ t * 2 ^ m := by
    calc 9 ^ t * (k * A.card)
        = k * (9 ^ t * A.card) := mul_left_comm _ _ _
      _ ≤ k * (8 ^ t * 2 ^ m) := Nat.mul_le_mul_left _ hSparse
      _ = (k * 8 ^ t) * 2 ^ m := (mul_assoc _ _ _).symm
      _ < 9 ^ t * 2 ^ m := Nat.mul_lt_mul_of_pos_right hArith (by positivity)
  exact Nat.lt_of_mul_lt_mul_left hMul

/-- Equivalence flattening `(2 * t + 1)` blocks of `r` bits into `Fin ((2 * t + 1) * r) → Bool`. -/
def flattenBlocksEquiv (r t : ℕ) :
    (Fin (2 * t + 1) → Fin r → Bool) ≃ (Fin ((2 * t + 1) * r) → Bool) where
  toFun fs idx :=
    if hr : 0 < r then
      fs ⟨idx.1 / r, Nat.div_lt_of_lt_mul (by linarith [idx.2, mul_comm (2 * t + 1) r])⟩
         ⟨idx.1 % r, Nat.mod_lt _ hr⟩
    else
      False.elim (by have := idx.2; simp [Nat.eq_zero_of_not_pos hr] at this)
  invFun v j a := v ⟨j.1 * r + a.1, by
    have hj : j.1 + 1 ≤ 2 * t + 1 := j.2
    calc j.1 * r + a.1 < j.1 * r + r := Nat.add_lt_add_left a.2 _
      _ = (j.1 + 1) * r := by ring
      _ ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r hj⟩
  left_inv fs := by
    funext j a
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a)
    simp only [dif_pos hr]
    have hDiv : (j.1 * r + a.1) / r = j.1 := by
      rw [mul_comm j.1 r, Nat.mul_add_div hr, Nat.div_eq_of_lt a.2, add_zero]
    have hMod : (j.1 * r + a.1) % r = a.1 := by
      rw [mul_comm j.1 r, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
    congr 1 <;> apply Fin.ext <;> assumption
  right_inv v := by
    funext idx
    have hr : 0 < r := by
      by_contra h
      have h0 : r = 0 := Nat.eq_zero_of_not_pos h
      have := idx.2
      simp [h0] at this
    simp only [dif_pos hr]
    congr 1
    apply Fin.ext
    have hEq := Nat.div_add_mod idx.1 r
    linarith [mul_comm r (idx.1 / r)]

/-- Majority evaluation of `R` on a flattened `((2 * t + 1) * r)`-bit vector `v`. -/
def majFlat {r : ℕ} (R : (Fin r → Bool) → Bool) (t : ℕ)
    (v : Fin ((2 * t + 1) * r) → Bool) : Bool :=
  decide (t < (Finset.univ.filter fun j : Fin (2 * t + 1) =>
    R ((flattenBlocksEquiv r t).symm v j) = true).card)

/-- **Amplified Lautemann Dichotomy (Complete Finite-Combinatorial Core of Sipser–Gács–Lautemann):**
Given any predicate `R : (Fin r → Bool) → Bool` with `2/3`-margin around `target : Bool`,
the amplified majority predicate `majFlat R (lautemannT r)` on `m = lautemannM r` bits satisfies:
- If `target = true`, there exist `k = lautemannK r` shifts covering all `u : Fin m → Bool`.
- If `target = false`, no `k = lautemannK r` shifts can cover all `u : Fin m → Bool`. -/
theorem amplified_lautemann_dichotomy {r : ℕ} (R : (Fin r → Bool) → Bool) (target : Bool)
    (hgood : 2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun u : Fin r → Bool => R u = target).card) :
    (target = true ↔
      ∃ s : Fin (lautemannK r) → (Fin (lautemannM r) → Bool),
        ∀ u : Fin (lautemannM r) → Bool,
          ∃ i : Fin (lautemannK r),
            majFlat R (lautemannT r) (vecXor u (s i)) = true) := by
  let A : Finset (Fin (lautemannM r) → Bool) :=
    Finset.univ.filter fun v => majFlat R (lautemannT r) v = true
  have hAmp := majority_amplification_pred R target (lautemannT r) hgood
  have hEquivCard : ∀ (P : (Fin (lautemannM r) → Bool) → Bool),
      (Finset.univ.filter fun v => P v = true).card =
      (Finset.univ.filter fun fs : Fin (2 * lautemannT r + 1) → Fin r → Bool =>
        P (flattenBlocksEquiv r (lautemannT r) fs) = true).card := by
    intro P
    refine Finset.card_bij (fun v _ => (flattenBlocksEquiv r (lautemannT r)).symm v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa using hv
    · intro v₁ _ v₂ _ h
      exact (flattenBlocksEquiv r (lautemannT r)).symm.injective h
    · intro fs hfs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfs
      exact ⟨flattenBlocksEquiv r (lautemannT r) fs,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfs⟩,
        (flattenBlocksEquiv r (lautemannT r)).symm_apply_apply fs⟩
  have hPowM : (2 ^ r) ^ (2 * lautemannT r + 1) = 2 ^ lautemannM r := by
    rw [← pow_mul, mul_comm]
  rw [hPowM] at hAmp
  cases target with
  | true =>
    simp only [true_iff]
    obtain ⟨s, hs⟩ := lautemann_cover_of_amplified A (by
      have hComplCard : 2 ^ lautemannM r - A.card =
          (Finset.univ.filter fun v : Fin (lautemannM r) → Bool =>
            Bool.not (majFlat R (lautemannT r) v) = true).card := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (lautemannM r) → Bool)))
          (p := fun v => majFlat R (lautemannT r) v = true)
        have hUniv : (Finset.univ : Finset (Fin (lautemannM r) → Bool)).card = 2 ^ lautemannM r := by
          simp [Fintype.card_bool, Fintype.card_fin]
        have hNot : (Finset.univ.filter fun v : Fin (lautemannM r) → Bool =>
            ¬ (majFlat R (lautemannT r) v = true)) =
            (Finset.univ.filter fun v : Fin (lautemannM r) → Bool =>
              Bool.not (majFlat R (lautemannT r) v) = true) := by
          ext v; simp
        rw [hUniv, hNot] at h
        dsimp only [A]
        omega
      rw [hComplCard, hEquivCard (fun v => Bool.not (majFlat R (lautemannT r) v))]
      have hSetEq :
          (Finset.univ.filter fun fs : Fin (2 * lautemannT r + 1) → Fin r → Bool =>
            Bool.not (majFlat R (lautemannT r) (flattenBlocksEquiv r (lautemannT r) fs)) = true) =
          (Finset.univ.filter fun fs : Fin (2 * lautemannT r + 1) → Fin r → Bool =>
            lautemannT r < (Finset.univ.filter fun i : Fin (2 * lautemannT r + 1) =>
              R (fs i) ≠ true).card) := by
        ext fs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, majFlat,
          Equiv.symm_apply_apply, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        have hPart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * lautemannT r + 1))))
          (p := fun i => R (fs i) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hPart
        simp only [← ne_eq] at hPart
        omega
      rw [hSetEq]
      exact hAmp)
    refine ⟨s, fun u => ?_⟩
    obtain ⟨i, hi⟩ := hs u
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_forall, not_exists]
    intro s
    obtain ⟨u, hu⟩ := lautemann_no_cover_of_amplified A (by
      rw [show A.card = (Finset.univ.filter fun v : Fin (lautemannM r) → Bool =>
            majFlat R (lautemannT r) v = true).card from rfl,
          hEquivCard (majFlat R (lautemannT r))]
      have hSetEq :
          (Finset.univ.filter fun fs : Fin (2 * lautemannT r + 1) → Fin r → Bool =>
            majFlat R (lautemannT r) (flattenBlocksEquiv r (lautemannT r) fs) = true) =
          (Finset.univ.filter fun fs : Fin (2 * lautemannT r + 1) → Fin r → Bool =>
            lautemannT r < (Finset.univ.filter fun i : Fin (2 * lautemannT r + 1) =>
              R (fs i) ≠ false).card) := by
        ext fs
        simp [majFlat]
      rw [hSetEq]
      exact hAmp) s
    refine ⟨u, fun i hi => hu i ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

/-!
## Section 2: Bitstring Pairing, Witness Padding, and Concrete Boolean Circuits
-/

/-- Prefix-free double-bit encoding of a bitstring: each bit `b` becomes `[true, b]`. -/
def encodeChunk (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

/-- Concrete injective linear-length pairing of two bitstrings:
`pairBits x y = encodeChunk x ++ [false, false] ++ y`. -/
def pairBits (x y : List Bool) : List Bool :=
  encodeChunk x ++ [false, false] ++ y

/-- Total left inverse of `pairBits`. -/
def unpairBits : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let p := unpairBits rest
      (b :: p.1, p.2)
  | false :: false :: rest => ([], rest)
  | rest => ([], rest)

theorem encodeChunk_length (l : List Bool) : (encodeChunk l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp [encodeChunk] at ih ⊢
    omega

theorem pairBits_length (x y : List Bool) :
    (pairBits x y).length = 2 * x.length + 2 + y.length := by
  simp [pairBits, encodeChunk_length]
  omega

@[simp]
theorem unpairBits_pairBits (x y : List Bool) : unpairBits (pairBits x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change unpairBits (true :: b :: pairBits bs y) = (b :: bs, y)
    simp [unpairBits, ih]

theorem pairBits_injective {x₁ y₁ x₂ y₂ : List Bool}
    (h : pairBits x₁ y₁ = pairBits x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have := congrArg unpairBits h
  simpa using this

theorem unpairBits_fst_length_le (z : List Bool) : (unpairBits z).1.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_fst_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest => simp [unpairBits]
  | false :: true :: rest => simp [unpairBits]

theorem unpairBits_snd_length_le (z : List Bool) : (unpairBits z).2.length ≤ z.length := by
  match z with
  | [] => simp [unpairBits]
  | [b] => cases b <;> simp [unpairBits]
  | true :: b :: rest =>
      have ih := unpairBits_snd_length_le rest
      simp only [unpairBits, List.length_cons]
      omega
  | false :: false :: rest =>
      simp only [unpairBits, List.length_cons]
      omega
  | false :: true :: rest => simp [unpairBits]

/-- Fixed-length padded encoding of a bitstring `z` of length `≤ B` into `2 * B` bits:
each bit `b` of `z` is encoded as `[true, b]`, padded with `2 * (B - z.length)` `false` bits. -/
def encodeZ (B : ℕ) (z : List Bool) : List Bool :=
  encodeChunk z ++ List.replicate (2 * (B - z.length)) false

/-- Total decoder for `encodeZ`: collects `b` from each `[true, b]` pair and skips
`[false, _]` padding pairs. -/
def decodeZ : List Bool → List Bool
  | true :: b :: rest => b :: decodeZ rest
  | false :: _ :: rest => decodeZ rest
  | _ => []

theorem encodeZ_length (B : ℕ) (z : List Bool) (hz : z.length ≤ B) :
    (encodeZ B z).length = 2 * B := by
  simp [encodeZ, encodeChunk_length]
  omega

private lemma decodeZ_replicate_false (k : ℕ) : decodeZ (List.replicate (2 * k) false) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, List.replicate_succ, List.replicate_succ]
    simpa [decodeZ] using ih

theorem decodeZ_encodeZ (B : ℕ) (z : List Bool) : decodeZ (encodeZ B z) = z := by
  induction z generalizing B with
  | nil =>
    simpa [encodeZ, encodeChunk] using decodeZ_replicate_false B
  | cons b bs ih =>
    change decodeZ (true :: b :: (encodeChunk bs ++ List.replicate (2 * (B - (bs.length + 1))) false)) =
      b :: bs
    have h : B - (bs.length + 1) = (B - 1) - bs.length := by omega
    rw [decodeZ, h]
    exact congrArg (b :: ·) (ih (B - 1))

theorem decodeZ_length_le (bs : List Bool) : (decodeZ bs).length ≤ bs.length := by
  match bs with
  | [] => simp [decodeZ]
  | [_] => simp [decodeZ]
  | true :: b :: rest =>
      have ih := decodeZ_length_le rest
      simp only [decodeZ, List.length_cons]
      omega
  | false :: _ :: rest =>
      have ih := decodeZ_length_le rest
      simp only [decodeZ, List.length_cons]
      omega

/-- Convert a list of booleans to a fixed-length vector, padding missing entries with `false`. -/
def listToVec (n : ℕ) (l : List Bool) : Fin n → Bool :=
  fun i => l.getD i.1 false

@[simp]
theorem listToVec_ofFn {n : ℕ} (v : Fin n → Bool) : listToVec n (List.ofFn v) = v := by
  funext i
  simp [listToVec, List.getD_eq_getElem?_getD]

theorem ofFn_listToVec {n : ℕ} (l : List Bool) (hl : l.length = n) :
    List.ofFn (listToVec n l) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi₁ hi₂
    simp [listToVec, List.getD_eq_getElem?_getD, hi₂]

/-! ### Concrete Straight-Line Boolean Circuits (`PHCircuit` & `PHMultiCircuit`) -/

/-- A fan-in-2 Boolean gate referencing wire indices strictly below `w`. -/
inductive PHGate (w : ℕ) where
  | const (b : Bool) : PHGate w
  | not (i : Fin w) : PHGate w
  | and (i j : Fin w) : PHGate w
  | or (i j : Fin w) : PHGate w
  deriving DecidableEq

/-- Evaluate a single gate given the Boolean values of all lower-indexed wires. -/
def evalGate {w : ℕ} (wire : Fin w → Bool) : PHGate w → Bool
  | .const b => b
  | .not i => !(wire i)
  | .and i j => wire i && wire j
  | .or i j => wire i || wire j

/-- Map wire indices of a gate along a function `f : Fin w₁ → Fin w₂`. -/
def PHGate.map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) : PHGate w₁ → PHGate w₂
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

@[simp]
theorem evalGate_map {w₁ w₂ : ℕ} (f : Fin w₁ → Fin w₂) (wire : Fin w₂ → Bool) (g : PHGate w₁) :
    evalGate wire (g.map f) = evalGate (wire ∘ f) g := by
  cases g <;> rfl

/-- Evaluate the first `m` gates (`m ≤ s`) of a straight-line circuit on `n` input bits. -/
def evalWires {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) : (m : ℕ) → (hm : m ≤ s) → Fin (n + m) → Bool
  | 0, _, i => x i
  | m + 1, hm, i =>
      let prev := evalWires gates x m (Nat.le_of_succ_le hm)
      if hlt : i.1 < n + m then
        prev ⟨i.1, hlt⟩
      else
        evalGate prev (gates ⟨m, hm⟩)

/-- Stability of wire evaluation under adding more gates. -/
theorem evalWires_lt {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ s) (i : Fin (n + m₁)) :
    evalWires gates x m₂ hm₂ ⟨i.1, by omega⟩ =
      evalWires gates x m₁ (le_trans h₁₂ hm₂) i := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst h0
    rfl
  | succ m₂ ih =>
    by_cases hEq : m₁ = m₂ + 1
    · subst hEq
      rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : i.1 < n + m₂ := by omega
      simp only [evalWires, dif_pos hlt]
      exact ih hle (Nat.le_of_succ_le hm₂)

/-- Wire evaluation at an input wire `< n` returns the input bit. -/
theorem evalWires_input {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m : ℕ} (hm : m ≤ s) (i : Fin n) :
    evalWires gates x m hm ⟨i.1, by omega⟩ = x i := by
  simpa [evalWires] using evalWires_lt gates x (Nat.zero_le m) hm i

/-- Wire evaluation at gate wire `n + k` equals `evalGate` on the previous `n + k` wires. -/
theorem evalWires_gate {n s : ℕ} (gates : (k : Fin s) → PHGate (n + k.1))
    (x : Fin n → Bool) {m : ℕ} (hm : m ≤ s) (k : Fin m) :
    evalWires gates x m hm ⟨n + k.1, by omega⟩ =
      evalGate (evalWires gates x k.1 (by omega)) (gates ⟨k.1, by omega⟩) := by
  have hle : k.1 + 1 ≤ m := k.2
  have hStep := evalWires_lt gates x hle hm ⟨n + k.1, by omega⟩
  rw [hStep]
  simp [evalWires]

/-- Wire evaluation depends only on the gates at indices `< m`. -/
theorem evalWires_congr {n s₁ s₂ : ℕ}
    (gates₁ : (k : Fin s₁) → PHGate (n + k.1))
    (gates₂ : (k : Fin s₂) → PHGate (n + k.1))
    (x : Fin n → Bool) (m : ℕ) (hm₁ : m ≤ s₁) (hm₂ : m ≤ s₂)
    (hEq : ∀ k : ℕ, (hk : k < m) → gates₁ ⟨k, by omega⟩ = gates₂ ⟨k, by omega⟩) :
    evalWires gates₁ x m hm₁ = evalWires gates₂ x m hm₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [evalWires]
    have hPrev := ih (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂)
      (fun k hk => hEq k (Nat.lt_succ_of_lt hk))
    split_ifs with hlt
    · exact congrFun hPrev ⟨i.1, hlt⟩
    · rw [hPrev, hEq m (Nat.lt_succ_self m)]

/-- A single-output straight-line Boolean circuit with `n` input bits and `s` gates. -/
structure PHCircuit (n s : ℕ) where
  gates : (k : Fin s) → PHGate (n + k.1)
  out : Fin (n + s)

/-- Evaluate a single-output Boolean circuit on an `n`-bit input. -/
def PHCircuit.eval {n s : ℕ} (c : PHCircuit n s) (x : Fin n → Bool) : Bool :=
  evalWires c.gates x s le_rfl c.out

/-- A multi-output straight-line Boolean circuit with `n` inputs, `s` gates, and `m` outputs. -/
structure PHMultiCircuit (n s m : ℕ) where
  gates : (k : Fin s) → PHGate (n + k.1)
  outs : Fin m → Fin (n + s)

/-- Evaluate a multi-output Boolean circuit on an `n`-bit input. -/
def PHMultiCircuit.evalMulti {n s m : ℕ} (c : PHMultiCircuit n s m) (x : Fin n → Bool) :
    Fin m → Bool :=
  fun j => evalWires c.gates x s le_rfl (c.outs j)

/-- A language `L : List Bool → Bool` has polynomial-size circuits (`L ∈ P/poly`). -/
def HasPolyCircuits (L : List Bool → Bool) : Prop :=
  ∃ sPoly : Polynomial ℕ, ∀ n : ℕ, ∃ c : PHCircuit n (sPoly.eval n),
    ∀ x : Fin n → Bool, c.eval x = L (List.ofFn x)

/-- Embed a circuit `c : PHCircuit m s₂` into a larger gate array with `N` inputs and `s₁`
preceding gates, feeding `c`'s `m` inputs from chosen existing wires `inp : Fin m → Fin (N + s₁)`. -/
def embedGates {N s₁ m s₂ : ℕ}
    (base : (k : Fin s₁) → PHGate (N + k.1))
    (inp : Fin m → Fin (N + s₁))
    (sub : (k : Fin s₂) → PHGate (m + k.1)) :
    (k : Fin (s₁ + s₂)) → PHGate (N + k.1) :=
  fun k =>
    if hk : k.1 < s₁ then
      base ⟨k.1, hk⟩
    else
      (sub ⟨k.1 - s₁, by omega⟩).map fun w =>
        if hw : w.1 < m then
          ⟨(inp ⟨w.1, hw⟩).1, by omega⟩
        else
          ⟨N + s₁ + (w.1 - m), by
            have hw2 : w.1 < m + (k.1 - s₁) := w.2
            omega⟩

/-- Correctness of `embedGates`: wires `N + s₁ + j` compute the exact gate values of `sub`
evaluated on the values of the chosen input wires `inp`. -/
theorem evalWires_embedGates {N s₁ m s₂ : ℕ}
    (base : (k : Fin s₁) → PHGate (N + k.1))
    (inp : Fin m → Fin (N + s₁))
    (sub : (k : Fin s₂) → PHGate (m + k.1))
    (x : Fin N → Bool) :
    let full := embedGates base inp sub
    let baseWires := evalWires base x s₁ le_rfl
    let subIn : Fin m → Bool := fun i => baseWires (inp i)
    ∀ (t : ℕ) (ht : t ≤ s₂) (w : Fin (m + t)),
      evalWires sub subIn t ht w =
        if hw : w.1 < m then
          evalWires full x (s₁ + t) (Nat.add_le_add_left ht s₁) ⟨(inp ⟨w.1, hw⟩).1, by omega⟩
        else
          evalWires full x (s₁ + t) (Nat.add_le_add_left ht s₁)
            ⟨N + s₁ + (w.1 - m), by omega⟩ := by
  intro full baseWires subIn t
  have hBaseEq : evalWires full x s₁ (Nat.le_add_right s₁ s₂) = baseWires := by
    apply evalWires_congr
    intro k hk
    simp [full, embedGates, hk]
  induction t with
  | zero =>
    intro ht w
    have hw : w.1 < m := w.2
    simp only [dif_pos hw]
    rw [evalWires_lt full x (Nat.le_add_right s₁ 0) (Nat.add_le_add_left ht s₁) (inp ⟨w.1, hw⟩)]
    simp [evalWires, subIn, hBaseEq]
  | succ t ih =>
    intro ht w
    by_cases hwlt : w.1 < m + t
    · have hSub := evalWires_lt sub subIn (Nat.le_succ t) ht ⟨w.1, hwlt⟩
      rw [hSub, ih (Nat.le_of_succ_le ht) ⟨w.1, hwlt⟩]
      by_cases hwm : w.1 < m
      · simp only [dif_pos hwm]
        have hStep := evalWires_lt full x (Nat.le_succ (s₁ + t)) (Nat.add_le_add_left ht s₁)
          ⟨(inp ⟨w.1, hwm⟩).1, by omega⟩
        exact hStep.symm
      · simp only [dif_neg hwm]
        have hStep := evalWires_lt full x (Nat.le_succ (s₁ + t)) (Nat.add_le_add_left ht s₁)
          ⟨N + s₁ + (w.1 - m), by omega⟩
        exact hStep.symm
    · have hwEq : w.1 = m + t := by omega
      have hNotM : ¬ w.1 < m := by omega
      simp only [dif_neg hNotM]
      have hLHS : evalWires sub subIn (t + 1) ht w =
          evalGate (evalWires sub subIn t (Nat.le_of_succ_le ht)) (sub ⟨t, ht⟩) := by
        have : w = ⟨m + t, by omega⟩ := Fin.ext hwEq
        rw [this]
        simp [evalWires]
      have hRHS :
          evalWires full x (s₁ + (t + 1)) (Nat.add_le_add_left ht s₁)
            ⟨N + s₁ + (w.1 - m), by omega⟩ =
          evalGate (evalWires full x (s₁ + t) (by omega))
            (full ⟨s₁ + t, by omega⟩) := by
        have hIdx : N + s₁ + (w.1 - m) = N + (s₁ + t) := by omega
        have hFin : (⟨N + s₁ + (w.1 - m), by omega⟩ : Fin (N + (s₁ + (t + 1)))) =
            ⟨N + (s₁ + t), by omega⟩ := Fin.ext hIdx
        rw [hFin]
        simpa [Nat.add_assoc] using
          evalWires_gate full x (Nat.add_le_add_left ht s₁) ⟨s₁ + t, by omega⟩
      rw [hLHS, hRHS]
      have hGate : full ⟨s₁ + t, by omega⟩ =
          (sub ⟨t, ht⟩).map (fun u : Fin (m + t) =>
            if hu : u.1 < m then ⟨(inp ⟨u.1, hu⟩).1, by
              have hInp := (inp ⟨u.1, hu⟩).2
              show (inp ⟨u.1, hu⟩).1 < N + (s₁ + t)
              omega⟩
            else ⟨N + s₁ + (u.1 - m), by
              have hu2 := u.2
              show N + s₁ + (u.1 - m) < N + (s₁ + t)
              omega⟩) := by
        simp only [full, embedGates, Nat.not_lt.mpr (Nat.le_add_right s₁ t), ↓reduceDIte]
        have hKey : ∀ (k₁ k₂ : Fin s₂)
            (f₁ : Fin (m + k₁.1) → Fin (N + (s₁ + t)))
            (f₂ : Fin (m + k₂.1) → Fin (N + (s₁ + t))),
            k₁ = k₂ →
            (∀ (a : Fin (m + k₁.1)) (b : Fin (m + k₂.1)), a.1 = b.1 → f₁ a = f₂ b) →
            (sub k₁).map f₁ = (sub k₂).map f₂ := by
          intro k₁ k₂ f₁ f₂ hk hf
          subst hk
          cases sub k₁ with
          | const b => rfl
          | not i => exact congrArg PHGate.not (hf i i rfl)
          | and i j => exact congrArg₂ PHGate.and (hf i i rfl) (hf j j rfl)
          | or i j => exact congrArg₂ PHGate.or (hf i i rfl) (hf j j rfl)
        refine hKey ⟨s₁ + t - s₁, by omega⟩ ⟨t, ht⟩ _ _ (Fin.ext (Nat.add_sub_cancel_left s₁ t)) ?_
        intro a b hab
        by_cases ha : a.1 < m
        · have hb : b.1 < m := by omega
          simp only [dif_pos ha, dif_pos hb]
          apply Fin.ext
          dsimp only
          have hFin : (⟨a.1, ha⟩ : Fin m) = ⟨b.1, hb⟩ := Fin.ext hab
          rw [hFin]
        · have hb : ¬ b.1 < m := by omega
          simp only [dif_neg ha, dif_neg hb]
          apply Fin.ext
          simp [hab]
      rw [hGate, evalGate_map]
      congr 1
      funext u
      simp only [Function.comp_apply]
      have hIH := ih (Nat.le_of_succ_le ht) u
      by_cases hu : u.1 < m
      · simpa [dif_pos hu] using hIH
      · simpa [dif_neg hu] using hIH

/-- Compose a multi-output circuit `f : PHMultiCircuit n s₁ m` with a single-output circuit
`c : PHCircuit m s₂`, obtaining a single-output circuit of size `s₁ + s₂`. -/
def PHCircuit.compMulti {n s₁ m s₂ : ℕ} (c : PHCircuit m s₂) (f : PHMultiCircuit n s₁ m) :
    PHCircuit n (s₁ + s₂) where
  gates := embedGates f.gates f.outs c.gates
  out :=
    if h : c.out.1 < m then
      ⟨(f.outs ⟨c.out.1, h⟩).1, by omega⟩
    else
      ⟨n + s₁ + (c.out.1 - m), by omega⟩

theorem PHCircuit.eval_compMulti {n s₁ m s₂ : ℕ} (c : PHCircuit m s₂)
    (f : PHMultiCircuit n s₁ m) (x : Fin n → Bool) :
    (c.compMulti f).eval x = c.eval (f.evalMulti x) := by
  dsimp only [PHCircuit.eval, PHCircuit.compMulti, PHMultiCircuit.evalMulti]
  have h := evalWires_embedGates f.gates f.outs c.gates x s₂ le_rfl c.out
  by_cases hOut : c.out.1 < m
  · simp only [dif_pos hOut] at h ⊢
    exact h.symm
  · simp only [dif_neg hOut] at h ⊢
    exact h.symm

/-- Restrict a circuit `c : PHCircuit (hLen + n) s` by hardcoding its first `hLen` input bits
to a fixed constant vector `hdr : Fin hLen → Bool`, yielding a circuit on `n` inputs of size
`2 + s` (2 constant gates for `false` and `true`, followed by `s` embedded gates). -/
def PHCircuit.restrictPrefix {hLen n s : ℕ} (hdr : Fin hLen → Bool)
    (c : PHCircuit (hLen + n) s) : PHCircuit n (2 + s) :=
  let constGates : (k : Fin 2) → PHGate (n + k.1) := fun k =>
    if k.1 = 0 then .const false else .const true
  let inp : Fin (hLen + n) → Fin (n + 2) := fun i =>
    if hi : i.1 < hLen then
      if hdr ⟨i.1, hi⟩ then ⟨n + 1, by omega⟩ else ⟨n, by omega⟩
    else
      ⟨i.1 - hLen, by omega⟩
  { gates := embedGates constGates inp c.gates
    out :=
      if h : c.out.1 < hLen + n then
        ⟨(inp ⟨c.out.1, h⟩).1, by omega⟩
      else
        ⟨n + 2 + (c.out.1 - (hLen + n)), by omega⟩ }

theorem PHCircuit.eval_restrictPrefix {hLen n s : ℕ} (hdr : Fin hLen → Bool)
    (c : PHCircuit (hLen + n) s) (x : Fin n → Bool) :
    (c.restrictPrefix hdr).eval x =
      c.eval (fun i : Fin (hLen + n) =>
        if hi : i.1 < hLen then hdr ⟨i.1, hi⟩ else x ⟨i.1 - hLen, by omega⟩) := by
  dsimp only [PHCircuit.eval, PHCircuit.restrictPrefix]
  let constGates : (k : Fin 2) → PHGate (n + k.1) := fun k =>
    if k.1 = 0 then .const false else .const true
  let inp : Fin (hLen + n) → Fin (n + 2) := fun i =>
    if hi : i.1 < hLen then
      if hdr ⟨i.1, hi⟩ then ⟨n + 1, by omega⟩ else ⟨n, by omega⟩
    else
      ⟨i.1 - hLen, by omega⟩
  have hSub := evalWires_embedGates constGates inp c.gates x s le_rfl c.out
  have hSubIn :
      (fun i : Fin (hLen + n) => evalWires constGates x 2 le_rfl (inp i)) =
      (fun i : Fin (hLen + n) =>
        if hi : i.1 < hLen then hdr ⟨i.1, hi⟩ else x ⟨i.1 - hLen, by omega⟩) := by
    funext i
    dsimp only [inp]
    split_ifs with hi hhdr
    · have hg := evalWires_gate constGates x (le_refl 2) ⟨1, by omega⟩
      simpa [constGates, evalGate, hhdr] using hg
    · have hg := evalWires_gate constGates x (le_refl 2) ⟨0, by omega⟩
      have hFalse : hdr ⟨i.1, hi⟩ = false := Bool.eq_false_iff.mpr hhdr
      simpa [constGates, evalGate, hFalse] using hg
    · exact evalWires_input constGates x (le_refl 2) ⟨i.1 - hLen, by omega⟩
  rw [hSubIn] at hSub
  by_cases hOut : c.out.1 < hLen + n
  · simp only [dif_pos hOut] at hSub ⊢
    exact hSub.symm
  · simp only [dif_neg hOut] at hSub ⊢
    exact hSub.symm

/-! ### Polynomial-Length Bitstring Encoding of `PHCircuit n s` -/

/-- Fixed-width unary wire encoding of `i : Fin w` into `W` bits (`w ≤ W`). -/
def encodeWire {w W : ℕ} (i : Fin w) : List Bool :=
  List.ofFn fun k : Fin W => decide (k.1 < i.1)

/-- Total decoder for `encodeWire` when `0 < w`. -/
def decodeWire {w : ℕ} (hw : 0 < w) (l : List Bool) : Fin w :=
  ⟨min (l.count true) (w - 1), by omega⟩

theorem encodeWire_length {w W : ℕ} (i : Fin w) : (encodeWire (W := W) i).length = W := by
  simp [encodeWire]

private lemma count_true_ofFn_lt {W : ℕ} (a : ℕ) (ha : a ≤ W) :
    (List.ofFn fun k : Fin W => decide (k.1 < a)).count true = a := by
  induction W generalizing a with
  | zero =>
    have h0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst h0
    simp
  | succ W ih =>
    rw [List.ofFn_succ, List.count_cons]
    cases a with
    | zero =>
      have ih0 := ih 0 (Nat.zero_le W)
      simp only [Nat.not_lt_zero, decide_false] at ih0 ⊢
      simpa using ih0
    | succ a =>
      have h0 : decide ((0 : Fin (W + 1)).1 < a + 1) = true := by simp
      have hSucc : (fun k : Fin W => decide (k.succ.1 < a + 1)) =
          (fun k : Fin W => decide (k.1 < a)) := by
        funext k; simp [Fin.val_succ]
      rw [h0, hSucc, ih a (Nat.le_of_succ_le_succ ha)]
      simp

theorem decodeWire_encodeWire {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) (i : Fin w) :
    decodeWire hw (encodeWire (W := W) i) = i := by
  apply Fin.ext
  dsimp only [decodeWire, encodeWire]
  rw [count_true_ofFn_lt i.1 (by omega)]
  omega

/-- Bit-width of a single encoded gate in a circuit with total wire count `W = n + s`. -/
def gateEncLen (W : ℕ) : ℕ := 3 + 2 * W

/-- Total bitstring encoding length of a `PHCircuit n s`. -/
def circuitEncLen (n s : ℕ) : ℕ := s * gateEncLen (n + s) + (n + s)

/-- Encode a single gate `g : PHGate w` (`w ≤ W`) into `3 + 2 * W` bits. -/
def encodeGate {w W : ℕ} : PHGate w → List Bool
  | .const false => [false, false, false] ++ List.replicate (2 * W) false
  | .const true  => [false, false, true]  ++ List.replicate (2 * W) false
  | .not i       => [false, true, false]  ++ encodeWire (W := W) i ++ List.replicate W false
  | .and i j     => [true, false, false]  ++ encodeWire (W := W) i ++ encodeWire (W := W) j
  | .or i j      => [true, true, false]   ++ encodeWire (W := W) i ++ encodeWire (W := W) j

/-- Decode a gate `PHGate w` from a bitstring block of width `3 + 2 * W` (total for `0 < w`). -/
def decodeGate {w : ℕ} (W : ℕ) (hw : 0 < w) (bs : List Bool) : PHGate w :=
  let b0 := bs.getD 0 false
  let b1 := bs.getD 1 false
  let b2 := bs.getD 2 false
  let w1 := decodeWire hw ((bs.drop 3).take W)
  let w2 := decodeWire hw ((bs.drop (3 + W)).take W)
  if !b0 && !b1 && !b2 then .const false
  else if !b0 && !b1 && b2 then .const true
  else if !b0 && b1 && !b2 then .not w1
  else if b0 && !b1 && !b2 then .and w1 w2
  else .or w1 w2

theorem encodeGate_length {w W : ℕ} (g : PHGate w) :
    (encodeGate (W := W) g).length = gateEncLen W := by
  cases g with
  | const b => cases b <;> simp [encodeGate, gateEncLen] <;> omega
  | not i => simp [encodeGate, gateEncLen, encodeWire_length]; omega
  | and i j => simp [encodeGate, gateEncLen, encodeWire_length]; omega
  | or i j => simp [encodeGate, gateEncLen, encodeWire_length]; omega

theorem decodeGate_encodeGate {w W : ℕ} (hw : 0 < w) (hW : w ≤ W) (g : PHGate w) :
    decodeGate W hw (encodeGate (W := W) g) = g := by
  cases g with
  | const b =>
    cases b <;> simp [encodeGate, decodeGate, List.getD_eq_getElem?_getD]
  | not i =>
    have hTake : ((encodeWire (W := W) i ++ List.replicate W false).take W) =
        encodeWire (W := W) i := by
      rw [List.take_left' (encodeWire_length i)]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake]
    exact congrArg PHGate.not (decodeWire_encodeWire hw hW i)
  | and i j =>
    have hTake1 : ((encodeWire (W := W) i ++ encodeWire (W := W) j).take W) =
        encodeWire (W := W) i :=
      List.take_left' (encodeWire_length i)
    have hDrop2 : (true :: false :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W) = encodeWire (W := W) j := by
      rw [Nat.add_comm 3 W, ← List.drop_drop]
      simp [encodeWire_length]
    have hTake2 : ((true :: false :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W)).take W = encodeWire (W := W) j := by
      rw [hDrop2, List.take_of_length_le (by simp [encodeWire_length])]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake1, hTake2]
    rw [decodeWire_encodeWire hw hW i, decodeWire_encodeWire hw hW j]
  | or i j =>
    have hTake1 : ((encodeWire (W := W) i ++ encodeWire (W := W) j).take W) =
        encodeWire (W := W) i :=
      List.take_left' (encodeWire_length i)
    have hDrop2 : (true :: true :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W) = encodeWire (W := W) j := by
      rw [Nat.add_comm 3 W, ← List.drop_drop]
      simp [encodeWire_length]
    have hTake2 : ((true :: true :: false :: (encodeWire (W := W) i ++ encodeWire (W := W) j)).drop
        (3 + W)).take W = encodeWire (W := W) j := by
      rw [hDrop2, List.take_of_length_le (by simp [encodeWire_length])]
    simp only [decodeGate, encodeGate, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hTake1, hTake2]
    rw [decodeWire_encodeWire hw hW i, decodeWire_encodeWire hw hW j]

/-- Encode a circuit `c : PHCircuit n s` (`0 < n`) into a bitstring of length `circuitEncLen n s`. -/
def encodeCircuit {n s : ℕ} (c : PHCircuit n s) : List Bool :=
  (List.ofFn fun k : Fin s => encodeGate (W := n + s) (c.gates k)).flatten ++
    encodeWire (W := n + s) c.out

/-- Decode any bitstring into a `PHCircuit n s` (total for `0 < n`). -/
def decodeCircuit {n s : ℕ} (hn : 0 < n) (bs : List Bool) : PHCircuit n s where
  gates k :=
    let W := n + s
    let G := gateEncLen W
    decodeGate W (by omega) ((bs.drop (k.1 * G)).take G)
  out :=
    let W := n + s
    let G := gateEncLen W
    decodeWire (by omega) ((bs.drop (s * G)).take W)

private lemma length_flatten_ofFn_const {α : Type*} {s L : ℕ} (f : Fin s → List α)
    (hf : ∀ k, (f k).length = L) : (List.ofFn f).flatten.length = s * L := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
      ih (fun k => f k.succ) (fun k => hf k.succ)]
    ring

private lemma drop_take_flatten_ofFn {α : Type*} {s L : ℕ} (f : Fin s → List α)
    (hf : ∀ k, (f k).length = L) (tail : List α) (k : Fin s) :
    (((List.ofFn f).flatten ++ tail).drop (k.1 * L)).take L = f k := by
  induction s with
  | zero => exact Fin.elim0 k
  | succ s ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.append_assoc]
    refine Fin.cases ?_ ?_ k
    · simp [hf 0]
    · intro k'
      have hMul : (k'.succ.1) * L = L + k'.1 * L := by
        simp [Fin.val_succ]; ring
      have hDrop0 : (f 0 ++ ((List.ofFn fun i : Fin s => f i.succ).flatten ++ tail)).drop L =
          (List.ofFn fun i : Fin s => f i.succ).flatten ++ tail := by
        rw [← hf 0, List.drop_left]
      rw [hMul, ← List.drop_drop, hDrop0]
      exact ih (fun j => f j.succ) (fun j => hf j.succ) k'

theorem encodeCircuit_length {n s : ℕ} (c : PHCircuit n s) :
    (encodeCircuit c).length = circuitEncLen n s := by
  simp only [encodeCircuit, circuitEncLen, List.length_append, encodeWire_length]
  rw [length_flatten_ofFn_const _ (fun k => encodeGate_length (W := n + s) (c.gates k))]

theorem decodeCircuit_encodeCircuit {n s : ℕ} (hn : 0 < n) (c : PHCircuit n s) :
    decodeCircuit hn (encodeCircuit c) = c := by
  cases c with
  | mk gates out =>
    dsimp only [decodeCircuit, encodeCircuit]
    congr 1
    · funext k
      have hSlice := drop_take_flatten_ofFn
        (f := fun j : Fin s => encodeGate (W := n + s) (gates j))
        (hf := fun j => encodeGate_length (W := n + s) (gates j))
        (tail := encodeWire (W := n + s) out)
        k
      rw [hSlice]
      exact decodeGate_encodeGate (w := n + k.1) (W := n + s) (by omega) (by omega) (gates k)
    · have hFlatLen :
          (List.ofFn fun j : Fin s =>
            encodeGate (W := n + s) (gates j)).flatten.length =
          s * gateEncLen (n + s) :=
        length_flatten_ofFn_const _ (fun j => encodeGate_length (W := n + s) (gates j))
      have hDrop :
          ((List.ofFn fun j : Fin s =>
            encodeGate (W := n + s) (gates j)).flatten ++
            encodeWire (W := n + s) out).drop (s * gateEncLen (n + s)) =
          encodeWire (W := n + s) out := by
        rw [← hFlatLen, List.drop_left]
      rw [hDrop, List.take_of_length_le (by simp [encodeWire_length])]
      exact decodeWire_encodeWire (w := n + s) (W := n + s) (by omega) le_rfl out

/-!
## Section 3: Polynomial-Time Predicate Abstraction and the Polynomial Hierarchy
-/

/-- Every polynomial with `ℕ` coefficients is monotone on `ℕ`. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Complement of a bitstring language `L : List Bool → Bool`. -/
def complLang (L : List Bool → Bool) : List Bool → Bool :=
  fun x => !(L x)

@[simp]
theorem complLang_apply (L : List Bool → Bool) (x : List Bool) : complLang L x = !(L x) := rfl

@[simp]
theorem complLang_complLang (L : List Bool → Bool) : complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-- Helper: extract the `r`-bit XOR slice `(rand ⊕ shift_i)[j * r .. (j + 1) * r)` from an encoded
Lautemann tuple `u = pairBits (pairBits (pairBits (pairBits x shifts) rand) idxI) idxJ`. -/
def lautemannXorSlice (p : Polynomial ℕ) (u : List Bool) : List Bool :=
  let u3 := (unpairBits u).1
  let idxJ := (unpairBits u).2
  let u2 := (unpairBits u3).1
  let idxI := (unpairBits u3).2
  let u1 := (unpairBits u2).1
  let rand := (unpairBits u2).2
  let x := (unpairBits u1).1
  let shifts := (unpairBits u1).2
  let r := p.eval x.length
  let m := lautemannM r
  let i := idxI.length
  let j := idxJ.length
  pairBits x (List.ofFn fun a : Fin r =>
    xor (rand.getD (j * r + a.1) false) (shifts.getD (i * m + j * r + a.1) false))

theorem lautemannXorSlice_length_le (p : Polynomial ℕ) (u : List Bool) :
    (lautemannXorSlice p u).length ≤ 2 * u.length + 2 + p.eval u.length := by
  dsimp only [lautemannXorSlice]
  rw [pairBits_length, List.length_ofFn]
  have hx1 : (unpairBits (unpairBits (unpairBits (unpairBits u).1).1).1).1.length ≤ u.length :=
    le_trans (unpairBits_fst_length_le _)
      (le_trans (unpairBits_fst_length_le _)
        (le_trans (unpairBits_fst_length_le _) (unpairBits_fst_length_le _)))
  have hp := poly_eval_mono p hx1
  omega

/-- Adaptive polynomial-time bit-accumulation loop: starting from `[]`, perform `steps` iterations,
each time appending the single bit `stepBit (pairBits u acc)` to `acc`. -/
def bitLoop (stepBit : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, u =>
      let acc := bitLoop stepBit k u
      acc ++ [stepBit (pairBits u acc)]

theorem bitLoop_length (stepBit : List Bool → Bool) (steps : ℕ) (u : List Bool) :
    (bitLoop stepBit steps u).length = steps := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    simp [bitLoop, ih]

/-- Witness-length upper bound polynomial `q(n) = p₂(2 * n + 2 + p₁(n))` for Karp–Lipton. -/
noncomputable def klWitnessBoundPoly (p₁ p₂ : Polynomial ℕ) : Polynomial ℕ :=
  p₂.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁)

/-- Fixed query bitstring length `M(n) = 4 * n + 6 + 4 * p₁(n) + 4 * q(n)` for Karp–Lipton. -/
noncomputable def klQueryLenPoly (p₁ p₂ : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 6 +
    Polynomial.C 4 * p₁ + Polynomial.C 4 * klWitnessBoundPoly p₁ p₂

theorem klQueryLenPoly_pos (p₁ p₂ : Polynomial ℕ) (n : ℕ) :
    0 < (klQueryLenPoly p₁ p₂).eval n := by
  simp [klQueryLenPoly]

/-- Construct the fixed-length padded prefix query for Karp–Lipton self-reduction from
`u = pairBits (pairBits (pairBits x encD) y) acc`. -/
noncomputable def klPrefixQuery (p₁ p₂ : Polynomial ℕ) (u : List Bool) : List Bool :=
  let u2 := (unpairBits u).1
  let acc := (unpairBits u).2
  let u1 := (unpairBits u2).1
  let y := (unpairBits u2).2
  let x := (unpairBits u1).1
  let q := (klWitnessBoundPoly p₁ p₂).eval x.length
  pairBits (pairBits x (encodeZ (p₁.eval x.length) y)) (encodeZ (2 * q) (acc ++ [true]))

theorem klPrefixQuery_length_exact (p₁ p₂ : Polynomial ℕ) (x encD y acc : List Bool)
    (hy : y.length ≤ p₁.eval x.length)
    (hacc : acc.length + 1 ≤ 2 * (klWitnessBoundPoly p₁ p₂).eval x.length) :
    (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x encD) y) acc)).length =
      (klQueryLenPoly p₁ p₂).eval x.length := by
  simp only [klPrefixQuery, unpairBits_pairBits, pairBits_length]
  rw [encodeZ_length _ y hy, encodeZ_length _ (acc ++ [true]) (by simp; omega)]
  simp only [klQueryLenPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

theorem klPrefixQuery_length_poly_bound (p₁ p₂ : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ u : List Bool, (klPrefixQuery p₁ p₂ u).length ≤ Q.eval u.length := by
  refine ⟨Polynomial.C 10 * Polynomial.X + Polynomial.C 8 +
      Polynomial.C 4 * p₁ + Polynomial.C 4 * klWitnessBoundPoly p₁ p₂, fun u => ?_⟩
  dsimp only [klPrefixQuery]
  have hx : (unpairBits (unpairBits (unpairBits u).1).1).1.length ≤ u.length :=
    le_trans (unpairBits_fst_length_le _)
      (le_trans (unpairBits_fst_length_le _) (unpairBits_fst_length_le _))
  have hy : (unpairBits (unpairBits u).1).2.length ≤ u.length :=
    le_trans (unpairBits_snd_length_le _) (unpairBits_fst_length_le _)
  have hacc : (unpairBits u).2.length ≤ u.length := unpairBits_snd_length_le _
  have hp1 := poly_eval_mono p₁ hx
  have hq := poly_eval_mono (klWitnessBoundPoly p₁ p₂) hx
  simp only [pairBits_length, encodeZ, List.length_append, encodeChunk_length,
    List.length_replicate, List.length_cons, List.length_nil,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Circuit Value Problem (`CVP`): given `u = pairBits (pairBits encD inp) tag`, decode
`encD` as a `PHCircuit (mPoly(|tag|)) (sPoly(|tag|))` and evaluate it on `inp`. -/
def cvpEval (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n) (u : List Bool) : Bool :=
  let u1 := (unpairBits u).1
  let tag := (unpairBits u).2
  let encD := (unpairBits u1).1
  let inp := (unpairBits u1).2
  let n := tag.length
  (decodeCircuit (s := sPoly.eval n) (hm n) encD).eval (listToVec (mPoly.eval n) inp)

/-- A clean, minimal abstraction of polynomial-time decidable languages (`P`) and polynomial-time
computable functions (`FP`).

Every field corresponds to a standard textbook closure property of `P`/`FP`:
- Boolean closure (`const_mem`, `not_mem`, `and_mem`) and composition (`comp_lang`, `id_fun`,
  `comp_fun`),
- Pairing/unpairing, appending, constant lists, and polynomial length comparisons,
- Polynomial-bounded threshold counting (`bounded_threshold_mem`),
- Polynomial-bounded adaptive bit loops (`bitLoop_fun`),
- Concrete polynomial-time bitstring operations (`lautemannXorSlice`, `decodeZ`, `klPrefixQuery`)
  and the Circuit Value Problem (`cvp_mem`, Ladner 1975).

This abstraction is designed to instantiate directly to
`FormalConjecturesForMathlib.Computability.Complexity.IsPolyTime` once Turing-machine subroutine
composition is available, while `PolyPredClass.allPolyBounded` below witnesses consistency. -/
structure PolyPredClass where
  langs : Set (List Bool → Bool)
  funs : Set (List Bool → List Bool)
  fun_poly_bound : ∀ {f}, f ∈ funs → ∃ q : Polynomial ℕ, ∀ x, (f x).length ≤ q.eval x.length
  const_mem : ∀ b : Bool, (fun _ => b) ∈ langs
  not_mem : ∀ {L}, L ∈ langs → complLang L ∈ langs
  and_mem : ∀ {L₁ L₂}, L₁ ∈ langs → L₂ ∈ langs → (fun x => L₁ x && L₂ x) ∈ langs
  comp_lang : ∀ {L f}, L ∈ langs → f ∈ funs → (L ∘ f) ∈ langs
  id_fun : id ∈ funs
  const_fun : ∀ c : List Bool, (fun _ => c) ∈ funs
  comp_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (f ∘ g) ∈ funs
  fst_unpair_fun : (fun z => (unpairBits z).1) ∈ funs
  snd_unpair_fun : (fun z => (unpairBits z).2) ∈ funs
  pair_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (fun z => pairBits (f z) (g z)) ∈ funs
  append_fun : ∀ {f g}, f ∈ funs → g ∈ funs → (fun z => f z ++ g z) ∈ funs
  len_le_poly_mem : ∀ {f g} (p : Polynomial ℕ), f ∈ funs → g ∈ funs →
    (fun z => decide ((f z).length ≤ p.eval (g z).length)) ∈ langs
  bounded_threshold_mem :
    ∀ {P : List Bool → Bool} {g : List Bool → List Bool} (q thresh : Polynomial ℕ),
      P ∈ langs → g ∈ funs →
      (fun u => decide (thresh.eval (g u).length <
        (Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
          P (pairBits u (List.replicate i.1 false)) = true).card)) ∈ langs
  bitLoop_fun :
    ∀ {stepBit : List Bool → Bool} {g : List Bool → List Bool} (q : Polynomial ℕ),
      stepBit ∈ langs → g ∈ funs →
      (fun u => bitLoop stepBit (q.eval (g u).length) u) ∈ funs
  lautemannXorSlice_fun : ∀ p : Polynomial ℕ, lautemannXorSlice p ∈ funs
  decodeZ_fun : decodeZ ∈ funs
  klPrefixQuery_fun : ∀ p₁ p₂ : Polynomial ℕ, klPrefixQuery p₁ p₂ ∈ funs
  cvp_mem : ∀ (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n),
    cvpEval mPoly sPoly hm ∈ langs

/-- Consistency witness: the class of all languages and all polynomially length-bounded
functions satisfies every axiom of `PolyPredClass`. -/
def PolyPredClass.allPolyBounded : PolyPredClass where
  langs := Set.univ
  funs := { f | ∃ q : Polynomial ℕ, ∀ x, (f x).length ≤ q.eval x.length }
  fun_poly_bound hf := hf
  const_mem _ := trivial
  not_mem _ := trivial
  and_mem _ _ := trivial
  comp_lang _ _ := trivial
  id_fun := ⟨Polynomial.X, fun x => by simp⟩
  const_fun c := ⟨Polynomial.C c.length, fun _ => by simp⟩
  comp_fun := by
    rintro f g ⟨qf, hqf⟩ ⟨qg, hqg⟩
    refine ⟨qf.comp qg, fun x => ?_⟩
    rw [Polynomial.eval_comp]
    exact le_trans (hqf (g x)) (poly_eval_mono qf (hqg x))
  fst_unpair_fun := ⟨Polynomial.X, fun z => by simpa using unpairBits_fst_length_le z⟩
  snd_unpair_fun := ⟨Polynomial.X, fun z => by simpa using unpairBits_snd_length_le z⟩
  pair_fun := by
    rintro f g ⟨qf, hqf⟩ ⟨qg, hqg⟩
    refine ⟨Polynomial.C 2 * qf + Polynomial.C 2 + qg, fun z => ?_⟩
    have h1 := hqf z
    have h2 := hqg z
    simp only [pairBits_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  append_fun := by
    rintro f g ⟨qf, hqf⟩ ⟨qg, hqg⟩
    refine ⟨qf + qg, fun z => ?_⟩
    have h1 := hqf z
    have h2 := hqg z
    simp only [List.length_append, Polynomial.eval_add]
    omega
  len_le_poly_mem _ _ _ := trivial
  bounded_threshold_mem _ _ _ _ := trivial
  bitLoop_fun := by
    rintro stepBit g q _ ⟨qg, hqg⟩
    refine ⟨q.comp qg, fun u => ?_⟩
    rw [bitLoop_length, Polynomial.eval_comp]
    exact poly_eval_mono q (hqg u)
  lautemannXorSlice_fun p :=
    ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p, fun u => by
      simpa using lautemannXorSlice_length_le p u⟩
  decodeZ_fun := ⟨Polynomial.X, fun bs => by simpa using decodeZ_length_le bs⟩
  klPrefixQuery_fun p₁ p₂ := klPrefixQuery_length_poly_bound p₁ p₂
  cvp_mem _ _ _ := trivial

/-- Derived closure of `C.langs` under disjunction `||`. -/
theorem PolyPredClass.or_mem (C : PolyPredClass) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ C.langs) : (fun x => L₁ x || L₂ x) ∈ C.langs := by
  have h : (fun x => L₁ x || L₂ x) = complLang (fun x => complLang L₁ x && complLang L₂ x) := by
    funext x
    simp only [complLang]
    cases L₁ x <;> cases L₂ x <;> rfl
  rw [h]
  exact C.not_mem (C.and_mem (C.not_mem h₁) (C.not_mem h₂))

/-- Derived closure of `C.langs` under exact length equality `(f z).length = p(|g z|)`. -/
theorem PolyPredClass.len_eq_poly_mem (C : PolyPredClass) {f g : List Bool → List Bool}
    (p : Polynomial ℕ) (hf : f ∈ C.funs) (hg : g ∈ C.funs) :
    (fun z => decide ((f z).length = p.eval (g z).length)) ∈ C.langs := by
  have hLe : (fun z => decide ((f z).length ≤ p.eval (g z).length)) ∈ C.langs :=
    C.len_le_poly_mem p hf hg
  have hCons : (fun z => [false] ++ f z) ∈ C.funs := C.append_fun (C.const_fun [false]) hf
  have hGe : complLang (fun z => decide (([false] ++ f z).length ≤ p.eval (g z).length)) ∈
      C.langs := C.not_mem (C.len_le_poly_mem p hCons hg)
  have hEq : (fun z => decide ((f z).length = p.eval (g z).length)) =
      (fun z => decide ((f z).length ≤ p.eval (g z).length) &&
        complLang (fun z => decide (([false] ++ f z).length ≤ p.eval (g z).length)) z) := by
    funext z
    simp only [complLang_apply, List.length_append, List.length_singleton]
    by_cases h1 : (f z).length = p.eval (g z).length
    · simp [h1]
    · by_cases h2 : (f z).length ≤ p.eval (g z).length
      · have h3 : 1 + (f z).length ≤ p.eval (g z).length := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  rw [hEq]
  exact C.and_mem hLe hGe

/-- Derived closure of `C.langs` under polynomial-bounded existential quantification over `Fin`. -/
theorem PolyPredClass.bounded_exists_mem (C : PolyPredClass)
    {P : List Bool → Bool} {g : List Bool → List Bool} (q : Polynomial ℕ)
    (hP : P ∈ C.langs) (hg : g ∈ C.funs) :
    (fun u => decide (∃ i : Fin (q.eval (g u).length),
      P (pairBits u (List.replicate i.1 false)) = true)) ∈ C.langs := by
  have hT := C.bounded_threshold_mem q 0 hP hg
  have hEq :
      (fun u => decide (∃ i : Fin (q.eval (g u).length),
        P (pairBits u (List.replicate i.1 false)) = true)) =
      (fun u => decide ((0 : Polynomial ℕ).eval (g u).length <
        (Finset.univ.filter fun i : Fin (q.eval (g u).length) =>
          P (pairBits u (List.replicate i.1 false)) = true).card)) := by
    funext u
    simp [Finset.card_pos, Finset.filter_nonempty_iff]
  rw [hEq]
  exact hT

/-- Levels of the Polynomial Hierarchy relative to `C`:
`PHLevel C true k` is `Σ_k^p`, and `PHLevel C false k` is `Π_k^p`. -/
def PHLevel (C : PolyPredClass) : Bool → ℕ → Set (List Bool → Bool)
  | _, 0 => C.langs
  | true, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C false k,
          ∀ x : List Bool, L x = true ↔
            ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (pairBits x w) = true }
  | false, k + 1 =>
      { L | ∃ (p : Polynomial ℕ), ∃ R ∈ PHLevel C true k,
          ∀ x : List Bool, L x = true ↔
            ∀ w : List Bool, w.length ≤ p.eval x.length → R (pairBits x w) = true }

/-- The `k`-th existential level `Σ_k^p` of the Polynomial Hierarchy over `C`. -/
abbrev SigmaP (C : PolyPredClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C true k

/-- The `k`-th universal level `Π_k^p` of the Polynomial Hierarchy over `C`. -/
abbrev PiP (C : PolyPredClass) (k : ℕ) : Set (List Bool → Bool) := PHLevel C false k

/-- The Polynomial Hierarchy `PH = ⋃ k, Σ_k^p` over `C`. -/
def PH (C : PolyPredClass) : Set (List Bool → Bool) := ⋃ k : ℕ, SigmaP C k

theorem sigmaP_zero (C : PolyPredClass) : SigmaP C 0 = C.langs := rfl

theorem piP_zero (C : PolyPredClass) : PiP C 0 = C.langs := rfl

/-- Complement duality across all levels of the Polynomial Hierarchy:
`complLang L ∈ PHLevel C b k ↔ L ∈ PHLevel C (!b) k`. -/
theorem complLang_mem_phLevel_iff (C : PolyPredClass) (k : ℕ) :
    ∀ (b : Bool) (L : List Bool → Bool),
      complLang L ∈ PHLevel C b k ↔ L ∈ PHLevel C (!b) k := by
  induction k with
  | zero =>
    intro b L
    constructor
    · intro h
      have h' := C.not_mem h
      simpa [PHLevel] using h'
    · intro h
      exact C.not_mem h
  | succ k ih =>
    intro b L
    cases b with
    | true =>
      constructor
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih true R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff] at hx ⊢
        constructor
        · intro hLx w hw hRw
          exact (hx.mpr ⟨w, hw, hRw⟩) hLx
        · intro hall
          by_contra hLx
          obtain ⟨w, hw, hRw⟩ := hx.mp hLx
          exact hall w hw hRw
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih false R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · intro hLx
          by_contra hNo
          push Not at hNo
          exact hLx (hx.mpr hNo)
        · rintro ⟨w, hw, hRw⟩ hLx
          exact hRw ((hx.mp hLx) w hw)
    | false =>
      constructor
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih false R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff] at hx ⊢
        constructor
        · intro hLx
          by_contra hNo
          push Not at hNo
          exact (hx.mpr hNo) hLx
        · rintro ⟨w, hw, hRw⟩
          by_contra hLx
          exact hRw ((hx.mp hLx) w hw)
      · rintro ⟨p, R, hR, hSpec⟩
        refine ⟨p, complLang R, (ih true R).mpr hR, fun x => ?_⟩
        have hx := hSpec x
        simp only [complLang_apply, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · intro hLx w hw hRw
          exact hLx (hx.mpr ⟨w, hw, hRw⟩)
        · intro hall hLx
          obtain ⟨w, hw, hRw⟩ := hx.mp hLx
          exact hall w hw hRw

theorem complement_mem_piP_iff (C : PolyPredClass) (k : ℕ) (L : List Bool → Bool) :
    complLang L ∈ PiP C k ↔ L ∈ SigmaP C k :=
  complLang_mem_phLevel_iff C k false L

theorem complement_mem_sigmaP_iff (C : PolyPredClass) (k : ℕ) (L : List Bool → Bool) :
    complLang L ∈ SigmaP C k ↔ L ∈ PiP C k :=
  complLang_mem_phLevel_iff C k true L

/-- Every level `PHLevel C b k` is closed under `&&` and `||` with base languages in `C.langs`,
and under precomposition by polynomial-time functions `f ∈ C.funs`. -/
theorem phLevel_closure (C : PolyPredClass) (k : ℕ) :
    (∀ b {L₁ L₂}, L₁ ∈ C.langs → L₂ ∈ PHLevel C b k →
      (fun x => L₁ x && L₂ x) ∈ PHLevel C b k) ∧
    (∀ b {L₁ L₂}, L₁ ∈ C.langs → L₂ ∈ PHLevel C b k →
      (fun x => L₁ x || L₂ x) ∈ PHLevel C b k) ∧
    (∀ b {L f}, L ∈ PHLevel C b k → f ∈ C.funs → (L ∘ f) ∈ PHLevel C b k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro b L₁ L₂ h₁ h₂; exact C.and_mem h₁ h₂
    · intro b L₁ L₂ h₁ h₂; exact C.or_mem h₁ h₂
    · intro b L f hL hf; exact C.comp_lang hL hf
  | succ k ih =>
    rcases ih with ⟨ihAnd, ihOr, ihComp⟩
    have hAnd : ∀ b {L₁ L₂}, L₁ ∈ C.langs → L₂ ∈ PHLevel C b (k + 1) →
        (fun x => L₁ x && L₂ x) ∈ PHLevel C b (k + 1) := by
      intro b L₁ L₂ h₁ h₂
      cases b with
      | true =>
        rcases h₂ with ⟨p, R, hR, hSpec⟩
        refine ⟨p, fun u => L₁ (unpairBits u).1 && R u,
          ihAnd false (C.comp_lang h₁ C.fst_unpair_fun) hR, fun x => ?_⟩
        simp only [Bool.and_eq_true, unpairBits_pairBits, hSpec x]
        constructor
        · rintro ⟨h1x, w, hw, hRw⟩
          exact ⟨w, hw, h1x, hRw⟩
        · rintro ⟨w, hw, h1x, hRw⟩
          exact ⟨h1x, w, hw, hRw⟩
      | false =>
        rcases h₂ with ⟨p, R, hR, hSpec⟩
        refine ⟨p, fun u => L₁ (unpairBits u).1 && R u,
          ihAnd true (C.comp_lang h₁ C.fst_unpair_fun) hR, fun x => ?_⟩
        simp only [Bool.and_eq_true, unpairBits_pairBits, hSpec x]
        constructor
        · rintro ⟨h1x, hall⟩ w hw
          exact ⟨h1x, hall w hw⟩
        · intro hall
          have hNil := hall [] (by simp)
          exact ⟨hNil.1, fun w hw => (hall w hw).2⟩
    have hOr : ∀ b {L₁ L₂}, L₁ ∈ C.langs → L₂ ∈ PHLevel C b (k + 1) →
        (fun x => L₁ x || L₂ x) ∈ PHLevel C b (k + 1) := by
      intro b L₁ L₂ h₁ h₂
      have hCompl2 : complLang L₂ ∈ PHLevel C (!b) (k + 1) :=
        (complLang_mem_phLevel_iff C (k + 1) (!b) L₂).mpr (by simpa using h₂)
      have hAndCompl := hAnd (!b) (C.not_mem h₁) hCompl2
      have hEq : (fun x => L₁ x || L₂ x) =
          complLang (fun x => complLang L₁ x && complLang L₂ x) := by
        funext x
        simp only [complLang]
        cases L₁ x <;> cases L₂ x <;> rfl
      rw [hEq]
      exact (complLang_mem_phLevel_iff C (k + 1) b _).mpr hAndCompl
    have hComp : ∀ b {L f}, L ∈ PHLevel C b (k + 1) → f ∈ C.funs →
        (L ∘ f) ∈ PHLevel C b (k + 1) := by
      intro b L f hL hf
      obtain ⟨qf, hqf⟩ := C.fun_poly_bound hf
      cases b with
      | true =>
        rcases hL with ⟨p, R, hR, hSpec⟩
        let g : List Bool → List Bool := fun u => pairBits (f (unpairBits u).1) (unpairBits u).2
        have hg : g ∈ C.funs :=
          C.pair_fun (C.comp_fun hf C.fst_unpair_fun) C.snd_unpair_fun
        have hLenCheck : (fun u => decide ((unpairBits u).2.length ≤
            p.eval (f (unpairBits u).1).length)) ∈ C.langs :=
          C.len_le_poly_mem p C.snd_unpair_fun (C.comp_fun hf C.fst_unpair_fun)
        refine ⟨p.comp qf,
          fun u => decide ((unpairBits u).2.length ≤ p.eval (f (unpairBits u).1).length) &&
            R (g u),
          ihAnd false hLenCheck (ihComp false hR hg),
          fun x => ?_⟩
        simp only [Function.comp_apply, hSpec (f x), g, unpairBits_pairBits, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro ⟨w, hw, hRw⟩
          refine ⟨w, le_trans hw ?_, hw, hRw⟩
          rw [Polynomial.eval_comp]
          exact poly_eval_mono p (hqf x)
        · rintro ⟨w, _, hw, hRw⟩
          exact ⟨w, hw, hRw⟩
      | false =>
        rcases hL with ⟨p, R, hR, hSpec⟩
        let g : List Bool → List Bool := fun u => pairBits (f (unpairBits u).1) (unpairBits u).2
        have hg : g ∈ C.funs :=
          C.pair_fun (C.comp_fun hf C.fst_unpair_fun) C.snd_unpair_fun
        have hLenCheck : complLang (fun u => decide ((unpairBits u).2.length ≤
            p.eval (f (unpairBits u).1).length)) ∈ C.langs :=
          C.not_mem (C.len_le_poly_mem p C.snd_unpair_fun (C.comp_fun hf C.fst_unpair_fun))
        refine ⟨p.comp qf,
          fun u => complLang (fun u => decide ((unpairBits u).2.length ≤
            p.eval (f (unpairBits u).1).length)) u || R (g u),
          ihOr true hLenCheck (ihComp true hR hg),
          fun x => ?_⟩
        simp only [Function.comp_apply, hSpec (f x), g, unpairBits_pairBits, complLang_apply,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro hall w _
          by_cases hw : w.length ≤ p.eval (f x).length
          · exact Or.inr (hall w hw)
          · exact Or.inl hw
        · intro hall w hw
          have hw' : w.length ≤ (p.comp qf).eval x.length := by
            rw [Polynomial.eval_comp]
            exact le_trans hw (poly_eval_mono p (hqf x))
          rcases hall w hw' with hNot | hRtrue
          · exact False.elim (hNot hw)
          · exact hRtrue
    exact ⟨hAnd, hOr, hComp⟩

theorem phLevel_and_mem (C : PolyPredClass) (b : Bool) (k : ℕ) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ PHLevel C b k) :
    (fun x => L₁ x && L₂ x) ∈ PHLevel C b k :=
  (phLevel_closure C k).1 b h₁ h₂

theorem phLevel_or_mem (C : PolyPredClass) (b : Bool) (k : ℕ) {L₁ L₂ : List Bool → Bool}
    (h₁ : L₁ ∈ C.langs) (h₂ : L₂ ∈ PHLevel C b k) :
    (fun x => L₁ x || L₂ x) ∈ PHLevel C b k :=
  (phLevel_closure C k).2.1 b h₁ h₂

theorem phLevel_comp_fun (C : PolyPredClass) (b : Bool) (k : ℕ) {L : List Bool → Bool}
    {f : List Bool → List Bool} (hL : L ∈ PHLevel C b k) (hf : f ∈ C.funs) :
    (L ∘ f) ∈ PHLevel C b k :=
  (phLevel_closure C k).2.2 b hL hf

/-- `Π_k^p ⊆ Σ_{k+1}^p` via a dummy existential quantifier of length `0`. -/
theorem piP_subset_sigmaP_succ (C : PolyPredClass) (k : ℕ) :
    PiP C k ⊆ SigmaP C (k + 1) := by
  intro L hL
  refine ⟨0, fun u => L (unpairBits u).1, phLevel_comp_fun C false k hL C.fst_unpair_fun,
    fun x => ?_⟩
  simp only [unpairBits_pairBits, Polynomial.eval_zero, Nat.le_zero, List.length_eq_zero_iff]
  constructor
  · intro hLx; exact ⟨[], rfl, hLx⟩
  · rintro ⟨_, _, hLx⟩; exact hLx

/-- `Σ_k^p ⊆ Π_{k+1}^p` via a dummy universal quantifier of length `0`. -/
theorem sigmaP_subset_piP_succ (C : PolyPredClass) (k : ℕ) :
    SigmaP C k ⊆ PiP C (k + 1) := by
  intro L hL
  refine ⟨0, fun u => L (unpairBits u).1, phLevel_comp_fun C true k hL C.fst_unpair_fun,
    fun x => ?_⟩
  simp only [unpairBits_pairBits, Polynomial.eval_zero, Nat.le_zero, List.length_eq_zero_iff]
  constructor
  · intro hLx _ _; exact hLx
  · intro hall; exact hall [] rfl

/-- Monotonicity of the Polynomial Hierarchy: `Σ_k^p ⊆ Σ_{k+1}^p` and `Π_k^p ⊆ Π_{k+1}^p`. -/
theorem phLevel_subset_succ (C : PolyPredClass) (k : ℕ) :
    SigmaP C k ⊆ SigmaP C (k + 1) ∧ PiP C k ⊆ PiP C (k + 1) := by
  induction k with
  | zero =>
    exact ⟨piP_subset_sigmaP_succ C 0, sigmaP_subset_piP_succ C 0⟩
  | succ k ih =>
    constructor
    · rintro L ⟨p, R, hR, hSpec⟩
      exact ⟨p, R, ih.2 hR, hSpec⟩
    · rintro L ⟨p, R, hR, hSpec⟩
      exact ⟨p, R, ih.1 hR, hSpec⟩

theorem sigmaP_subset_sigmaP_succ (C : PolyPredClass) (k : ℕ) :
    SigmaP C k ⊆ SigmaP C (k + 1) := (phLevel_subset_succ C k).1

theorem piP_subset_piP_succ (C : PolyPredClass) (k : ℕ) :
    PiP C k ⊆ PiP C (k + 1) := (phLevel_subset_succ C k).2

theorem sigmaP_subset_ph (C : PolyPredClass) (k : ℕ) : SigmaP C k ⊆ PH C :=
  Set.subset_iUnion (SigmaP C) k

theorem piP_subset_ph (C : PolyPredClass) (k : ℕ) : PiP C k ⊆ PH C :=
  Set.Subset.trans (piP_subset_sigmaP_succ C k) (sigmaP_subset_ph C (k + 1))

theorem ph_eq_union_piP (C : PolyPredClass) : PH C = ⋃ k : ℕ, PiP C k := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun k => ?_
    exact Set.Subset.trans (sigmaP_subset_piP_succ C k) (Set.subset_iUnion (PiP C) (k + 1))
  · refine Set.iUnion_subset fun k => ?_
    exact piP_subset_ph C k

/-- **Quantifier Merging (`∃ ∃` Collapse):**
If `k ≥ 1` and `PiP C k ⊆ SigmaP C k`, then `SigmaP C (k + 1) ⊆ SigmaP C k`. -/
theorem sigmaP_succ_subset_of_piP_subset_sigmaP (C : PolyPredClass) {k : ℕ} (hk : 1 ≤ k)
    (hCol : PiP C k ⊆ SigmaP C k) : SigmaP C (k + 1) ⊆ SigmaP C k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rintro L ⟨p₁, R, hRPi, hSpecL⟩
  have hRSig : R ∈ SigmaP C (k' + 1) := hCol hRPi
  rcases hRSig with ⟨p₂, S, hSPi, hSpecR⟩
  let q₂ : Polynomial ℕ := p₂.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁)
  let p₃ : Polynomial ℕ := Polynomial.C 2 * p₁ + Polynomial.C 2 + q₂
  let fX : List Bool → List Bool := fun u => (unpairBits u).1
  let fW : List Bool → List Bool := fun u => (unpairBits u).2
  let fW₁ : List Bool → List Bool := fun u => (unpairBits (unpairBits u).2).1
  let fW₂ : List Bool → List Bool := fun u => (unpairBits (unpairBits u).2).2
  have hfX : fX ∈ C.funs := C.fst_unpair_fun
  have hfW : fW ∈ C.funs := C.snd_unpair_fun
  have hfW₁ : fW₁ ∈ C.funs := C.comp_fun C.fst_unpair_fun hfW
  have hfW₂ : fW₂ ∈ C.funs := C.comp_fun C.snd_unpair_fun hfW
  have hPairXW₁ : (fun u => pairBits (fX u) (fW₁ u)) ∈ C.funs := C.pair_fun hfX hfW₁
  let reassoc : List Bool → List Bool := fun u => pairBits (pairBits (fX u) (fW₁ u)) (fW₂ u)
  have hReassoc : reassoc ∈ C.funs := C.pair_fun hPairXW₁ hfW₂
  have hCheck1 : (fun u => decide ((fW₁ u).length ≤ p₁.eval (fX u).length)) ∈ C.langs :=
    C.len_le_poly_mem p₁ hfW₁ hfX
  have hCheck2 : (fun u => decide ((fW₂ u).length ≤
      p₂.eval (pairBits (fX u) (fW₁ u)).length)) ∈ C.langs :=
    C.len_le_poly_mem p₂ hfW₂ hPairXW₁
  have hS' : (fun u =>
      decide ((fW₁ u).length ≤ p₁.eval (fX u).length) &&
      (decide ((fW₂ u).length ≤ p₂.eval (pairBits (fX u) (fW₁ u)).length) &&
       S (reassoc u))) ∈ PiP C k' :=
    phLevel_and_mem C false k' hCheck1
      (phLevel_and_mem C false k' hCheck2 (phLevel_comp_fun C false k' hSPi hReassoc))
  refine ⟨p₃, _, hS', fun x => ?_⟩
  rw [hSpecL x]
  simp only [fX, fW₁, fW₂, reassoc, unpairBits_pairBits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w₁, hw₁, hRxw₁⟩
    obtain ⟨w₂, hw₂, hSxw⟩ := (hSpecR (pairBits x w₁)).mp hRxw₁
    refine ⟨pairBits w₁ w₂, ?_, by simp [hw₁, hw₂, hSxw]⟩
    have hPairLen : (pairBits x w₁).length ≤ 2 * x.length + 2 + p₁.eval x.length := by
      rw [pairBits_length]; omega
    have hw₂q : w₂.length ≤ q₂.eval x.length := by
      refine le_trans hw₂ ?_
      dsimp only [q₂]
      rw [Polynomial.eval_comp]
      have hEval : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁).eval x.length =
          2 * x.length + 2 + p₁.eval x.length := by
        simp [Polynomial.eval_add, Polynomial.eval_mul]
      rw [hEval]
      exact poly_eval_mono p₂ hPairLen
    rw [pairBits_length]
    simp only [p₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  · rintro ⟨w, _, hw₁, hw₂, hSw⟩
    exact ⟨(unpairBits w).1, hw₁, (hSpecR _).mpr ⟨(unpairBits w).2, hw₂, hSw⟩⟩

/-- **Upward Collapse Theorem (from `PiP C k ⊆ SigmaP C k`):**
For any `k ≥ 1`, if `Π_k^p ⊆ Σ_k^p`, then `Σ_k^p = Π_k^p`, every higher level `j ≥ k` collapses
to `Σ_k^p` (`Σ_j^p = Σ_k^p ∧ Π_j^p = Σ_k^p`), and the entire Polynomial Hierarchy collapses:
`PH C = SigmaP C k`. -/
theorem ph_collapse_of_piP_subset_sigmaP (C : PolyPredClass) {k : ℕ} (hk : 1 ≤ k)
    (hCol : PiP C k ⊆ SigmaP C k) :
    (∀ j ≥ k, SigmaP C j = SigmaP C k ∧ PiP C j = SigmaP C k) ∧ PH C = SigmaP C k := by
  have hEqBase : SigmaP C k = PiP C k := by
    apply Set.Subset.antisymm
    · intro L hL
      have hCompl : complLang L ∈ PiP C k := (complement_mem_piP_iff C k L).mpr hL
      have hComplSig : complLang L ∈ SigmaP C k := hCol hCompl
      exact (complement_mem_sigmaP_iff C k L).mp hComplSig
    · exact hCol
  have hStep : ∀ m : ℕ, SigmaP C (k + m) = SigmaP C k ∧ PiP C (k + m) = SigmaP C k := by
    intro m
    induction m with
    | zero => exact ⟨rfl, hEqBase.symm⟩
    | succ m ih =>
      have hColM : PiP C (k + m) ⊆ SigmaP C (k + m) := by
        rw [ih.1, ih.2]
      have hSigSub : SigmaP C (k + m + 1) ⊆ SigmaP C (k + m) :=
        sigmaP_succ_subset_of_piP_subset_sigmaP C (by omega) hColM
      have hSigEq : SigmaP C (k + (m + 1)) = SigmaP C k := by
        rw [← Nat.add_assoc]
        exact (Set.Subset.antisymm hSigSub (sigmaP_subset_sigmaP_succ C (k + m))).trans ih.1
      have hPiEq : PiP C (k + (m + 1)) = SigmaP C k := by
        apply Set.Subset.antisymm
        · intro L hL
          have hCL : complLang L ∈ SigmaP C (k + (m + 1)) :=
            (complement_mem_sigmaP_iff C (k + (m + 1)) L).mpr hL
          rw [hSigEq] at hCL
          have hLPi : L ∈ PiP C k := (complement_mem_sigmaP_iff C k L).mp hCL
          exact hCol hLPi
        · rw [← ih.2]
          exact piP_subset_piP_succ C (k + m)
      exact ⟨hSigEq, hPiEq⟩
  have hAll : ∀ j ≥ k, SigmaP C j = SigmaP C k ∧ PiP C j = SigmaP C k := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hStep m
  refine ⟨hAll, ?_⟩
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun j => ?_
    by_cases hj : k ≤ j
    · rw [(hAll j hj).1]
    · have hle : j ≤ k := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]
      clear hle hj hd
      induction d with
      | zero => simp
      | succ d ihd =>
        exact Set.Subset.trans ihd (sigmaP_subset_sigmaP_succ C (j + d))
  · exact sigmaP_subset_ph C k

/-- **Upward Collapse Theorem (`Σ_k^p = Π_k^p → PH = Σ_k^p`):**
For any `k ≥ 1`, if `SigmaP C k = PiP C k`, then every level `j ≥ k` equals `SigmaP C k`
and `PH C = SigmaP C k`. -/
theorem ph_collapse_of_sigma_eq_pi (C : PolyPredClass) {k : ℕ} (hk : 1 ≤ k)
    (hEq : SigmaP C k = PiP C k) :
    (∀ j ≥ k, SigmaP C j = SigmaP C k ∧ PiP C j = SigmaP C k) ∧ PH C = SigmaP C k :=
  ph_collapse_of_piP_subset_sigmaP C hk (by rw [hEq])

/-!
## Section 4: `BPP` and the Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ`)
-/

/-- Abstract `BPP` over an arbitrary `C : PolyPredClass`:
`L ∈ BPP_in C` iff there exist a polynomial `p` and a bitstring verifier `R ∈ C.langs` such that
for every input `x`, on at least `2/3` of all random strings `r : Fin (p.eval x.length) → Bool`,
`R (pairBits x (List.ofFn r)) = L x`. Note that unlike `ComplexityTheory.BPP` (whose verifier
takes a pair), `BPP_in C` takes a paired bitstring; recovering the standard `BPP` class requires
instantiating `C` with a concrete polynomial-time class and bridging the two verifier forms. -/
def BPP_in (C : PolyPredClass) : Set (List Bool → Bool) :=
  { L | ∃ (p : Polynomial ℕ), ∃ R ∈ C.langs,
      ∀ x : List Bool,
        2 * 2 ^ p.eval x.length ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (pairBits x (List.ofFn r)) = L x).card }

/-- Equivalence with the exact rational `(2 : ℚ) / 3` probability threshold matching
`FormalConjecturesForMathlib.Computability.Complexity.BPP`. -/
theorem mem_bpp_in_iff_rat (C : PolyPredClass) (L : List Bool → Bool) :
    L ∈ BPP_in C ↔
      ∃ (p : Polynomial ℕ), ∃ R ∈ C.langs,
        ∀ x : List Bool,
          (2 : ℚ) / 3 ≤
            ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (pairBits x (List.ofFn r)) = L x).card : ℚ) / (2 : ℚ) ^ p.eval x.length := by
  constructor
  · rintro ⟨p, R, hR, hBound⟩
    refine ⟨p, R, hR, fun x => ?_⟩
    have hPos : (0 : ℚ) < (2 : ℚ) ^ p.eval x.length := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hPos]
    have hNat := hBound x
    have hCast : ((2 * 2 ^ p.eval x.length : ℕ) : ℚ) ≤
        ((3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (pairBits x (List.ofFn r)) = L x).card : ℕ) : ℚ) := by
      exact_mod_cast hNat
    push_cast at hCast
    linarith
  · rintro ⟨p, R, hR, hBound⟩
    refine ⟨p, R, hR, fun x => ?_⟩
    have hPos : (0 : ℚ) < (2 : ℚ) ^ p.eval x.length := by positivity
    have hQ := hBound x
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hPos] at hQ
    have hCast : ((2 * 2 ^ p.eval x.length : ℕ) : ℚ) ≤
        ((3 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (pairBits x (List.ofFn r)) = L x).card : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hCast

/-- `BPP_in C` is closed under complement. -/
theorem bpp_in_closed_compl (C : PolyPredClass) {L : List Bool → Bool} (hL : L ∈ BPP_in C) :
    complLang L ∈ BPP_in C := by
  rcases hL with ⟨p, R, hR, hBound⟩
  refine ⟨p, complLang R, C.not_mem hR, fun x => ?_⟩
  have hEq :
      (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        complLang R (pairBits x (List.ofFn r)) = complLang L x) =
      (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        R (pairBits x (List.ofFn r)) = L x) := by
    ext r
    simp [complLang]
  rw [hEq]
  exact hBound x

/-- Decode a flat bitstring into `k` shifts of length `m` each, padding missing entries with `false`. -/
def listToShifts (k m : ℕ) (l : List Bool) : Fin k → Fin m → Bool :=
  fun i pos => l.getD (i.1 * m + pos.1) false

/-- Encode `k` shifts of length `m` each into a flat bitstring of length `k * m`. -/
def shiftsToList {k m : ℕ} (s : Fin k → Fin m → Bool) : List Bool :=
  (List.ofFn fun i : Fin k => List.ofFn (s i)).flatten

theorem shiftsToList_length {k m : ℕ} (s : Fin k → Fin m → Bool) :
    (shiftsToList s).length = k * m :=
  length_flatten_ofFn_const (fun i : Fin k => List.ofFn (s i)) (fun _ => List.length_ofFn)

theorem listToShifts_shiftsToList {k m : ℕ} (s : Fin k → Fin m → Bool) :
    listToShifts k m (shiftsToList s) = s := by
  funext i pos
  dsimp only [listToShifts, shiftsToList]
  have hSlice :
      (((List.ofFn fun j : Fin k => List.ofFn (s j)).flatten ++ []).drop (i.1 * m)).take m =
      List.ofFn (s i) :=
    drop_take_flatten_ofFn (fun j : Fin k => List.ofFn (s j)) (fun _ => List.length_ofFn) [] i
  simp only [List.append_nil] at hSlice
  have hGetD : ∀ (l : List Bool) (a b : ℕ), b < m →
      l.getD (a + b) false = ((l.drop a).take m).getD b false := by
    intro l a b hb
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb, List.getElem?_drop]
  rw [hGetD _ (i.1 * m) pos.1 pos.2, hSlice]
  simp [List.getD_eq_getElem?_getD]

/-- Polynomial versions of `lautemannK`, `lautemannT`, `lautemannM` applied to `p`. -/
noncomputable def lautemannKPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 18 * p + Polynomial.C 6

noncomputable def lautemannTPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 8 * lautemannKPoly p

noncomputable def lautemannMPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C 2 * lautemannTPoly p + Polynomial.C 1) * p

theorem lautemannKPoly_eval (p : Polynomial ℕ) (n : ℕ) :
    (lautemannKPoly p).eval n = lautemannK (p.eval n) := by
  simp [lautemannKPoly, lautemannK]

theorem lautemannTPoly_eval (p : Polynomial ℕ) (n : ℕ) :
    (lautemannTPoly p).eval n = lautemannT (p.eval n) := by
  simp [lautemannTPoly, lautemannT, lautemannKPoly_eval]

theorem lautemannMPoly_eval (p : Polynomial ℕ) (n : ℕ) :
    (lautemannMPoly p).eval n = lautemannM (p.eval n) := by
  simp [lautemannMPoly, lautemannM, lautemannTPoly_eval]

private lemma exists_fin_congr {a b : ℕ} (h : a = b) (P : ℕ → Prop) :
    (∃ i : Fin a, P i.1) ↔ (∃ i : Fin b, P i.1) := by
  subst h; rfl

private lemma card_filter_fin_congr {a b : ℕ} (h : a = b) (P : ℕ → Bool) :
    (Finset.univ.filter fun i : Fin a => P i.1 = true).card =
      (Finset.univ.filter fun i : Fin b => P i.1 = true).card := by
  subst h; rfl

/-- **Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ₂ᵖ`):**
Every language in `BPP_in C` lies in `SigmaP C 2`. -/
theorem sipser_gacs_lautemann_sigma2 (C : PolyPredClass) :
    BPP_in C ⊆ SigmaP C 2 := by
  rintro L ⟨p, R, hR, hBound⟩
  let kP := lautemannKPoly p
  let tP := lautemannTPoly p
  let mP := lautemannMPoly p
  let twoTP1 := Polynomial.C 2 * tP + Polynomial.C 1
  -- Base predicate on `pairBits (pairBits (pairBits (pairBits x shifts) rand) idxI) idxJ`:
  let P_inner : List Bool → Bool := R ∘ lautemannXorSlice p
  have hP_inner : P_inner ∈ C.langs := C.comp_lang hR (C.lautemannXorSlice_fun p)
  -- Extract `x` from `u3 = pairBits (pairBits (pairBits x shifts) rand) idxI`:
  let getX3 : List Bool → List Bool := fun u => (unpairBits (unpairBits (unpairBits u).1).1).1
  have hGetX3 : getX3 ∈ C.funs :=
    C.comp_fun C.fst_unpair_fun (C.comp_fun C.fst_unpair_fun C.fst_unpair_fun)
  -- Majority over `j < 2 * t + 1` with threshold `t`:
  let P_maj : List Bool → Bool := fun u =>
    decide (tP.eval (getX3 u).length <
      (Finset.univ.filter fun j : Fin (twoTP1.eval (getX3 u).length) =>
        P_inner (pairBits u (List.replicate j.1 false)) = true).card)
  have hP_maj : P_maj ∈ C.langs := C.bounded_threshold_mem twoTP1 tP hP_inner hGetX3
  -- Extract `x` from `u2 = pairBits (pairBits x shifts) rand`:
  let getX2 : List Bool → List Bool := fun u => (unpairBits (unpairBits u).1).1
  have hGetX2 : getX2 ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  -- Disjunction over `i < k`:
  let V : List Bool → Bool := fun u =>
    decide (∃ i : Fin (kP.eval (getX2 u).length),
      P_maj (pairBits u (List.replicate i.1 false)) = true)
  have hV : V ∈ C.langs := C.bounded_exists_mem kP hP_maj hGetX2
  -- Form the `Π₁` language `U` on `z` (representing `pairBits x shifts`):
  let U : List Bool → Bool := fun z =>
    decide (∀ randVec : Fin (mP.eval (unpairBits z).1.length) → Bool,
      V (pairBits z (List.ofFn randVec)) = true)
  -- Express `V (pairBits z rand)` cleanly in terms of `x = (unpairBits z).1`, `shifts = (unpairBits z).2`:
  have hVUnfold : ∀ (z rand : List Bool),
      V (pairBits z rand) = true ↔
        let x := (unpairBits z).1
        let shifts := (unpairBits z).2
        ∃ i : Fin (lautemannK (p.eval x.length)),
          lautemannT (p.eval x.length) <
            (Finset.univ.filter fun j : Fin (2 * lautemannT (p.eval x.length) + 1) =>
              R (pairBits x (List.ofFn fun a : Fin (p.eval x.length) =>
                xor (rand.getD (j.1 * p.eval x.length + a.1) false)
                    (shifts.getD (i.1 * lautemannM (p.eval x.length) +
                      j.1 * p.eval x.length + a.1) false))) = true).card := by
    intro z rand
    dsimp only [V, P_maj, P_inner, getX2, getX3, Function.comp_apply, lautemannXorSlice]
    simp only [unpairBits_pairBits, decide_eq_true_eq, List.length_replicate, Fin.val_cast]
    let x := (unpairBits z).1
    let shifts := (unpairBits z).2
    have hkEq : kP.eval (unpairBits (unpairBits (pairBits z rand)).1).1.length =
        lautemannK (p.eval x.length) := by
      simpa [x] using lautemannKPoly_eval p x.length
    have htEq : tP.eval x.length = lautemannT (p.eval x.length) := lautemannTPoly_eval p x.length
    rw [htEq]
    refine (exists_fin_congr hkEq (fun iNat =>
      lautemannT (p.eval x.length) <
        (Finset.univ.filter fun j : Fin (twoTP1.eval
            (unpairBits (unpairBits (unpairBits (pairBits (pairBits z rand)
              (List.replicate iNat false))).1).1).1.length) =>
          R (pairBits x (List.ofFn fun a : Fin (p.eval x.length) =>
            xor (rand.getD (j.1 * p.eval x.length + a.1) false)
                (shifts.getD (iNat * lautemannM (p.eval x.length) +
                  j.1 * p.eval x.length + a.1) false))) = true).card)).trans ?_
    refine exists_congr fun i => ?_
    have h2tEq : twoTP1.eval (unpairBits (unpairBits (unpairBits
        (pairBits (pairBits z rand) (List.replicate i.1 false))).1).1).1.length =
        2 * lautemannT (p.eval x.length) + 1 := by
      simp [x, twoTP1, tP, lautemannTPoly_eval]
    rw [card_filter_fin_congr h2tEq (fun jNat =>
      R (pairBits x (List.ofFn fun a : Fin (p.eval x.length) =>
        xor (rand.getD (jNat * p.eval x.length + a.1) false)
            (shifts.getD (i.1 * lautemannM (p.eval x.length) +
              jNat * p.eval x.length + a.1) false))))]
  -- Verify `V (pairBits (pairBits x shifts) rand)` matches `∃ i, majFlat ...`:
  have hVSpec : ∀ (x shifts rand : List Bool),
      V (pairBits (pairBits x shifts) rand) = true ↔
        ∃ i : Fin (lautemannK (p.eval x.length)),
          majFlat (fun v : Fin (p.eval x.length) → Bool => R (pairBits x (List.ofFn v)))
            (lautemannT (p.eval x.length))
            (vecXor (listToVec (lautemannM (p.eval x.length)) rand)
              (listToShifts (lautemannK (p.eval x.length)) (lautemannM (p.eval x.length)) shifts i)) =
          true := by
    intro x shifts rand
    rw [hVUnfold]
    simp only [unpairBits_pairBits, majFlat, decide_eq_true_eq, Fin.val_cast]
    have hK : lautemannK (p.eval (unpairBits (pairBits x shifts)).1.length) =
        lautemannK (p.eval x.length) := by simp
    have h2T : 2 * lautemannT (p.eval (unpairBits (pairBits x shifts)).1.length) + 1 =
        2 * lautemannT (p.eval x.length) + 1 := by simp
    refine (exists_fin_congr hK (fun iNat =>
      lautemannT (p.eval x.length) <
        (Finset.univ.filter fun j : Fin (2 * lautemannT
            (p.eval (unpairBits (pairBits x shifts)).1.length) + 1) =>
          R (pairBits x (List.ofFn fun a : Fin (p.eval x.length) =>
            xor (rand.getD (j.1 * p.eval x.length + a.1) false)
                (shifts.getD (iNat * lautemannM (p.eval x.length) +
                  j.1 * p.eval x.length + a.1) false))) = true).card)).trans ?_
    refine exists_congr fun i => ?_
    rw [card_filter_fin_congr h2T (fun jNat =>
      R (pairBits x (List.ofFn fun a : Fin (p.eval x.length) =>
        xor (rand.getD (jNat * p.eval x.length + a.1) false)
            (shifts.getD (i.1 * lautemannM (p.eval x.length) +
              jNat * p.eval x.length + a.1) false))))]
    refine iff_of_eq (congrArg (lautemannT (p.eval x.length) < ·) (congrArg Finset.card ?_))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [flattenBlocksEquiv, Equiv.coe_fn_symm_mk, vecXor_apply, listToVec, listToShifts]
    refine iff_of_eq (congrArg (· = true) (congrArg R (congrArg (pairBits x) ?_)))
    apply List.ext_getElem
    · simp
    · intro a ha₁ ha₂
      simp only [List.getElem_ofFn]
      rw [Nat.add_assoc]
  -- Show `U ∈ PiP C 1`:
  have hU_Pi1 : U ∈ PiP C 1 := by
    refine ⟨mP, V, hV, fun z => ?_⟩
    have hVOnlyVec : ∀ (rand : List Bool),
        V (pairBits z rand) = true ↔
          V (pairBits z (List.ofFn (listToVec (mP.eval (unpairBits z).1.length) rand))) = true := by
      intro rand
      rw [hVUnfold z rand, hVUnfold z]
      refine exists_congr fun i => ?_
      refine iff_of_eq (congrArg (lautemannT (p.eval (unpairBits z).1.length) < ·)
        (congrArg Finset.card ?_))
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine iff_of_eq (congrArg (· = true) (congrArg R (congrArg (pairBits (unpairBits z).1) ?_)))
      apply List.ext_getElem
      · simp
      · intro a ha₁ ha₂
        simp only [List.getElem_ofFn]
        have hLt : j.1 * p.eval (unpairBits z).1.length + a <
            mP.eval (unpairBits z).1.length := by
          rw [lautemannMPoly_eval]
          have hj : j.1 + 1 ≤ 2 * lautemannT (p.eval (unpairBits z).1.length) + 1 := j.2
          have ha : a < p.eval (unpairBits z).1.length := by simpa using ha₁
          calc j.1 * p.eval (unpairBits z).1.length + a
              < j.1 * p.eval (unpairBits z).1.length + p.eval (unpairBits z).1.length :=
                Nat.add_lt_add_left ha _
            _ = (j.1 + 1) * p.eval (unpairBits z).1.length := by ring
            _ ≤ (2 * lautemannT (p.eval (unpairBits z).1.length) + 1) *
                p.eval (unpairBits z).1.length := Nat.mul_le_mul_right _ hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hLt,
          Option.getD_some, listToVec]
    simp only [U, decide_eq_true_eq]
    constructor
    · intro hall rand _
      exact (hVOnlyVec rand).mpr (hall (listToVec (mP.eval (unpairBits z).1.length) rand))
    · intro hall randVec
      have hLen : (List.ofFn randVec).length ≤ mP.eval (unpairBits z).1.length := by
        simp
      have hBoundZ : (List.ofFn randVec).length ≤ mP.eval z.length :=
        le_trans hLen (poly_eval_mono mP (unpairBits_fst_length_le z))
      exact hall (List.ofFn randVec) hBoundZ
  -- Now show `L ∈ SigmaP C 2` using `U ∈ PiP C 1` and `amplified_lautemann_dichotomy`!
  refine ⟨kP * mP, U, hU_Pi1, fun x => ?_⟩
  have hDich := amplified_lautemann_dichotomy
    (fun v : Fin (p.eval x.length) → Bool => R (pairBits x (List.ofFn v)))
    (L x) (hBound x)
  rw [hDich]
  have hmEq : mP.eval x.length = lautemannM (p.eval x.length) := lautemannMPoly_eval p x.length
  have hkEq : kP.eval x.length = lautemannK (p.eval x.length) := lautemannKPoly_eval p x.length
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨shiftsToList s, ?_, ?_⟩
    · rw [shiftsToList_length, Polynomial.eval_mul, hkEq, hmEq]
    · simp only [U, decide_eq_true_eq]
      intro randVec
      rw [hVSpec, listToShifts_shiftsToList]
      exact hs (listToVec (lautemannM (p.eval x.length)) (List.ofFn randVec))
  · rintro ⟨shifts, _, hUtrue⟩
    simp only [U, decide_eq_true_eq] at hUtrue
    refine ⟨listToShifts (lautemannK (p.eval x.length)) (lautemannM (p.eval x.length)) shifts,
      fun u => ?_⟩
    have hmEq' : mP.eval (unpairBits (pairBits x shifts)).1.length =
        lautemannM (p.eval x.length) := by
      simpa using hmEq
    let randVec : Fin (mP.eval (unpairBits (pairBits x shifts)).1.length) → Bool :=
      fun pos => u ⟨pos.1, by omega⟩
    have hRand := hUtrue randVec
    rw [hVSpec] at hRand
    have hCast : listToVec (lautemannM (p.eval x.length)) (List.ofFn randVec) = u := by
      funext pos
      simp only [listToVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, randVec,
        unpairBits_pairBits]
      have hlt : pos.1 < mP.eval x.length := by omega
      simp [hlt]
    rw [hCast] at hRand
    exact hRand

/-- **Abstract Sipser–Gács–Lautemann Theorem (`BPP_in C ⊆ SigmaP C 2 ∩ PiP C 2`):**
For any `C : PolyPredClass`, every language in `BPP_in C` belongs to both `SigmaP C 2` and
`PiP C 2`. Recovering the standard concrete inclusion `BPP ⊆ Σ₂ᵖ ∩ Π₂ᵖ` still requires a
polynomial-time `PolyPredClass` instance and a bridge from `ComplexityTheory.BPP` (whose verifier
takes a pair) to the bitstring verifier used in `BPP_in`. -/
theorem sipser_gacs_lautemann (C : PolyPredClass) :
    BPP_in C ⊆ SigmaP C 2 ∩ PiP C 2 := by
  intro L hL
  refine ⟨sipser_gacs_lautemann_sigma2 C hL, ?_⟩
  exact (complement_mem_sigmaP_iff C 2 L).mp (sipser_gacs_lautemann_sigma2 C (bpp_in_closed_compl C hL))

/-!
## Section 5: Concrete CNF SAT, Non-Uniform Self-Reducibility, and the Karp–Lipton Theorem (1980)
-/

/-- A CNF formula on `v` Boolean variables and `c` clauses, represented by positive and negative
literal incidence flags `pos j i` and `neg j i`. -/
structure SATFormula (v c : ℕ) where
  pos : Fin c → Fin v → Bool
  neg : Fin c → Fin v → Bool
  deriving DecidableEq

/-- Evaluate a single CNF clause on assignment `a : Fin v → Bool`. -/
def evalClause {v : ℕ} (pos neg : Fin v → Bool) (a : Fin v → Bool) : Bool :=
  decide (∃ i : Fin v, (pos i = true ∧ a i = true) ∨ (neg i = true ∧ a i = false))

/-- Evaluate a CNF formula on assignment `a : Fin v → Bool`. -/
def evalCNF {v c : ℕ} (φ : SATFormula v c) (a : Fin v → Bool) : Bool :=
  decide (∀ j : Fin c, evalClause (φ.pos j) (φ.neg j) a = true)

/-- Decidable satisfiability predicate for `SATFormula v c`. -/
def isSat {v c : ℕ} (φ : SATFormula v c) : Bool :=
  decide (∃ a : Fin v → Bool, evalCNF φ a = true)

/-- Bijective bitvector encoding of `SATFormula v c` into `2 * c * v` bits. -/
def encodeFormulaVec {v c : ℕ} (φ : SATFormula v c) : Fin (2 * c * v) → Bool :=
  fun idx =>
    if hv : 0 < v then
      let p := idx.1 / 2
      have hp : p < c * v := by
        have h := idx.2
        have hAssoc : 2 * c * v = 2 * (c * v) := by ring
        omega
      let j : Fin c := ⟨p / v, Nat.div_lt_of_lt_mul (by linarith [hp, mul_comm c v])⟩
      let i : Fin v := ⟨p % v, Nat.mod_lt p hv⟩
      if idx.1 % 2 = 0 then φ.pos j i else φ.neg j i
    else
      False.elim (by have := idx.2; simp [Nat.eq_zero_of_not_pos hv] at this)

/-- Inverse decoder from `Fin (2 * c * v) → Bool` to `SATFormula v c`. -/
def decodeFormulaVec {v c : ℕ} (x : Fin (2 * c * v) → Bool) : SATFormula v c where
  pos j i := x ⟨2 * (j.1 * v + i.1), by
    have hlt : j.1 * v + i.1 < c * v := by
      have hj : j.1 + 1 ≤ c := j.2
      calc j.1 * v + i.1 < j.1 * v + v := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * v := by ring
        _ ≤ c * v := Nat.mul_le_mul_right v hj
    have hAssoc : 2 * c * v = 2 * (c * v) := by ring
    omega⟩
  neg j i := x ⟨2 * (j.1 * v + i.1) + 1, by
    have hlt : j.1 * v + i.1 < c * v := by
      have hj : j.1 + 1 ≤ c := j.2
      calc j.1 * v + i.1 < j.1 * v + v := Nat.add_lt_add_left i.2 _
        _ = (j.1 + 1) * v := by ring
        _ ≤ c * v := Nat.mul_le_mul_right v hj
    have hAssoc : 2 * c * v = 2 * (c * v) := by ring
    omega⟩

theorem decodeFormulaVec_encodeFormulaVec {v c : ℕ} (φ : SATFormula v c) :
    decodeFormulaVec (encodeFormulaVec φ) = φ := by
  cases φ with
  | mk pos neg =>
    dsimp only [decodeFormulaVec, encodeFormulaVec]
    congr 1
    · funext j i
      have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      simp only [dif_pos hv]
      have hMod2 : (2 * (j.1 * v + i.1)) % 2 = 0 := by omega
      have hDiv2 : (2 * (j.1 * v + i.1)) / 2 = j.1 * v + i.1 := by omega
      have hJ : (j.1 * v + i.1) / v = j.1 := by
        rw [mul_comm j.1 v, Nat.mul_add_div hv, Nat.div_eq_of_lt i.2, add_zero]
      have hI : (j.1 * v + i.1) % v = i.1 := by
        rw [mul_comm j.1 v, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      simp only [if_pos hMod2]
      congr 1 <;> apply Fin.ext <;> simp [hDiv2, hJ, hI]
    · funext j i
      have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
      simp only [dif_pos hv]
      have hMod2 : (2 * (j.1 * v + i.1) + 1) % 2 ≠ 0 := by omega
      have hDiv2 : (2 * (j.1 * v + i.1) + 1) / 2 = j.1 * v + i.1 := by omega
      have hJ : (j.1 * v + i.1) / v = j.1 := by
        rw [mul_comm j.1 v, Nat.mul_add_div hv, Nat.div_eq_of_lt i.2, add_zero]
      have hI : (j.1 * v + i.1) % v = i.1 := by
        rw [mul_comm j.1 v, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      simp only [if_neg hMod2]
      congr 1 <;> apply Fin.ext <;> simp [hDiv2, hJ, hI]

/-- Header bitstring encoding formula dimensions `(v, c)`. -/
def satHeader (v c : ℕ) : List Bool :=
  pairBits (List.replicate v false) (List.replicate c false)

/-- Prefix bits of `encodeSAT φ` depending only on `(v, c)`. -/
def satPrefix (v c : ℕ) : List Bool :=
  encodeChunk (satHeader v c) ++ [false, false]

theorem satPrefix_length (v c : ℕ) : (satPrefix v c).length = 4 * v + 6 + 2 * c := by
  simp [satPrefix, satHeader, encodeChunk_length, pairBits_length]
  omega

/-- Bitstring encoding of a CNF formula `φ : SATFormula v c` with dimension header. -/
def encodeSAT {v c : ℕ} (φ : SATFormula v c) : List Bool :=
  pairBits (satHeader v c) (List.ofFn (encodeFormulaVec φ))

theorem encodeSAT_eq_append {v c : ℕ} (φ : SATFormula v c) :
    encodeSAT φ = satPrefix v c ++ List.ofFn (encodeFormulaVec φ) := rfl

/-- The `SAT` decision language over arbitrary bitstrings. -/
def SATLang (bs : List Bool) : Bool :=
  let hdr := (unpairBits bs).1
  let body := (unpairBits bs).2
  let v := (unpairBits hdr).1.length
  let c := (unpairBits hdr).2.length
  isSat (decodeFormulaVec (v := v) (c := c) (listToVec (2 * c * v) body))

private lemma isSat_decodeFormulaVec_congr {v₁ v₂ c₁ c₂ : ℕ} (hv : v₁ = v₂) (hc : c₁ = c₂)
    (l : List Bool) :
    isSat (decodeFormulaVec (v := v₁) (c := c₁) (listToVec (2 * c₁ * v₁) l)) =
      isSat (decodeFormulaVec (v := v₂) (c := c₂) (listToVec (2 * c₂ * v₂) l)) := by
  subst hv; subst hc; rfl

theorem SATLang_encodeSAT {v c : ℕ} (φ : SATFormula v c) :
    SATLang (encodeSAT φ) = isSat φ := by
  dsimp only [SATLang, encodeSAT, satHeader]
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]
  rw [isSat_decodeFormulaVec_congr (List.length_replicate) (List.length_replicate),
    listToVec_ofFn, decodeFormulaVec_encodeFormulaVec]

/-! ### Concrete Non-Uniform SAT Self-Reducibility (Zero Abstract Assumptions) -/

/-- Extended formula `restrictWithPrefix φ pref t` on `v` variables and `c + v` clauses (`0 < v`):
- Clauses `j < c` copy the clauses of `φ`.
- Clauses `c + k` for `k < t` enforce the unit clause `x_k = pref k`.
- Clause `c + t` enforces the unit clause `x_t = true`.
- Clauses `c + k` for `k > t` are the tautology clause `(x_0 ∨ ¬x_0)`. -/
def restrictWithPrefix {v c : ℕ} (_hv : 0 < v) (φ : SATFormula v c)
    (pref : Fin v → Bool) (t : ℕ) : SATFormula v (c + v) where
  pos j i :=
    if hj : j.1 < c then
      φ.pos ⟨j.1, hj⟩ i
    else
      let k := j.1 - c
      if k < t then
        if i.1 = k then pref i else false
      else if k = t then
        decide (i.1 = t)
      else
        decide (i.1 = 0)
  neg j i :=
    if hj : j.1 < c then
      φ.neg ⟨j.1, hj⟩ i
    else
      let k := j.1 - c
      if k < t then
        if i.1 = k then !(pref i) else false
      else if k = t then
        false
      else
        decide (i.1 = 0)

/-- Exact semantic characterization of `restrictWithPrefix`:
an assignment `a` satisfies `restrictWithPrefix hv φ pref t` iff it satisfies `φ`,
agrees with `pref` on all variables `< t`, and sets variable `t` to `true` (when `t < v`). -/
theorem evalCNF_restrictWithPrefix {v c : ℕ} (hv : 0 < v) (φ : SATFormula v c)
    (pref : Fin v → Bool) {t : ℕ} (ht : t < v) (a : Fin v → Bool) :
    evalCNF (restrictWithPrefix hv φ pref t) a = true ↔
      evalCNF φ a = true ∧ (∀ k : Fin v, k.1 < t → a k = pref k) ∧ a ⟨t, ht⟩ = true := by
  simp only [evalCNF, decide_eq_true_eq]
  constructor
  · intro hAll
    refine ⟨fun j => ?_, fun k hk => ?_, ?_⟩
    · have hj := hAll ⟨j.1, by omega⟩
      simpa [restrictWithPrefix, j.2, evalClause] using hj
    · have hkClause := hAll ⟨c + k.1, by omega⟩
      simp only [evalClause, restrictWithPrefix, Nat.not_lt.mpr (Nat.le_add_right c k.1),
        ↓reduceDIte, Nat.add_sub_cancel_left, if_pos hk, decide_eq_true_eq] at hkClause
      obtain ⟨i, hi⟩ := hkClause
      by_cases hik : i.1 = k.1
      · have hEq : i = k := Fin.ext hik
        subst hEq
        simp only [↓reduceIte] at hi
        cases hP : pref i <;> simp [hP] at hi <;> exact hi
      · simp [hik] at hi
    · have htClause := hAll ⟨c + t, by omega⟩
      simp only [evalClause, restrictWithPrefix, Nat.not_lt.mpr (Nat.le_add_right c t),
        ↓reduceDIte, Nat.add_sub_cancel_left, lt_irrefl, ↓reduceIte, Bool.false_eq_true,
        false_and, or_false, decide_eq_true_eq] at htClause
      obtain ⟨i, hi, hai⟩ := htClause
      have hEq : i = ⟨t, ht⟩ := Fin.ext hi
      rw [← hEq]
      exact hai
  · rintro ⟨hPhi, hPref, hT⟩ j
    by_cases hj : j.1 < c
    · simpa [restrictWithPrefix, hj, evalClause] using hPhi ⟨j.1, hj⟩
    · simp only [evalClause, restrictWithPrefix, dif_neg hj, decide_eq_true_eq]
      by_cases hkt : j.1 - c < t
      · simp only [if_pos hkt]
        refine ⟨⟨j.1 - c, by omega⟩, ?_⟩
        have ha := hPref ⟨j.1 - c, by omega⟩ hkt
        simp only [↓reduceIte]
        cases hP : pref ⟨j.1 - c, by omega⟩
        · exact Or.inr ⟨rfl, by simpa [hP] using ha⟩
        · exact Or.inl ⟨rfl, by simpa [hP] using ha⟩
      · by_cases hEq : j.1 - c = t
        · simp only [if_neg hkt, if_pos hEq]
          exact ⟨⟨t, ht⟩, Or.inl ⟨by simp, hT⟩⟩
        · simp only [if_neg hkt, if_neg hEq]
          refine ⟨⟨0, hv⟩, ?_⟩
          cases h0 : a ⟨0, hv⟩
          · exact Or.inr ⟨by simp, rfl⟩
          · exact Or.inl ⟨by simp, rfl⟩

/-- Wire index of the computed `r`-th witness bit `w_r` in the self-reduction circuit. -/
private abbrev srValWire (v c s r : ℕ) : ℕ := 2 * c * v + 2 + r * (s + 2) + s + 1

/-- Wire index of the negated `r`-th witness bit `¬w_r` in the self-reduction circuit. -/
private abbrev srNegWire (v c s r : ℕ) : ℕ := 2 * c * v + 2 + r * (s + 2) + s

/-- Rewiring map feeding the `2 * (c + v) * v` inputs of `D` at step `t` (`t < v`) purely from
input wires `0 .. 2*c*v-1`, the two constant wires `2*c*v` (`false`) / `2*c*v + 1` (`true`),
and previously computed witness wires `w_k` / `¬w_k` (`k < t`). Zero extra gates! -/
private def srStepInputMap {v c s : ℕ} (hv : 0 < v) (t : ℕ) :
    Fin (2 * (c + v) * v) → Fin (2 * c * v + (2 + t * (s + 2))) :=
  fun idx =>
    let p := idx.1 / 2
    let j := p / v
    let i := p % v
    let isPos := idx.1 % 2 = 0
    if hj : j < c then
      ⟨2 * (j * v + i) + (if isPos then 0 else 1), by
        have hi : i < v := Nat.mod_lt p hv
        have hj1 : j + 1 ≤ c := hj
        have hlt : j * v + i < c * v := by
          calc j * v + i < j * v + v := Nat.add_lt_add_left hi _
            _ = (j + 1) * v := by ring
            _ ≤ c * v := Nat.mul_le_mul_right v hj1
        have hAssoc : 2 * c * v = 2 * (c * v) := by ring
        split_ifs <;> omega⟩
    else
      let k := j - c
      if hkt : k < t then
        if i = k then
          if isPos then
            ⟨srValWire v c s k, by
              have hk1 : k + 1 ≤ t := hkt
              have hMul : k * (s + 2) + (s + 2) ≤ t * (s + 2) := by
                have := Nat.mul_le_mul_right (s + 2) hk1
                linarith
              dsimp only [srValWire]
              omega⟩
          else
            ⟨srNegWire v c s k, by
              have hk1 : k + 1 ≤ t := hkt
              have hMul : k * (s + 2) + (s + 2) ≤ t * (s + 2) := by
                have := Nat.mul_le_mul_right (s + 2) hk1
                linarith
              dsimp only [srNegWire]
              omega⟩
        else
          ⟨2 * c * v, by omega⟩
      else if k = t then
        if isPos ∧ i = t then ⟨2 * c * v + 1, by omega⟩ else ⟨2 * c * v, by omega⟩
      else
        if i = 0 then ⟨2 * c * v + 1, by omega⟩ else ⟨2 * c * v, by omega⟩

/-- Inductive gate array of size `2 + t * (s + 2)` implementing the first `t` steps of
concrete SAT self-reduction using decision circuit `D : PHCircuit (2 * (c + v) * v) s`. -/
private def srGates {v c s : ℕ} (hv : 0 < v) (D : PHCircuit (2 * (c + v) * v) s) :
    (t : ℕ) → (k : Fin (2 + t * (s + 2))) → PHGate (2 * c * v + k.1)
  | 0 => fun k => if k.1 = 0 then .const false else .const true
  | t + 1 =>
      let prev := srGates hv D t
      let inp := srStepInputMap (v := v) (c := c) (s := s) hv t
      let withD := embedGates prev inp D.gates
      let outWire : Fin (2 * c * v + (2 + t * (s + 2) + s)) :=
        if h : D.out.1 < 2 * (c + v) * v then
          ⟨(inp ⟨D.out.1, h⟩).1, by omega⟩
        else
          ⟨2 * c * v + (2 + t * (s + 2)) + (D.out.1 - 2 * (c + v) * v), by omega⟩
      fun k =>
        if hk : k.1 < 2 + t * (s + 2) + s then
          withD ⟨k.1, hk⟩
        else if hk2 : k.1 = 2 + t * (s + 2) + s then
          .not ⟨outWire.1, by omega⟩
        else
          .not ⟨srNegWire v c s t, by
            dsimp only [srNegWire]
            omega⟩

/-- Prefix stability of `srGates`: adding more steps does not change earlier gates. -/
private lemma srGates_prefix {v c s : ℕ} (hv : 0 < v) (D : PHCircuit (2 * (c + v) * v) s)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (k : ℕ) (hk : k < 2 + t₁ * (s + 2)) :
    srGates hv D t₁ ⟨k, hk⟩ =
      srGates hv D t₂ ⟨k, by
        have hMul := Nat.mul_le_mul_right (s + 2) h
        omega⟩ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0; rfl
  | succ t₂ ih =>
    by_cases hEq : t₁ = t₂ + 1
    · subst hEq; rfl
    · have hle : t₁ ≤ t₂ := by omega
      have hMul := Nat.mul_le_mul_right (s + 2) hle
      have hk2 : k < 2 + t₂ * (s + 2) := by omega
      have hk2s : k < 2 + t₂ * (s + 2) + s := by omega
      rw [ih hle]
      simp only [srGates, dif_pos hk2s, embedGates, dif_pos hk2]

/-- Correctness of one step of `srGates`: the two new output wires at step `t` hold
`!(D.eval (encodeFormulaVec ψ_t))` and `D.eval (encodeFormulaVec ψ_t)` where `ψ_t`
is `restrictWithPrefix hv φ pref_t t` using the values computed in steps `0 .. t - 1`. -/
private lemma srGates_step_eval {v c s : ℕ} (hv : 0 < v) (D : PHCircuit (2 * (c + v) * v) s)
    (φ : SATFormula v c) (t : ℕ) :
    let x := encodeFormulaVec φ
    let wiresPrev := evalWires (srGates hv D t) x (2 + t * (s + 2)) le_rfl
    let wiresNext := evalWires (srGates hv D (t + 1)) x (2 + (t + 1) * (s + 2)) le_rfl
    let pref : Fin v → Bool := fun k =>
      if hkt : k.1 < t then
        wiresPrev ⟨srValWire v c s k.1, by
          have hk1 : k.1 + 1 ≤ t := hkt
          have := Nat.mul_le_mul_right (s + 2) hk1
          dsimp only [srValWire]; nlinarith⟩
      else false
    (∀ k : ℕ, (hkt : k < t) →
      wiresPrev ⟨srNegWire v c s k, by
        have hk1 : k + 1 ≤ t := hkt
        have := Nat.mul_le_mul_right (s + 2) hk1
        dsimp only [srNegWire]; nlinarith⟩ =
      !(wiresPrev ⟨srValWire v c s k, by
        have hk1 : k + 1 ≤ t := hkt
        have := Nat.mul_le_mul_right (s + 2) hk1
        dsimp only [srValWire]; nlinarith⟩)) →
    let res := D.eval (encodeFormulaVec (restrictWithPrefix hv φ pref t))
    wiresNext ⟨srNegWire v c s t, by dsimp only [srNegWire]; nlinarith⟩ = !res ∧
    wiresNext ⟨srValWire v c s t, by dsimp only [srValWire]; nlinarith⟩ = res := by
  intro x wiresPrev wiresNext pref hNegInv res
  have hConst0 : wiresPrev ⟨2 * c * v, by omega⟩ = false := by
    dsimp only [wiresPrev]
    have hEq := evalWires_congr (srGates hv D t) (srGates hv D 0) x 2 (by omega) (by simp)
      (fun k hk => (srGates_prefix hv D (Nat.zero_le t) k (by omega)).symm)
    have hLt := evalWires_lt (srGates hv D t) x (by omega : 2 ≤ 2 + t * (s + 2)) le_rfl
      ⟨2 * c * v, by omega⟩
    rw [hLt, hEq]
    simpa [srGates, evalGate] using evalWires_gate (srGates hv D 0) x (by simp) ⟨0, by omega⟩
  have hConst1 : wiresPrev ⟨2 * c * v + 1, by omega⟩ = true := by
    dsimp only [wiresPrev]
    have hEq := evalWires_congr (srGates hv D t) (srGates hv D 0) x 2 (by omega) (by simp)
      (fun k hk => (srGates_prefix hv D (Nat.zero_le t) k (by omega)).symm)
    have hLt := evalWires_lt (srGates hv D t) x (by omega : 2 ≤ 2 + t * (s + 2)) le_rfl
      ⟨2 * c * v + 1, by omega⟩
    rw [hLt, hEq]
    simpa [srGates, evalGate] using evalWires_gate (srGates hv D 0) x (by simp) ⟨1, by omega⟩
  -- Compare the `srStepInputMap` wire values with `encodeFormulaVec (restrictWithPrefix hv φ pref t)`:
  let inp := srStepInputMap (v := v) (c := c) (s := s) hv t
  have hInpEq : (fun idx : Fin (2 * (c + v) * v) => wiresPrev (inp idx)) =
      encodeFormulaVec (restrictWithPrefix hv φ pref t) := by
    funext idx
    dsimp only [inp, srStepInputMap, encodeFormulaVec, restrictWithPrefix]
    simp only [dif_pos hv]
    have hi : idx.1 / 2 % v < v := Nat.mod_lt (idx.1 / 2) hv
    by_cases hj : idx.1 / 2 / v < c
    · simp only [dif_pos hj]
      have hBaseLt : idx.1 / 2 / v * v + idx.1 / 2 % v < c * v := by
        have hj1 : idx.1 / 2 / v + 1 ≤ c := hj
        calc idx.1 / 2 / v * v + idx.1 / 2 % v
            < idx.1 / 2 / v * v + v := Nat.add_lt_add_left hi _
          _ = (idx.1 / 2 / v + 1) * v := by ring
          _ ≤ c * v := Nat.mul_le_mul_right v hj1
      have hAssoc : 2 * c * v = 2 * (c * v) := by ring
      by_cases hEven : idx.1 % 2 = 0
      · simp only [if_pos hEven, add_zero]
        dsimp only [wiresPrev]
        have hIn := evalWires_input (srGates hv D t) x le_rfl
          ⟨2 * (idx.1 / 2 / v * v + idx.1 / 2 % v), by omega⟩
        rw [hIn]
        dsimp only [x, encodeFormulaVec]
        simp only [dif_pos hv]
        have hMod2 : (2 * (idx.1 / 2 / v * v + idx.1 / 2 % v)) % 2 = 0 := by omega
        have hDiv2 : (2 * (idx.1 / 2 / v * v + idx.1 / 2 % v)) / 2 =
            idx.1 / 2 / v * v + idx.1 / 2 % v := by omega
        have hJ : (idx.1 / 2 / v * v + idx.1 / 2 % v) / v = idx.1 / 2 / v := by
          rw [mul_comm (idx.1 / 2 / v) v, Nat.mul_add_div hv, Nat.div_eq_of_lt hi, add_zero]
        have hI : (idx.1 / 2 / v * v + idx.1 / 2 % v) % v = idx.1 / 2 % v := by
          rw [mul_comm (idx.1 / 2 / v) v, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        simp only [if_pos hMod2]
        congr 1 <;> apply Fin.ext <;> simp [hDiv2, hJ, hI]
      · simp only [if_neg hEven]
        dsimp only [wiresPrev]
        have hIn := evalWires_input (srGates hv D t) x le_rfl
          ⟨2 * (idx.1 / 2 / v * v + idx.1 / 2 % v) + 1, by omega⟩
        rw [hIn]
        dsimp only [x, encodeFormulaVec]
        simp only [dif_pos hv]
        have hMod2 : (2 * (idx.1 / 2 / v * v + idx.1 / 2 % v) + 1) % 2 ≠ 0 := by omega
        have hDiv2 : (2 * (idx.1 / 2 / v * v + idx.1 / 2 % v) + 1) / 2 =
            idx.1 / 2 / v * v + idx.1 / 2 % v := by omega
        have hJ : (idx.1 / 2 / v * v + idx.1 / 2 % v) / v = idx.1 / 2 / v := by
          rw [mul_comm (idx.1 / 2 / v) v, Nat.mul_add_div hv, Nat.div_eq_of_lt hi, add_zero]
        have hI : (idx.1 / 2 / v * v + idx.1 / 2 % v) % v = idx.1 / 2 % v := by
          rw [mul_comm (idx.1 / 2 / v) v, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        simp only [if_neg hMod2]
        congr 1 <;> apply Fin.ext <;> simp [hDiv2, hJ, hI]
    · simp only [dif_neg hj]
      by_cases hkt : idx.1 / 2 / v - c < t
      · simp only [dif_pos hkt, if_pos hkt]
        by_cases hik : idx.1 / 2 % v = idx.1 / 2 / v - c
        · simp only [if_pos hik]
          by_cases hEven : idx.1 % 2 = 0
          · simp only [if_pos hEven, pref, hik, dif_pos hkt]
          · simp only [if_neg hEven, pref, hik, dif_pos hkt]
            exact hNegInv (idx.1 / 2 / v - c) hkt
        · simp only [if_neg hik]
          by_cases hEven : idx.1 % 2 = 0 <;> simp [hEven, hConst0]
      · simp only [dif_neg hkt, if_neg hkt]
        by_cases hEq : idx.1 / 2 / v - c = t
        · simp only [if_pos hEq]
          by_cases hEven : idx.1 % 2 = 0
          · by_cases hit : idx.1 / 2 % v = t
            · simp [hEven, hit, hConst1]
            · simp [hEven, hit, hConst0]
          · simp [hEven, hConst0]
        · simp only [if_neg hEq]
          by_cases hi0 : idx.1 / 2 % v = 0
          · by_cases hEven : idx.1 % 2 = 0 <;> simp [hEven, hi0, hConst1]
          · by_cases hEven : idx.1 % 2 = 0 <;> simp [hEven, hi0, hConst0]
  -- Evaluate the embedded copy of `D` inside `srGates hv D (t + 1)`:
  let withD := embedGates (srGates hv D t) inp D.gates
  let mMid := 2 + t * (s + 2) + s
  have hMidEq : evalWires (srGates hv D (t + 1)) x mMid (by dsimp only [mMid]; nlinarith) =
      evalWires withD x mMid le_rfl := by
    apply evalWires_congr
    intro k hk
    have hk' : k < 2 + t * (s + 2) + s := hk
    simp only [srGates, dif_pos hk', withD, inp]
  let outWire : Fin (2 * c * v + mMid) :=
    if h : D.out.1 < 2 * (c + v) * v then
      ⟨(inp ⟨D.out.1, h⟩).1, by omega⟩
    else
      ⟨2 * c * v + (2 + t * (s + 2)) + (D.out.1 - 2 * (c + v) * v), by omega⟩
  have hOutEval : evalWires (srGates hv D (t + 1)) x mMid (by dsimp only [mMid]; nlinarith) outWire =
      res := by
    rw [hMidEq]
    have hEmb := evalWires_embedGates (srGates hv D t) inp D.gates x s le_rfl D.out
    rw [hInpEq] at hEmb
    dsimp only [outWire, res, PHCircuit.eval]
    by_cases hOut : D.out.1 < 2 * (c + v) * v
    · simp only [dif_pos hOut] at hEmb ⊢
      exact hEmb.symm
    · simp only [dif_neg hOut] at hEmb ⊢
      exact hEmb.symm
  -- Gate `mMid` computes `!res`:
  have hNegRes : wiresNext ⟨srNegWire v c s t, by dsimp only [srNegWire]; nlinarith⟩ = !res := by
    have hIdx : srNegWire v c s t = 2 * c * v + mMid := by
      dsimp only [srNegWire, mMid]; omega
    have hFin : (⟨srNegWire v c s t, by dsimp only [srNegWire]; nlinarith⟩ :
        Fin (2 * c * v + (2 + (t + 1) * (s + 2)))) =
        ⟨2 * c * v + mMid, by dsimp only [mMid]; nlinarith⟩ := Fin.ext hIdx
    rw [hFin]
    dsimp only [wiresNext]
    have hGate := evalWires_gate (srGates hv D (t + 1)) x le_rfl
      ⟨mMid, by dsimp only [mMid]; nlinarith⟩
    rw [hGate]
    have hG : srGates hv D (t + 1) ⟨mMid, by dsimp only [mMid]; nlinarith⟩ =
        .not outWire := by
      simp only [srGates, mMid, lt_irrefl, ↓reduceDIte]
      rfl
    rw [hG]
    simp only [evalGate]
    exact congrArg Bool.not hOutEval
  -- Gate `mMid + 1` computes `!!res = res`:
  have hValRes : wiresNext ⟨srValWire v c s t, by dsimp only [srValWire]; nlinarith⟩ = res := by
    have hIdx : srValWire v c s t = 2 * c * v + (mMid + 1) := by
      dsimp only [srValWire, mMid]; omega
    have hFin : (⟨srValWire v c s t, by dsimp only [srValWire]; nlinarith⟩ :
        Fin (2 * c * v + (2 + (t + 1) * (s + 2)))) =
        ⟨2 * c * v + (mMid + 1), by dsimp only [mMid]; nlinarith⟩ := Fin.ext hIdx
    rw [hFin]
    dsimp only [wiresNext]
    have hGate := evalWires_gate (srGates hv D (t + 1)) x le_rfl
      ⟨mMid + 1, by dsimp only [mMid]; nlinarith⟩
    rw [hGate]
    have hG : srGates hv D (t + 1) ⟨mMid + 1, by dsimp only [mMid]; nlinarith⟩ =
        .not ⟨srNegWire v c s t, by dsimp only [srNegWire, mMid]; omega⟩ := by
      have h1 : ¬ (mMid + 1 < mMid) := by omega
      have h2 : ¬ (mMid + 1 = mMid) := by omega
      simp only [srGates, mMid, dif_neg h1, dif_neg h2]
    rw [hG]
    simp only [evalGate]
    have hPrevNeg : evalWires (srGates hv D (t + 1)) x (mMid + 1) (by dsimp only [mMid]; nlinarith)
        ⟨srNegWire v c s t, by dsimp only [srNegWire, mMid]; omega⟩ =
        wiresNext ⟨srNegWire v c s t, by dsimp only [srNegWire]; nlinarith⟩ := by
      have hLt := evalWires_lt (srGates hv D (t + 1)) x
        (by dsimp only [mMid]; nlinarith : mMid + 1 ≤ 2 + (t + 1) * (s + 2)) le_rfl
        ⟨srNegWire v c s t, by dsimp only [srNegWire, mMid]; omega⟩
      exact hLt.symm
    rw [hPrevNeg, hNegRes, Bool.not_not]
  exact ⟨hNegRes, hValRes⟩

/-- **Concrete Non-Uniform SAT Self-Reduction Theorem (Zero Abstract Assumptions):**
Given ANY concrete straight-line decision circuit `D : PHCircuit (2 * (c + v) * v) s` deciding
satisfiability of `SATFormula v (c + v)`, there exists an explicit concrete multi-output circuit
`W : PHMultiCircuit (2 * c * v) (2 + v * (s + 2)) v` such that for EVERY satisfiable CNF formula
`φ : SATFormula v c`, `W` outputs a genuine satisfying assignment:
`evalCNF φ (W.evalMulti (encodeFormulaVec φ)) = true`. -/
theorem exists_witness_circuit_of_decision_circuit {v c s : ℕ}
    (D : PHCircuit (2 * (c + v) * v) s)
    (hD : ∀ ψ : SATFormula v (c + v), D.eval (encodeFormulaVec ψ) = isSat ψ) :
    ∃ W : PHMultiCircuit (2 * c * v) (2 + v * (s + 2)) v,
      ∀ φ : SATFormula v c, isSat φ = true →
        evalCNF φ (W.evalMulti (encodeFormulaVec φ)) = true := by
  by_cases hv : 0 < v
  · let W : PHMultiCircuit (2 * c * v) (2 + v * (s + 2)) v :=
      { gates := srGates hv D v
        outs := fun r => ⟨srValWire v c s r.1, by
          have hr1 : r.1 + 1 ≤ v := r.2
          have := Nat.mul_le_mul_right (s + 2) hr1
          dsimp only [srValWire]; nlinarith⟩ }
    refine ⟨W, fun φ hSat => ?_⟩
    let x := encodeFormulaVec φ
    -- Prove by induction on `t ≤ v` that:
    -- (1) the negation wires `srNegWire` equal `!(srValWire)` for all `k < t`, and
    -- (2) there exists a satisfying assignment agreeing with `srValWire` on all `k < t`.
    have hInv : ∀ (t : ℕ) (ht : t ≤ v),
        let wT := evalWires (srGates hv D t) x (2 + t * (s + 2)) le_rfl
        (∀ k : ℕ, (hkt : k < t) →
          wT ⟨srNegWire v c s k, by
            have hk1 : k + 1 ≤ t := hkt
            have := Nat.mul_le_mul_right (s + 2) hk1
            dsimp only [srNegWire]; nlinarith⟩ =
          !(wT ⟨srValWire v c s k, by
            have hk1 : k + 1 ≤ t := hkt
            have := Nat.mul_le_mul_right (s + 2) hk1
            dsimp only [srValWire]; nlinarith⟩)) ∧
        (∃ a : Fin v → Bool, evalCNF φ a = true ∧
          ∀ k : Fin v, (hkt : k.1 < t) →
            a k = wT ⟨srValWire v c s k.1, by
              have hk1 : k.1 + 1 ≤ t := hkt
              have := Nat.mul_le_mul_right (s + 2) hk1
              dsimp only [srValWire]; nlinarith⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
        simp only [isSat, decide_eq_true_eq] at hSat
        obtain ⟨a, ha⟩ := hSat
        exact ⟨a, ha, fun k hk => absurd hk (Nat.not_lt_zero k.1)⟩
      | succ t ih =>
        intro ht
        obtain ⟨hNegPrev, a, haPhi, haAgree⟩ := ih (Nat.le_of_succ_le ht)
        have hStep := srGates_step_eval hv D φ t hNegPrev
        -- Stability of wires computed in steps `< t` between `t` and `t + 1`:
        have hStab : ∀ (idx : ℕ) (hidx : idx < 2 * c * v + (2 + t * (s + 2))),
            evalWires (srGates hv D (t + 1)) x (2 + (t + 1) * (s + 2)) le_rfl ⟨idx, by nlinarith⟩ =
            evalWires (srGates hv D t) x (2 + t * (s + 2)) le_rfl ⟨idx, hidx⟩ := by
          intro idx hidx
          have hLt := evalWires_lt (srGates hv D (t + 1)) x
            (by nlinarith : 2 + t * (s + 2) ≤ 2 + (t + 1) * (s + 2)) le_rfl ⟨idx, hidx⟩
          have hCong := evalWires_congr (srGates hv D (t + 1)) (srGates hv D t) x
            (2 + t * (s + 2)) (by nlinarith) le_rfl
            (fun k hk => (srGates_prefix hv D (Nat.le_succ t) k hk).symm)
          rw [hLt, hCong]
        refine ⟨?_, ?_⟩
        · intro k hkt
          by_cases hlt : k < t
          · have h1 : srNegWire v c s k < 2 * c * v + (2 + t * (s + 2)) := by
              have hk1 : k + 1 ≤ t := hlt
              have := Nat.mul_le_mul_right (s + 2) hk1
              dsimp only [srNegWire]; nlinarith
            have h2 : srValWire v c s k < 2 * c * v + (2 + t * (s + 2)) := by
              have hk1 : k + 1 ≤ t := hlt
              have := Nat.mul_le_mul_right (s + 2) hk1
              dsimp only [srValWire]; nlinarith
            rw [hStab _ h1, hStab _ h2]
            exact hNegPrev k hlt
          · have hEq : k = t := by omega
            subst hEq
            rw [hStep.1, hStep.2]
        · let pref : Fin v → Bool := fun k =>
            if hkt : k.1 < t then
              evalWires (srGates hv D t) x (2 + t * (s + 2)) le_rfl ⟨srValWire v c s k.1, by
                have hk1 : k.1 + 1 ≤ t := hkt
                have := Nat.mul_le_mul_right (s + 2) hk1
                dsimp only [srValWire]; nlinarith⟩
            else false
          have hDRes : D.eval (encodeFormulaVec (restrictWithPrefix hv φ pref t)) =
              isSat (restrictWithPrefix hv φ pref t) := hD _
          cases hVal : isSat (restrictWithPrefix hv φ pref t)
          · -- `restrictWithPrefix` is unsatisfiable ⇒ `a ⟨t, ht⟩` MUST be `false`!
            refine ⟨a, haPhi, fun k hk => ?_⟩
            by_cases hlt : k.1 < t
            · have h2 : srValWire v c s k.1 < 2 * c * v + (2 + t * (s + 2)) := by
                have hk1 : k.1 + 1 ≤ t := hlt
                have := Nat.mul_le_mul_right (s + 2) hk1
                dsimp only [srValWire]; nlinarith
              rw [hStab _ h2]
              exact haAgree k hlt
            · have hEq : k.1 = t := by omega
              have hFinEq : k = ⟨t, ht⟩ := Fin.ext hEq
              subst hFinEq
              rw [hStep.2, hDRes, hVal]
              by_contra hATrue
              have hAT : a ⟨t, ht⟩ = true := by
                cases hA : a ⟨t, ht⟩
                · exact False.elim (hATrue hA)
                · rfl
              have hSatT : isSat (restrictWithPrefix hv φ pref t) = true := by
                simp only [isSat, decide_eq_true_eq]
                refine ⟨a, (evalCNF_restrictWithPrefix hv φ pref ht a).mpr ⟨haPhi, ?_, hAT⟩⟩
                intro j hjt
                simp only [pref, dif_pos hjt]
                exact haAgree j hjt
              rw [hVal] at hSatT
              exact Bool.false_ne_true hSatT
          · -- `restrictWithPrefix` is satisfiable ⇒ take its satisfying assignment `b`!
            simp only [isSat, decide_eq_true_eq] at hVal
            obtain ⟨b, hb⟩ := hVal
            obtain ⟨hbPhi, hbPref, hbT⟩ := (evalCNF_restrictWithPrefix hv φ pref ht b).mp hb
            refine ⟨b, hbPhi, fun k hk => ?_⟩
            by_cases hlt : k.1 < t
            · have h2 : srValWire v c s k.1 < 2 * c * v + (2 + t * (s + 2)) := by
                have hk1 : k.1 + 1 ≤ t := hlt
                have := Nat.mul_le_mul_right (s + 2) hk1
                dsimp only [srValWire]; nlinarith
              rw [hStab _ h2]
              simpa [pref, dif_pos hlt] using hbPref k hlt
            · have hEq : k.1 = t := by omega
              have hFinEq : k = ⟨t, ht⟩ := Fin.ext hEq
              subst hFinEq
              have hSatTrue : isSat (restrictWithPrefix hv φ pref t) = true := by
                simp only [isSat, decide_eq_true_eq]
                exact ⟨b, hb⟩
              rw [hStep.2, hDRes, hSatTrue]
              exact hbT
    obtain ⟨_, a, haPhi, haAgree⟩ := hInv v le_rfl
    have hEqA : W.evalMulti (encodeFormulaVec φ) = a := by
      funext r
      exact (haAgree r r.2).symm
    rw [hEqA]
    exact haPhi
  · -- Degenerate case `v = 0`: unique assignment on `Fin 0`.
    have hv0 : v = 0 := Nat.eq_zero_of_not_pos hv
    subst hv0
    refine ⟨{ gates := fun _ => .const false, outs := fun r => Fin.elim0 r }, fun φ hSat => ?_⟩
    simp only [isSat, decide_eq_true_eq] at hSat
    obtain ⟨a, ha⟩ := hSat
    have hEq : ({ gates := fun _ => .const false, outs := fun r => Fin.elim0 r } :
        PHMultiCircuit (2 * c * 0) (2 + 0 * (s + 2)) 0).evalMulti (encodeFormulaVec φ) = a := by
      funext r; exact Fin.elim0 r
    rw [hEq]
    exact ha

/-- Polynomial-size SAT witness-finding (search) circuit family. -/
def HasPolySATSearchCircuit : Prop :=
  ∃ wPoly : Polynomial ℕ, ∀ v c : ℕ,
    ∃ s ≤ wPoly.eval (v + c), ∃ W : PHMultiCircuit (2 * c * v) s v,
      ∀ φ : SATFormula v c, isSat φ = true →
        evalCNF φ (W.evalMulti (encodeFormulaVec φ)) = true

/-- **Polynomial-Size SAT Search Circuits from Decision Circuits (`sat_search_circuit_of_decision`):**
If `SATLang` has polynomial-size decision circuits, then there is a polynomial-size family of
multi-output witness-finding circuits that output a genuine satisfying assignment on every
satisfiable CNF formula `φ : SATFormula v c`. -/
theorem sat_search_circuit_of_decision (hSAT : HasPolyCircuits SATLang) :
    HasPolySATSearchCircuit := by
  obtain ⟨sPoly, hCirc⟩ := hSAT
  let nPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 6 * Polynomial.X + Polynomial.C 6
  let wPoly : Polynomial ℕ :=
    Polynomial.C 2 + Polynomial.X * (Polynomial.C 4 + sPoly.comp nPoly)
  refine ⟨wPoly, fun v c => ?_⟩
  let hLen := 4 * v + 6 + 2 * (c + v)
  let N := hLen + 2 * (c + v) * v
  obtain ⟨D_raw, hD_raw⟩ := hCirc N
  let hdrVec : Fin hLen → Bool := listToVec hLen (satPrefix v (c + v))
  let D : PHCircuit (2 * (c + v) * v) (2 + sPoly.eval N) := D_raw.restrictPrefix hdrVec
  have hD : ∀ ψ : SATFormula v (c + v), D.eval (encodeFormulaVec ψ) = isSat ψ := by
    intro ψ
    dsimp only [D]
    rw [PHCircuit.eval_restrictPrefix, hD_raw]
    have hOfFn :
        List.ofFn (fun i : Fin (hLen + 2 * (c + v) * v) =>
          if hi : i.1 < hLen then hdrVec ⟨i.1, hi⟩
          else encodeFormulaVec ψ ⟨i.1 - hLen, by omega⟩) =
        encodeSAT ψ := by
      rw [encodeSAT_eq_append]
      apply List.ext_getElem
      · simp [hLen, satPrefix_length]
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn]
        have hPrefLen : (satPrefix v (c + v)).length = hLen := satPrefix_length v (c + v)
        by_cases hi : i < hLen
        · simp only [dif_pos hi, hdrVec, listToVec]
          rw [List.getElem_append_left (by omega)]
          simp [List.getD_eq_getElem?_getD, show i < (satPrefix v (c + v)).length by omega]
        · simp only [dif_neg hi]
          rw [List.getElem_append_right (by omega)]
          simp [hPrefLen]
    rw [hOfFn, SATLang_encodeSAT]
  obtain ⟨W, hW⟩ := exists_witness_circuit_of_decision_circuit D hD
  refine ⟨2 + v * (2 + sPoly.eval N + 2), ?_, W, hW⟩
  have hNLe : N ≤ nPoly.eval (v + c) := by
    dsimp only [N, hLen, nPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hSLe : sPoly.eval N ≤ (sPoly.comp nPoly).eval (v + c) := by
    rw [Polynomial.eval_comp]
    exact poly_eval_mono sPoly hNLe
  have hvLe : v ≤ v + c := Nat.le_add_right v c
  dsimp only [wPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hMul : v * (2 + sPoly.eval N + 2) ≤ (v + c) * (4 + (sPoly.comp nPoly).eval (v + c)) := by
    have h1 : 2 + sPoly.eval N + 2 ≤ 4 + (sPoly.comp nPoly).eval (v + c) := by omega
    exact Nat.mul_le_mul hvLe h1
  omega

/-! ### Karp–Lipton Theorem (1980): `NP ⊆ P/poly → PH = Σ₂ᵖ` and `SAT ∈ P/poly → PH = Σ₂ᵖ` -/

/-- Polynomial-size multi-output circuit reduction from `L₁` to `L₂`. -/
def CircuitPolyRed (L₁ L₂ : List Bool → Bool) : Prop :=
  ∃ (outPoly sizePoly : Polynomial ℕ), ∀ n : ℕ,
    ∃ f : PHMultiCircuit n (sizePoly.eval n) (outPoly.eval n),
      ∀ x : Fin n → Bool, L₁ (List.ofFn x) = L₂ (List.ofFn (f.evalMulti x))

/-- `HasPolyCircuits` (`P/poly`) is closed downward under polynomial-size circuit reductions. -/
theorem hasPolyCircuits_of_circuitPolyRed {L₁ L₂ : List Bool → Bool}
    (hRed : CircuitPolyRed L₁ L₂) (h₂ : HasPolyCircuits L₂) : HasPolyCircuits L₁ := by
  obtain ⟨outPoly, sizePoly, hf⟩ := hRed
  obtain ⟨sPoly, hc⟩ := h₂
  refine ⟨sizePoly + sPoly.comp outPoly, fun n => ?_⟩
  obtain ⟨f, hfSpec⟩ := hf n
  obtain ⟨c, hcSpec⟩ := hc (outPoly.eval n)
  have hEval : (sizePoly + sPoly.comp outPoly).eval n =
      sizePoly.eval n + sPoly.eval (outPoly.eval n) := by
    simp [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨{ gates := fun k => (c.compMulti f).gates ⟨k.1, by omega⟩
            out := ⟨(c.compMulti f).out.1, by omega⟩ }, fun x => ?_⟩
  have hEq : evalWires (fun k : Fin ((sizePoly + sPoly.comp outPoly).eval n) =>
      (c.compMulti f).gates ⟨k.1, by omega⟩) x
      ((sizePoly + sPoly.comp outPoly).eval n) le_rfl
      ⟨(c.compMulti f).out.1, by omega⟩ =
      (c.compMulti f).eval x := by
    have hC := evalWires_congr
      (fun k : Fin ((sizePoly + sPoly.comp outPoly).eval n) => (c.compMulti f).gates ⟨k.1, by omega⟩)
      (c.compMulti f).gates x ((sizePoly + sPoly.comp outPoly).eval n) le_rfl (by omega)
      (fun k _ => rfl)
    dsimp only [PHCircuit.eval]
    have hCast : evalWires (c.compMulti f).gates x
        ((sizePoly + sPoly.comp outPoly).eval n) (by omega)
        ⟨(c.compMulti f).out.1, by omega⟩ =
        evalWires (c.compMulti f).gates x
        (sizePoly.eval n + sPoly.eval (outPoly.eval n)) le_rfl (c.compMulti f).out := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [hEval]
      intro _ _
      rfl
    rw [hC, hCast]
  dsimp only [PHCircuit.eval]
  rw [hEq, PHCircuit.eval_compMulti, hcSpec, hfSpec]

/-- A language `L_hard` is complete for `SigmaP C 1` (`NP`) under polynomial-size circuit
reductions if every `L ∈ SigmaP C 1` has a `CircuitPolyRed` to `L_hard`. -/
def IsCircuitNPComplete (C : PolyPredClass) (L_hard : List Bool → Bool) : Prop :=
  ∀ L ∈ SigmaP C 1, CircuitPolyRed L L_hard

/-- Fixed-length prefix-extension language used in the Karp–Lipton self-reduction. -/
private noncomputable def klPrefExtLang (p₁ p₂ : Polynomial ℕ) (V : List Bool → Bool)
    (u : List Bool) : Bool :=
  let u1 := (unpairBits u).1
  let x := (unpairBits u1).1
  let y := decodeZ (unpairBits u1).2
  let pref := decodeZ (unpairBits u).2
  let B := 2 * (klWitnessBoundPoly p₁ p₂).eval x.length
  decide (pref.length ≤ B ∧
    ∃ sufVec : Fin (B - pref.length) → Bool,
      let bs := pref ++ List.ofFn sufVec
      (decodeZ bs).length ≤ p₂.eval (pairBits x y).length ∧
      V (pairBits (pairBits x y) (decodeZ bs)) = true)

private lemma klPrefExtLang_mem_sigmaP1 (C : PolyPredClass) (p₁ p₂ : Polynomial ℕ)
    {V : List Bool → Bool} (hV : V ∈ C.langs) :
    klPrefExtLang p₁ p₂ V ∈ SigmaP C 1 := by
  let q := klWitnessBoundPoly p₁ p₂
  let twoQ := Polynomial.C 2 * q
  let gU : List Bool → List Bool := fun w => (unpairBits w).1
  let gSuf : List Bool → List Bool := fun w => (unpairBits w).2
  let gU1 : List Bool → List Bool := fun w => (unpairBits (gU w)).1
  let gX : List Bool → List Bool := fun w => (unpairBits (gU1 w)).1
  let gY : List Bool → List Bool := fun w => decodeZ (unpairBits (gU1 w)).2
  let gPref : List Bool → List Bool := fun w => decodeZ (unpairBits (gU w)).2
  let gBS : List Bool → List Bool := fun w => gPref w ++ gSuf w
  let gZ : List Bool → List Bool := fun w => decodeZ (gBS w)
  let gXY : List Bool → List Bool := fun w => pairBits (gX w) (gY w)
  have hgU : gU ∈ C.funs := C.fst_unpair_fun
  have hgSuf : gSuf ∈ C.funs := C.snd_unpair_fun
  have hgU1 : gU1 ∈ C.funs := C.comp_fun C.fst_unpair_fun hgU
  have hgX : gX ∈ C.funs := C.comp_fun C.fst_unpair_fun hgU1
  have hgY : gY ∈ C.funs := C.comp_fun C.decodeZ_fun (C.comp_fun C.snd_unpair_fun hgU1)
  have hgPref : gPref ∈ C.funs := C.comp_fun C.decodeZ_fun (C.comp_fun C.snd_unpair_fun hgU)
  have hgBS : gBS ∈ C.funs := C.append_fun hgPref hgSuf
  have hgZ : gZ ∈ C.funs := C.comp_fun C.decodeZ_fun hgBS
  have hgXY : gXY ∈ C.funs := C.pair_fun hgX hgY
  have hCheckLen : (fun w => decide ((gBS w).length = twoQ.eval (gX w).length)) ∈ C.langs :=
    C.len_eq_poly_mem twoQ hgBS hgX
  have hCheckZLen : (fun w => decide ((gZ w).length ≤ p₂.eval (gXY w).length)) ∈ C.langs :=
    C.len_le_poly_mem p₂ hgZ hgXY
  have hCheckV : (fun w => V (pairBits (gXY w) (gZ w))) ∈ C.langs :=
    C.comp_lang hV (C.pair_fun hgXY hgZ)
  let inner : List Bool → Bool := fun w =>
    decide ((gBS w).length = twoQ.eval (gX w).length) &&
    (decide ((gZ w).length ≤ p₂.eval (gXY w).length) && V (pairBits (gXY w) (gZ w)))
  have hInner : inner ∈ C.langs := C.and_mem hCheckLen (C.and_mem hCheckZLen hCheckV)
  refine ⟨twoQ, inner, hInner, fun u => ?_⟩
  simp only [klPrefExtLang, inner, gU, gSuf, gU1, gX, gY, gPref, gBS, gZ, gXY, twoQ, q,
    unpairBits_pairBits, decide_eq_true_eq, Bool.and_eq_true, List.length_append,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hxLeU : (unpairBits (unpairBits u).1).1.length ≤ u.length :=
    le_trans (unpairBits_fst_length_le _) (unpairBits_fst_length_le _)
  have hqMono : (klWitnessBoundPoly p₁ p₂).eval (unpairBits (unpairBits u).1).1.length ≤
      (klWitnessBoundPoly p₁ p₂).eval u.length :=
    poly_eval_mono (klWitnessBoundPoly p₁ p₂) hxLeU
  constructor
  · rintro ⟨hPrefLe, sufVec, hZLen, hVTrue⟩
    refine ⟨List.ofFn sufVec, ?_, ?_, hZLen, hVTrue⟩
    · simp only [List.length_ofFn]; omega
    · simp only [List.length_ofFn]; omega
  · rintro ⟨suf, _, hLenEq, hZLen, hVTrue⟩
    refine ⟨by omega, listToVec _ suf, ?_⟩
    have hOfFn : List.ofFn (listToVec
        (2 * (klWitnessBoundPoly p₁ p₂).eval (unpairBits (unpairBits u).1).1.length -
          (decodeZ (unpairBits u).2).length) suf) = suf :=
      ofFn_listToVec suf (by omega)
    rw [hOfFn]
    exact ⟨hZLen, hVTrue⟩

/-- Bit-step predicate for the Karp–Lipton self-reduction loop. -/
private noncomputable def klStepBit (p₁ p₂ sPoly : Polynomial ℕ) (w : List Bool) : Bool :=
  let u2 := (unpairBits w).1
  let u1 := (unpairBits u2).1
  let x := (unpairBits u1).1
  let encD := (unpairBits u1).2
  cvpEval (klQueryLenPoly p₁ p₂) (sPoly.comp (klQueryLenPoly p₁ p₂))
    (klQueryLenPoly_pos p₁ p₂)
    (pairBits (pairBits encD (klPrefixQuery p₁ p₂ w)) x)

private lemma cvpEval_pairBits (mPoly sPoly : Polynomial ℕ) (hm : ∀ n, 0 < mPoly.eval n)
    (encD inp tag : List Bool) :
    cvpEval mPoly sPoly hm (pairBits (pairBits encD inp) tag) =
      (decodeCircuit (s := sPoly.eval tag.length) (hm tag.length) encD).eval
        (listToVec (mPoly.eval tag.length) inp) := by
  dsimp only [cvpEval]
  rw [unpairBits_pairBits]
  dsimp only
  rw [unpairBits_pairBits]

private lemma klStepBit_encodeCircuit (p₁ p₂ sPoly : Polynomial ℕ)
    (x y acc : List Bool)
    (D : PHCircuit ((klQueryLenPoly p₁ p₂).eval x.length)
      ((sPoly.comp (klQueryLenPoly p₁ p₂)).eval x.length)) :
    klStepBit p₁ p₂ sPoly (pairBits (pairBits (pairBits x (encodeCircuit D)) y) acc) =
      D.eval (listToVec ((klQueryLenPoly p₁ p₂).eval x.length)
        (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x (encodeCircuit D)) y) acc))) := by
  dsimp only [klStepBit]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [cvpEval_pairBits, decodeCircuit_encodeCircuit (klQueryLenPoly_pos p₁ p₂ x.length) D]

private lemma klPrefExtLang_klPrefixQuery (p₁ p₂ : Polynomial ℕ) (V : List Bool → Bool)
    (x encD y acc : List Bool)
    (hLen : acc.length + 1 ≤ 2 * (klWitnessBoundPoly p₁ p₂).eval x.length) :
    klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits (pairBits (pairBits x encD) y) acc)) = true ↔
      ∃ suf' : List Bool, suf'.length = 2 * (klWitnessBoundPoly p₁ p₂).eval x.length - (acc.length + 1) ∧
        (decodeZ ((acc ++ [true]) ++ suf')).length ≤ p₂.eval (pairBits x y).length ∧
        V (pairBits (pairBits x y) (decodeZ ((acc ++ [true]) ++ suf'))) = true := by
  dsimp only [klPrefExtLang, klPrefixQuery]
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [unpairBits_pairBits]; dsimp only
  rw [decodeZ_encodeZ, decodeZ_encodeZ, decide_eq_true_eq]
  have hAcc1 : (acc ++ [true]).length = acc.length + 1 := by simp
  constructor
  · rintro ⟨_, sufVec, h1, h2⟩
    exact ⟨List.ofFn sufVec, by simp [hAcc1], h1, h2⟩
  · rintro ⟨suf', hSuf'Len, h1, h2⟩
    refine ⟨by omega, listToVec _ suf', ?_⟩
    have hOfFn : List.ofFn (listToVec
        (2 * (klWitnessBoundPoly p₁ p₂).eval x.length - (acc ++ [true]).length) suf') = suf' :=
      ofFn_listToVec suf' (by omega)
    rw [hOfFn]
    exact ⟨h1, h2⟩

/-- Witness-extraction loop for Karp–Lipton self-reduction. -/
private noncomputable def klWitnessZ (p₁ p₂ sPoly : Polynomial ℕ) (u : List Bool) : List Bool :=
  let x := (unpairBits (unpairBits u).1).1
  decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) ((Polynomial.C 2 * klWitnessBoundPoly p₁ p₂).eval x.length) u)

/-- Inner validity check for the Karp–Lipton `Σ₂` verifier. -/
private noncomputable def klCheckValid (p₁ p₂ sPoly : Polynomial ℕ) (V : List Bool → Bool)
    (u : List Bool) : Bool :=
  let x := (unpairBits (unpairBits u).1).1
  let y := (unpairBits u).2
  let xy := pairBits x y
  let z := klWitnessZ p₁ p₂ sPoly u
  decide (z.length ≤ p₂.eval xy.length) && V (pairBits xy z)

private lemma klCheckValid_mem_langs (C : PolyPredClass) (p₁ p₂ sPoly : Polynomial ℕ)
    {V : List Bool → Bool} (hV : V ∈ C.langs) :
    klCheckValid p₁ p₂ sPoly V ∈ C.langs := by
  let M := klQueryLenPoly p₁ p₂
  let sComp := sPoly.comp M
  let wU2 : List Bool → List Bool := fun w => (unpairBits w).1
  let wU1 : List Bool → List Bool := fun w => (unpairBits (wU2 w)).1
  let wX : List Bool → List Bool := fun w => (unpairBits (wU1 w)).1
  let wEncD : List Bool → List Bool := fun w => (unpairBits (wU1 w)).2
  have hwU2 : wU2 ∈ C.funs := C.fst_unpair_fun
  have hwU1 : wU1 ∈ C.funs := C.comp_fun C.fst_unpair_fun hwU2
  have hwX : wX ∈ C.funs := C.comp_fun C.fst_unpair_fun hwU1
  have hwEncD : wEncD ∈ C.funs := C.comp_fun C.snd_unpair_fun hwU1
  have hCvpIn : (fun w => pairBits (pairBits (wEncD w) (klPrefixQuery p₁ p₂ w)) (wX w)) ∈ C.funs :=
    C.pair_fun (C.pair_fun hwEncD (C.klPrefixQuery_fun p₁ p₂)) hwX
  have hStepBit : klStepBit p₁ p₂ sPoly ∈ C.langs :=
    C.comp_lang (C.cvp_mem M sComp (klQueryLenPoly_pos p₁ p₂)) hCvpIn
  let uX : List Bool → List Bool := fun u => (unpairBits (unpairBits u).1).1
  let uY : List Bool → List Bool := fun u => (unpairBits u).2
  have huX : uX ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have huY : uY ∈ C.funs := C.snd_unpair_fun
  let twoQ := Polynomial.C 2 * klWitnessBoundPoly p₁ p₂
  have hWitnessRaw : (fun u => bitLoop (klStepBit p₁ p₂ sPoly) (twoQ.eval (uX u).length) u) ∈ C.funs :=
    C.bitLoop_fun twoQ hStepBit huX
  have hWitnessZ : klWitnessZ p₁ p₂ sPoly ∈ C.funs :=
    C.comp_fun C.decodeZ_fun hWitnessRaw
  have huXY : (fun u => pairBits (uX u) (uY u)) ∈ C.funs := C.pair_fun huX huY
  exact C.and_mem (C.len_le_poly_mem p₂ hWitnessZ huXY)
    (C.comp_lang hV (C.pair_fun huXY hWitnessZ))

/-- **Karp–Lipton Level-2 Collapse (`NP ⊆ P/poly → Π₂ᵖ ⊆ Σ₂ᵖ`):**
If every language in `SigmaP C 1` has polynomial-size circuits, then `PiP C 2 ⊆ SigmaP C 2`
(hence `SigmaP C 2 = PiP C 2`).

Proof via prefix-extension self-reduction: for `L ∈ PiP C 2`, the fixed-length witness prefix
extension problem `klPrefExtLang` lies in `SigmaP C 1 ⊆ HasPolyCircuits`. The `Σ₂` algorithm
existentially guesses a polynomial-size circuit `D` for `klPrefExtLang` at input length `M(|x|)`,
and universally checks over all `y` (`|y| ≤ p₁(|x|)`) that running the deterministic bit-by-bit
self-reduction loop with `D` outputs a genuine valid witness `z` satisfying `V(x, y, z) = true`. -/
theorem karp_lipton_pi2_subset_sigma2 (C : PolyPredClass)
    (hNP : SigmaP C 1 ⊆ HasPolyCircuits) :
    PiP C 2 ⊆ SigmaP C 2 := by
  rintro L ⟨p₁, R, hRSig1, hSpecL⟩
  rcases hRSig1 with ⟨p₂, V, hV, hSpecR⟩
  have hPrefExt_NP : klPrefExtLang p₁ p₂ V ∈ SigmaP C 1 := klPrefExtLang_mem_sigmaP1 C p₁ p₂ hV
  obtain ⟨sPoly, hCirc⟩ := hNP hPrefExt_NP
  let M := klQueryLenPoly p₁ p₂
  let sComp := sPoly.comp M
  have hCheckValid : klCheckValid p₁ p₂ sPoly V ∈ C.langs :=
    klCheckValid_mem_langs C p₁ p₂ sPoly hV
  -- Guard `klCheckValid` by `y.length ≤ p₁(|x|)` so `∀ y` over `|y| ≤ p₁(|z|)` is exact:
  let uX : List Bool → List Bool := fun u => (unpairBits (unpairBits u).1).1
  let uY : List Bool → List Bool := fun u => (unpairBits u).2
  have huX : uX ∈ C.funs := C.comp_fun C.fst_unpair_fun C.fst_unpair_fun
  have huY : uY ∈ C.funs := C.snd_unpair_fun
  let guardY : List Bool → Bool := complLang fun u => decide ((uY u).length ≤ p₁.eval (uX u).length)
  have hGuardY : guardY ∈ C.langs := C.not_mem (C.len_le_poly_mem p₁ huY huX)
  let checkGuarded : List Bool → Bool := fun u => guardY u || klCheckValid p₁ p₂ sPoly V u
  have hCheckGuarded : checkGuarded ∈ C.langs := C.or_mem hGuardY hCheckValid
  -- Define the `Π₁` language `U` on `z` (representing `pairBits x encD`):
  let U : List Bool → Bool := fun z =>
    decide (∀ len : Fin (p₁.eval (unpairBits z).1.length + 1),
      ∀ yVec : Fin len.1 → Bool, klCheckValid p₁ p₂ sPoly V (pairBits z (List.ofFn yVec)) = true)
  have hU_Pi1 : U ∈ PiP C 1 := by
    refine ⟨p₁, checkGuarded, hCheckGuarded, fun z => ?_⟩
    simp only [U, checkGuarded, guardY, complLang_apply, uX, uY, unpairBits_pairBits,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hall y _
      by_cases hy : y.length ≤ p₁.eval (unpairBits z).1.length
      · right
        have hY := hall ⟨y.length, Nat.lt_succ_of_le hy⟩ (listToVec y.length y)
        rw [ofFn_listToVec y rfl] at hY
        exact hY
      · left; exact hy
    · intro hall len yVec
      have hLen : (List.ofFn yVec).length ≤ p₁.eval (unpairBits z).1.length := by
        simp; omega
      have hBoundZ : (List.ofFn yVec).length ≤ p₁.eval z.length :=
        le_trans hLen (poly_eval_mono p₁ (unpairBits_fst_length_le z))
      rcases hall (List.ofFn yVec) hBoundZ with hNot | hOk
      · exact False.elim (hNot hLen)
      · exact hOk
  -- Polynomial bounding the encoding length `circuitEncLen (M n) (sComp n)`:
  let encPoly : Polynomial ℕ :=
    sComp * (Polynomial.C 3 + Polynomial.C 2 * (M + sComp)) + (M + sComp)
  refine ⟨encPoly, U, hU_Pi1, fun x => ?_⟩
  rw [hSpecL x]
  constructor
  · -- Completeness: `L x = true` ⇒ pick the honest circuit `D` for `klPrefExtLang` at length `M(|x|)`!
    intro hAllY
    obtain ⟨D_honest, hD_honest⟩ := hCirc (M.eval x.length)
    have hSEq : sPoly.eval (M.eval x.length) = sComp.eval x.length := by
      simp [sComp, Polynomial.eval_comp]
    let D : PHCircuit (M.eval x.length) (sComp.eval x.length) :=
      { gates := fun k => D_honest.gates ⟨k.1, by omega⟩
        out := ⟨D_honest.out.1, by omega⟩ }
    have hDEval : ∀ v : Fin (M.eval x.length) → Bool,
        D.eval v = klPrefExtLang p₁ p₂ V (List.ofFn v) := by
      intro v
      dsimp only [D, PHCircuit.eval]
      have hC := evalWires_congr
        (fun k : Fin (sComp.eval x.length) => D_honest.gates ⟨k.1, by omega⟩)
        D_honest.gates v (sComp.eval x.length) le_rfl (by omega) (fun k _ => rfl)
      rw [hC]
      have hCast : evalWires D_honest.gates v (sComp.eval x.length) (by omega)
          ⟨D_honest.out.1, by omega⟩ = D_honest.eval v := by
        dsimp only [PHCircuit.eval]
        generalize_proofs h1 h2
        revert h1 h2
        rw [← hSEq]
        intro _ _
        rfl
      rw [hCast, hD_honest]
    let encD := encodeCircuit D
    refine ⟨encD, ?_, ?_⟩
    · rw [encodeCircuit_length]
      simp [circuitEncLen, gateEncLen, encPoly]
    · simp only [U, decide_eq_true_eq]
      intro len yVec
      let y := List.ofFn yVec
      have hyLen : y.length ≤ p₁.eval x.length := by
        have hLenU := len.2
        simp only [unpairBits_pairBits] at hLenU
        dsimp only [y]
        simp only [List.length_ofFn]
        omega
      obtain ⟨z₀, hz₀Len, hVz₀⟩ := (hSpecR (pairBits x y)).mp (hAllY y hyLen)
      have hPairLen : (pairBits x y).length ≤ 2 * x.length + 2 + p₁.eval x.length := by
        rw [pairBits_length]; omega
      set qx := (klWitnessBoundPoly p₁ p₂).eval x.length
      have hz₀Q : z₀.length ≤ qx := by
        refine le_trans hz₀Len ?_
        dsimp only [qx, klWitnessBoundPoly]
        rw [Polynomial.eval_comp]
        have hEval : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p₁).eval x.length =
            2 * x.length + 2 + p₁.eval x.length := by
          simp [Polynomial.eval_add, Polynomial.eval_mul]
        rw [hEval]
        exact poly_eval_mono p₂ hPairLen
      let u := pairBits (pairBits x encD) y
      have hLoopInv : ∀ (k : ℕ), k ≤ 2 * qx →
          ∃ suf : List Bool, suf.length = 2 * qx - k ∧
            (decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) k u ++ suf)).length ≤
              p₂.eval (pairBits x y).length ∧
            V (pairBits (pairBits x y)
              (decodeZ (bitLoop (klStepBit p₁ p₂ sPoly) k u ++ suf))) = true := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨encodeZ qx z₀, ?_, ?_, ?_⟩
          · rw [encodeZ_length _ _ hz₀Q]; omega
          · simpa [bitLoop, decodeZ_encodeZ] using hz₀Len
          · simpa [bitLoop, decodeZ_encodeZ] using hVz₀
        | succ k ih =>
          intro hk
          obtain ⟨suf, hSufLen, hZLen, hVTrue⟩ := ih (Nat.le_of_succ_le hk)
          let acc := bitLoop (klStepBit p₁ p₂ sPoly) k u
          have hAccLen : acc.length = k := bitLoop_length (klStepBit p₁ p₂ sPoly) k u
          have hQueryLen : (klPrefixQuery p₁ p₂ (pairBits u acc)).length = M.eval x.length :=
            klPrefixQuery_length_exact p₁ p₂ x encD y acc hyLen (by omega)
          have hStepEval : klStepBit p₁ p₂ sPoly (pairBits u acc) =
              klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) := by
            dsimp only [u, encD]
            rw [klStepBit_encodeCircuit p₁ p₂ sPoly x y acc D, hDEval,
              ofFn_listToVec _ hQueryLen]
          have hPrefIff : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true ↔
              ∃ suf' : List Bool, suf'.length = 2 * qx - (k + 1) ∧
                (decodeZ ((acc ++ [true]) ++ suf')).length ≤ p₂.eval (pairBits x y).length ∧
                V (pairBits (pairBits x y) (decodeZ ((acc ++ [true]) ++ suf'))) = true := by
            have h := klPrefExtLang_klPrefixQuery p₁ p₂ V x encD y acc (by omega)
            simpa [u, qx, hAccLen] using h
          dsimp only [bitLoop]
          cases hBit : klStepBit p₁ p₂ sPoly (pairBits u acc)
          · cases suf with
            | nil =>
              simp at hSufLen
              omega
            | cons b rest =>
              cases b with
              | true =>
                have hPrefTrue : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true :=
                  hPrefIff.mpr ⟨rest, by simp at hSufLen; omega,
                    by simpa [List.append_assoc] using hZLen,
                    by simpa [List.append_assoc] using hVTrue⟩
                rw [hStepEval, hPrefTrue] at hBit
                exact Bool.noConfusion hBit
              | false =>
                refine ⟨rest, by simp at hSufLen; omega,
                  by simpa [acc, List.append_assoc] using hZLen,
                  by simpa [acc, List.append_assoc] using hVTrue⟩
          · have hPrefTrue : klPrefExtLang p₁ p₂ V (klPrefixQuery p₁ p₂ (pairBits u acc)) = true := by
              rw [← hStepEval, hBit]
            exact hPrefIff.mp hPrefTrue
      obtain ⟨suf, hSufLen, hZLen, hVTrue⟩ := hLoopInv (2 * qx) le_rfl
      have hSufNil : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hSufNil
      simp only [List.append_nil] at hZLen hVTrue
      unfold klCheckValid klWitnessZ
      simp only [unpairBits_pairBits, Polynomial.eval_mul, Polynomial.eval_C,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hZLen, hVTrue⟩
  · -- Soundness: any circuit `encD` passing `U` witnesses `∀ y, |y| ≤ p₁(|x|) → R (pairBits x y) = true`!
    rintro ⟨encD, _, hUtrue⟩ y hy
    simp only [U, decide_eq_true_eq] at hUtrue
    have hy' : y.length < p₁.eval (unpairBits (pairBits x encD)).1.length + 1 := by
      simp only [unpairBits_pairBits]
      omega
    have hCheck := hUtrue ⟨y.length, hy'⟩ (listToVec y.length y)
    rw [ofFn_listToVec y rfl] at hCheck
    unfold klCheckValid at hCheck
    simp only [unpairBits_pairBits, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    exact (hSpecR (pairBits x y)).mpr
      ⟨klWitnessZ p₁ p₂ sPoly (pairBits (pairBits x encD) y), hCheck.1, hCheck.2⟩

/-- **Abstract Karp–Lipton Theorem (`SigmaP C 1 ⊆ HasPolyCircuits → PH C = SigmaP C 2`):**
For any `C : PolyPredClass`, if every language in `SigmaP C 1` has polynomial-size circuits
(`HasPolyCircuits`), then `SigmaP C 2 = PiP C 2`, every level `j ≥ 2` collapses to `SigmaP C 2`,
and **`PH C = SigmaP C 2`**. Recovering the standard concrete theorem requires instantiating `C`
with a concrete polynomial-time `PolyPredClass`. -/
theorem karp_lipton_ph_collapse (C : PolyPredClass)
    (hNP : SigmaP C 1 ⊆ HasPolyCircuits) :
    (∀ j ≥ 2, SigmaP C j = SigmaP C 2 ∧ PiP C j = SigmaP C 2) ∧ PH C = SigmaP C 2 :=
  ph_collapse_of_piP_subset_sigmaP C (by decide : 1 ≤ 2) (karp_lipton_pi2_subset_sigma2 C hNP)

/-- **Abstract Karp–Lipton Theorem (SAT Formulation):**
For any `C : PolyPredClass`, assuming the separate circuit NP-completeness hypothesis
`hComplete : IsCircuitNPComplete C SATLang` together with `HasPolyCircuits SATLang`, the
abstract polynomial hierarchy collapses to its second level: **`PH C = SigmaP C 2`**.
Note that the CNF search-to-decision construction in this file does not discharge `hComplete`;
recovering the standard concrete SAT formulation requires both a polynomial-time `PolyPredClass`
instance and a proof of `IsCircuitNPComplete C SATLang` for that instance. -/
theorem karp_lipton_of_sat_in_ppoly (C : PolyPredClass)
    (hComplete : IsCircuitNPComplete C SATLang)
    (hSAT : HasPolyCircuits SATLang) :
    (∀ j ≥ 2, SigmaP C j = SigmaP C 2 ∧ PiP C j = SigmaP C 2) ∧ PH C = SigmaP C 2 := by
  apply karp_lipton_ph_collapse C
  intro L hL
  exact hasPolyCircuits_of_circuitPolyRed (hComplete L hL) hSAT

end ComplexityTheory
