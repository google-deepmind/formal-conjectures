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

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Razborov–Rudich Natural Proofs Barrier

This file formalizes the Razborov–Rudich (1994/1997) Natural Proofs Barrier `[BARRIER]` in
Boolean circuit complexity:

1. **Truth-Table & Combinatorial Property Framework** (`TruthTable`, `finProb`, `IsUseful`,
   `IsApproxUseful`, `IsLarge`, `IsConstructive`, `IsNaturalProof`):
   Exact rational-valued uniform densities on `TruthTable n := (Fin n → Bool) → Bool` and the
   three axioms of a natural combinatorial property (usefulness, largeness, constructivity).
2. **Pseudorandom Function (PRF) Families & Distinguishing Advantage** (`PRFFamily`,
   `prfAcceptProb`, `distinguishAdvantage`, `IsPRFSecure`, `PRFFamily.InClass`):
   A keyed family of `n`-variable Boolean functions and its distinguishing advantage against
   any class `D` of truth-table distinguishers.
3. **Razborov–Rudich Main Barrier Theorems** (`natural_proof_breaks_prf`,
   `razborov_rudich_no_natural_proof`, `approx_natural_proof_breaks_prf`,
   `approx_razborov_rudich_no_natural_proof`, `useful_for_hard_function_impossible`):
   Any `(Easy, D, δ)`-natural property distinguishes every PRF family inside `Easy` from a
   uniformly random Boolean function with advantage at least `δ`, ruling out natural proofs
   (and even approximate / one-sided error natural proofs) whenever `(D, δ)`-secure PRFs
   exist in `Easy`.
4. **Asymptotic / Family-Level Barrier** (`PRFEnsemble`, `IsInfinitelyOftenNatural`,
   `asymptotic_razborov_rudich_barrier`):
   An infinitely-often natural proof family is incompatible with an eventually secure PRF
   ensemble inside the easy class.
5. **Self-Contained Boolean Circuits, Shannon Largeness & MCSP Non-Constructivity**
   (`SLGate`, `SLCircuitOfSize`, `SLCircuit`, `HasCircuitSize`, `card_hasCircuitSize_le`,
   `isHardCircuit`, `shannon_hardness_isUseful`, `shannon_hardness_isLarge`,
   `shannon_hardness_isLarge_half`, `shannon_hardness_not_constructive_of_prf`,
   `circuitDistinguishers`, `razborov_rudich_circuits`):
   A self-contained straight-line Boolean circuit model over `{const, NOT, AND, OR}`, an
   explicit circuit counting bound proving that exact circuit hardness (`isHardCircuit`) is
   useful and large (Shannon's counting argument), its non-constructivity under PRF security,
   and an end-to-end instantiation of the Razborov–Rudich barrier for concrete Boolean circuit
   distinguishers.

*References:*
- A. A. Razborov and S. Rudich, *Natural Proofs*, Proceedings of the 26th Annual ACM
  Symposium on Theory of Computing (STOC 1994), 204–213; Journal of Computer and System
  Sciences 55 (1997), no. 1, 24–35.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 23.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 1.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Truth Tables, Exact Finite Probabilities, and Natural Properties -/

/-- The truth table of an `n`-variable Boolean function `(Fin n → Bool) → Bool`. -/
abbrev TruthTable (n : ℕ) := (Fin n → Bool) → Bool

/-- There are exactly `2 ^ 2 ^ n` Boolean functions on `n` variables. -/
theorem card_truthTable (n : ℕ) : Fintype.card (TruthTable n) = 2 ^ 2 ^ n := by
  simp [TruthTable, Fintype.card_bool, Fintype.card_fin]

/-- Exact rational-valued uniform probability (density) of a Boolean predicate on a finite type. -/
def finProb {α : Type*} [Fintype α] (P : α → Bool) : ℚ :=
  ((Finset.univ.filter (fun x => P x = true)).card : ℚ) / (Fintype.card α : ℚ)

theorem finProb_nonneg {α : Type*} [Fintype α] (P : α → Bool) : 0 ≤ finProb P := by
  unfold finProb
  positivity

theorem finProb_le_one {α : Type*} [Fintype α] (P : α → Bool) : finProb P ≤ 1 := by
  unfold finProb
  by_cases h : Fintype.card α = 0
  · simp [h]
  · have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset α) (fun x => P x = true)

theorem finProb_congr {α : Type*} [Fintype α] {P Q : α → Bool} (h : ∀ x, P x = Q x) :
    finProb P = finProb Q := by
  unfold finProb
  have hEq : P = Q := funext h
  rw [hEq]

theorem finProb_eq_zero_of_forall_false {α : Type*} [Fintype α] {P : α → Bool}
    (h : ∀ x, P x = false) : finProb P = 0 := by
  unfold finProb
  have hEmpty : Finset.univ.filter (fun x => P x = true) = ∅ := by
    ext x
    simp [h x]
  simp [hEmpty]

theorem finProb_const_false {α : Type*} [Fintype α] :
    finProb (fun _ : α => false) = 0 :=
  finProb_eq_zero_of_forall_false (fun _ => rfl)

theorem finProb_const_true {α : Type*} [Fintype α] [Nonempty α] :
    finProb (fun _ : α => true) = 1 := by
  unfold finProb
  have hne : (Fintype.card α : ℚ) ≠ 0 := by positivity
  simp [hne]

theorem finProb_mono {α : Type*} [Fintype α] {P Q : α → Bool}
    (h : ∀ x, P x = true → Q x = true) : finProb P ≤ finProb Q := by
  unfold finProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

theorem finProb_not {α : Type*} [Fintype α] [Nonempty α] (P : α → Bool) :
    finProb (fun x => !P x) = 1 - finProb P := by
  unfold finProb
  have hne : (Fintype.card α : ℚ) ≠ 0 := by positivity
  have hDisj : Disjoint (Finset.univ.filter (fun x => (!P x) = true))
      (Finset.univ.filter (fun x => P x = true)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rw [hx₂] at hx₁
    exact Bool.false_ne_true hx₁
  have hUnion : (Finset.univ.filter (fun x => (!P x) = true)).disjUnion
      (Finset.univ.filter (fun x => P x = true)) hDisj = Finset.univ := by
    ext x
    cases hP : P x <;> simp [hP]
  have hAdd :
      (Finset.univ.filter (fun x => (!P x) = true)).card +
      (Finset.univ.filter (fun x => P x = true)).card = Fintype.card α := by
    rw [← Finset.card_disjUnion _ _ hDisj, hUnion, Finset.card_univ]
  have hAddQ :
      ((Finset.univ.filter (fun x => (!P x) = true)).card : ℚ) +
      ((Finset.univ.filter (fun x => P x = true)).card : ℚ) = (Fintype.card α : ℚ) := by
    exact_mod_cast hAdd
  have hSub :
      ((Finset.univ.filter (fun x => (!P x) = true)).card : ℚ) =
      (Fintype.card α : ℚ) - ((Finset.univ.filter (fun x => P x = true)).card : ℚ) := by
    linarith
  rw [hSub, sub_div, div_self hne]

theorem finProb_le_of_card_le {α : Type*} [Fintype α] (P : α → Bool) {m : ℕ}
    (hm : (Finset.univ.filter (fun x => P x = true)).card ≤ m) :
    finProb P ≤ (m : ℚ) / (Fintype.card α : ℚ) := by
  unfold finProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hm

/-- **Usefulness**: a combinatorial property `C` is useful against a complexity class `Easy`
if no function in `Easy` satisfies `C`. -/
def IsUseful {n : ℕ} (C : TruthTable n → Bool) (Easy : TruthTable n → Prop) : Prop :=
  ∀ f : TruthTable n, Easy f → C f = false

/-- **Approximate Usefulness**: at most an `η`-fraction of the functions in `Easy` satisfy `C`. -/
def IsApproxUseful {n : ℕ} (C : TruthTable n → Bool)
    (Easy : TruthTable n → Prop) [DecidablePred Easy] (η : ℚ) : Prop :=
  ((Finset.univ.filter (fun f : TruthTable n => Easy f ∧ C f = true)).card : ℚ) /
    ((Finset.univ.filter Easy).card : ℚ) ≤ η

/-- **Largeness**: at least a `δ`-fraction of all `n`-variable Boolean functions satisfy `C`. -/
def IsLarge {n : ℕ} (C : TruthTable n → Bool) (δ : ℚ) : Prop :=
  δ ≤ finProb C

/-- **Constructivity**: the truth-table property `C` belongs to the distinguisher class `D`
(e.g., circuits of size `≤ T(2^n)` acting on `2^n`-bit truth tables). -/
def IsConstructive {n : ℕ} (C : TruthTable n → Bool)
    (D : Set (TruthTable n → Bool)) : Prop :=
  C ∈ D

/-- **Natural Property (Natural Proof)**: a combinatorial property `C` that is simultaneously
useful against `Easy`, `δ`-large, and `D`-constructive. -/
def IsNaturalProof {n : ℕ} (C : TruthTable n → Bool)
    (Easy : TruthTable n → Prop) (D : Set (TruthTable n → Bool)) (δ : ℚ) : Prop :=
  IsUseful C Easy ∧ IsLarge C δ ∧ IsConstructive C D

theorem IsUseful.mono {n : ℕ} {C : TruthTable n → Bool}
    {Easy Easy' : TruthTable n → Prop}
    (h : IsUseful C Easy) (hSub : ∀ f, Easy' f → Easy f) : IsUseful C Easy' :=
  fun f hf => h f (hSub f hf)

theorem IsLarge.mono {n : ℕ} {C : TruthTable n → Bool} {δ δ' : ℚ}
    (h : IsLarge C δ) (hLe : δ' ≤ δ) : IsLarge C δ' :=
  le_trans hLe h

theorem IsConstructive.mono {n : ℕ} {C : TruthTable n → Bool}
    {D D' : Set (TruthTable n → Bool)}
    (h : IsConstructive C D) (hSub : D ⊆ D') : IsConstructive C D' :=
  hSub h

theorem IsNaturalProof.mono {n : ℕ} {C : TruthTable n → Bool}
    {Easy Easy' : TruthTable n → Prop}
    {D D' : Set (TruthTable n → Bool)} {δ δ' : ℚ}
    (h : IsNaturalProof C Easy D δ)
    (hEasy : ∀ f, Easy' f → Easy f) (hD : D ⊆ D') (hδ : δ' ≤ δ) :
    IsNaturalProof C Easy' D' δ' :=
  ⟨h.1.mono hEasy, h.2.1.mono hδ, h.2.2.mono hD⟩

/-- Exact usefulness implies `η`-approximate usefulness for any `η ≥ 0`. -/
theorem IsUseful.isApproxUseful {n : ℕ} {C : TruthTable n → Bool}
    {Easy : TruthTable n → Prop} [DecidablePred Easy] {η : ℚ}
    (hUse : IsUseful C Easy) (hη : 0 ≤ η) : IsApproxUseful C Easy η := by
  unfold IsApproxUseful
  have hEmpty : Finset.univ.filter (fun f : TruthTable n => Easy f ∧ C f = true) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro hf hC
    have := hUse f hf
    rw [this] at hC
    exact Bool.false_ne_true hC
  simp [hEmpty, hη]

/-- A useful property that accepts a target function `f` certifies `¬ Easy f`. -/
theorem not_easy_of_useful {n : ℕ} {C : TruthTable n → Bool}
    {Easy : TruthTable n → Prop} {f : TruthTable n}
    (hUse : IsUseful C Easy) (hf : C f = true) : ¬ Easy f := by
  intro hEasy
  have := hUse f hEasy
  rw [this] at hf
  exact Bool.false_ne_true hf

/-! ## Section 2: Pseudorandom Function (PRF) Families & Distinguishing Advantage -/

/-- A keyed family of `n`-variable Boolean functions indexed by a nonempty finite key space `K`. -/
structure PRFFamily (n : ℕ) (K : Type*) [Fintype K] [Nonempty K] where
  /-- Evaluate the PRF at key `k` to obtain an `n`-variable truth table. -/
  eval : K → TruthTable n

/-- The acceptance probability of a truth-table distinguisher `A` on a uniformly random key
of `prf`. -/
def prfAcceptProb {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : ℚ :=
  finProb (fun k => A (prf.eval k))

/-- The distinguishing advantage of a truth-table distinguisher `A` between `prf` and a
uniformly random `n`-variable Boolean function. -/
def distinguishAdvantage {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : ℚ :=
  |prfAcceptProb prf A - finProb A|

/-- A PRF family `prf` is `(D, ε)`-secure if no distinguisher in `D` achieves advantage `≥ ε`. -/
def IsPRFSecure {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (D : Set (TruthTable n → Bool)) (ε : ℚ) : Prop :=
  ∀ A ∈ D, distinguishAdvantage prf A < ε

/-- Every function in the PRF family belongs to the complexity class `Easy`. -/
def PRFFamily.InClass {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (Easy : TruthTable n → Prop) : Prop :=
  ∀ k : K, Easy (prf.eval k)

theorem prfAcceptProb_nonneg {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : 0 ≤ prfAcceptProb prf A :=
  finProb_nonneg _

theorem prfAcceptProb_le_one {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : prfAcceptProb prf A ≤ 1 :=
  finProb_le_one _

theorem prfAcceptProb_not {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) :
    prfAcceptProb prf (fun f => !A f) = 1 - prfAcceptProb prf A :=
  finProb_not (fun k => A (prf.eval k))

theorem distinguishAdvantage_nonneg {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : 0 ≤ distinguishAdvantage prf A :=
  abs_nonneg _

theorem distinguishAdvantage_le_one {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) : distinguishAdvantage prf A ≤ 1 := by
  unfold distinguishAdvantage
  rw [abs_le]
  have h1 := prfAcceptProb_nonneg prf A
  have h2 := prfAcceptProb_le_one prf A
  have h3 := finProb_nonneg A
  have h4 := finProb_le_one A
  constructor <;> linarith

/-- Negating a distinguisher leaves its distinguishing advantage unchanged. -/
theorem distinguishAdvantage_not {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K) (A : TruthTable n → Bool) :
    distinguishAdvantage prf (fun f => !A f) = distinguishAdvantage prf A := by
  unfold distinguishAdvantage
  rw [prfAcceptProb_not, finProb_not]
  have h : (1 - prfAcceptProb prf A) - (1 - finProb A) = -(prfAcceptProb prf A - finProb A) := by
    ring
  rw [h, abs_neg]

theorem IsPRFSecure.mono {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {prf : PRFFamily n K} {D D' : Set (TruthTable n → Bool)} {ε ε' : ℚ}
    (hSec : IsPRFSecure prf D ε) (hD : D' ⊆ D) (hε : ε ≤ ε') :
    IsPRFSecure prf D' ε' :=
  fun A hA => lt_of_lt_of_le (hSec A (hD hA)) hε

theorem PRFFamily.InClass.mono {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {prf : PRFFamily n K} {Easy Easy' : TruthTable n → Prop}
    (hIn : prf.InClass Easy) (hSub : ∀ f, Easy f → Easy' f) :
    prf.InClass Easy' :=
  fun k => hSub _ (hIn k)

/-- The perfectly uniform PRF family (sampling a uniformly random `n`-variable truth table)
has distinguishing advantage `0` against every distinguisher. -/
def uniformPRFFamily (n : ℕ) : PRFFamily n (TruthTable n) where
  eval := id

theorem distinguishAdvantage_uniformPRFFamily (n : ℕ) (A : TruthTable n → Bool) :
    distinguishAdvantage (uniformPRFFamily n) A = 0 := by
  simp [distinguishAdvantage, prfAcceptProb, uniformPRFFamily]

theorem isPRFSecure_uniformPRFFamily (n : ℕ) (D : Set (TruthTable n → Bool))
    {ε : ℚ} (hε : 0 < ε) : IsPRFSecure (uniformPRFFamily n) D ε := by
  intro A _
  rw [distinguishAdvantage_uniformPRFFamily]
  exact hε

/-! ## Section 3: Razborov–Rudich (1994/1997) Main Barrier Theorems -/

/-- **Razborov–Rudich Core Distinguisher Lemma**: Any combinatorial property `C` that is useful
against `Easy` and `δ`-large accepts every PRF in `Easy` with probability `0`, and therefore
distinguishes `prf` from a uniformly random Boolean function with advantage at least `δ`. -/
theorem natural_proof_breaks_prf {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {Easy : TruthTable n → Prop} {C : TruthTable n → Bool} {δ : ℚ}
    (prf : PRFFamily n K) (hIn : prf.InClass Easy)
    (hUse : IsUseful C Easy) (hLarge : IsLarge C δ) :
    prfAcceptProb prf C = 0 ∧ δ ≤ distinguishAdvantage prf C := by
  have hZero : prfAcceptProb prf C = 0 :=
    finProb_eq_zero_of_forall_false (fun k => hUse (prf.eval k) (hIn k))
  refine ⟨hZero, ?_⟩
  unfold distinguishAdvantage
  rw [hZero, zero_sub, abs_neg, abs_of_nonneg (finProb_nonneg C)]
  exact hLarge

/-- **Razborov–Rudich Natural Proofs Barrier (Finite Version)**:
If there exists a `(D, δ)`-secure PRF family inside `Easy`, then there is NO
`(Easy, D, δ)`-natural proof. -/
theorem razborov_rudich_no_natural_proof {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {Easy : TruthTable n → Prop} {D : Set (TruthTable n → Bool)} {δ : ℚ}
    (prf : PRFFamily n K) (hIn : prf.InClass Easy) (hSec : IsPRFSecure prf D δ) :
    ¬ ∃ C : TruthTable n → Bool, IsNaturalProof C Easy D δ := by
  rintro ⟨C, hUse, hLarge, hCons⟩
  have hAdv : δ ≤ distinguishAdvantage prf C :=
    (natural_proof_breaks_prf prf hIn hUse hLarge).2
  have hLt : distinguishAdvantage prf C < δ := hSec C hCons
  exact not_lt_of_ge hAdv hLt

/-- **Approximate Razborov–Rudich Distinguisher Lemma**:
If `C` accepts `prf` with probability at most `η` and is `δ`-large, then `C` distinguishes
`prf` from a uniformly random Boolean function with advantage at least `δ - η`. -/
theorem approx_natural_proof_breaks_prf {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {C : TruthTable n → Bool} {δ η : ℚ}
    (prf : PRFFamily n K)
    (hApprox : prfAcceptProb prf C ≤ η) (hLarge : IsLarge C δ) :
    δ - η ≤ distinguishAdvantage prf C := by
  unfold distinguishAdvantage
  have hSub : finProb C - prfAcceptProb prf C ≤ |prfAcceptProb prf C - finProb C| := by
    have := neg_le_abs (prfAcceptProb prf C - finProb C)
    linarith
  have hLe : δ - η ≤ finProb C - prfAcceptProb prf C := by
    unfold IsLarge at hLarge
    linarith
  exact le_trans hLe hSub

/-- **Generalized Razborov–Rudich Barrier for Approximate / One-Sided Error Natural Proofs**:
If `prf` is `(D, δ - η)`-secure, then no `D`-constructive `δ`-large property can accept `prf`
with probability at most `η`. -/
theorem approx_razborov_rudich_no_natural_proof {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {D : Set (TruthTable n → Bool)} {δ η : ℚ}
    (prf : PRFFamily n K) (hSec : IsPRFSecure prf D (δ - η)) :
    ¬ ∃ C : TruthTable n → Bool,
      prfAcceptProb prf C ≤ η ∧ IsLarge C δ ∧ IsConstructive C D := by
  rintro ⟨C, hApprox, hLarge, hCons⟩
  have hAdv : δ - η ≤ distinguishAdvantage prf C :=
    approx_natural_proof_breaks_prf prf hApprox hLarge
  have hLt : distinguishAdvantage prf C < δ - η := hSec C hCons
  exact not_lt_of_ge hAdv hLt

/-- The uniform PRF family over a nonempty decidable class `Easy`: sampling uniformly from
`{ f : TruthTable n // Easy f }`. -/
def uniformOnClass {n : ℕ} (Easy : TruthTable n → Prop) [DecidablePred Easy]
    [Nonempty { f : TruthTable n // Easy f }] :
    PRFFamily n { f : TruthTable n // Easy f } where
  eval := Subtype.val

theorem uniformOnClass_inClass {n : ℕ} (Easy : TruthTable n → Prop) [DecidablePred Easy]
    [Nonempty { f : TruthTable n // Easy f }] :
    (uniformOnClass Easy).InClass Easy :=
  fun k => k.property

theorem prfAcceptProb_uniformOnClass {n : ℕ} (Easy : TruthTable n → Prop) [DecidablePred Easy]
    [Nonempty { f : TruthTable n // Easy f }] (C : TruthTable n → Bool) :
    prfAcceptProb (uniformOnClass Easy) C =
      ((Finset.univ.filter (fun f : TruthTable n => Easy f ∧ C f = true)).card : ℚ) /
        ((Finset.univ.filter Easy).card : ℚ) := by
  unfold prfAcceptProb finProb uniformOnClass
  congr 1
  · congr 1
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨k.property, hk⟩
    · intro k₁ _ k₂ _ h
      exact Subtype.ext h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact ⟨⟨f, hf.1⟩, by simp [hf.2], rfl⟩
  · congr 1
    exact Fintype.card_subtype Easy

/-- **Approximate Natural Proof Barrier for `IsApproxUseful`**:
If the uniform distribution on `Easy` is `(D, δ - η)`-secure, then no `D`-constructive
`δ`-large property can be `η`-approximately useful against `Easy`. -/
theorem approx_razborov_rudich_of_isApproxUseful {n : ℕ}
    (Easy : TruthTable n → Prop) [DecidablePred Easy]
    [Nonempty { f : TruthTable n // Easy f }]
    {D : Set (TruthTable n → Bool)} {δ η : ℚ}
    (hSec : IsPRFSecure (uniformOnClass Easy) D (δ - η)) :
    ¬ ∃ C : TruthTable n → Bool,
      IsApproxUseful C Easy η ∧ IsLarge C δ ∧ IsConstructive C D := by
  rintro ⟨C, hApprox, hLarge, hCons⟩
  have hAccept : prfAcceptProb (uniformOnClass Easy) C ≤ η := by
    rw [prfAcceptProb_uniformOnClass]
    exact hApprox
  exact approx_razborov_rudich_no_natural_proof (uniformOnClass Easy) hSec
    ⟨C, hAccept, hLarge, hCons⟩

/-- **No Natural Lower-Bound Separation Corollary**:
If `Easy` contains a `(D, δ)`-secure PRF family, then for every target Boolean function `f`,
no `(Easy, D, δ)`-natural proof can accept `f` (and hence no natural proof can certify
`¬ Easy f`). -/
theorem useful_for_hard_function_impossible {n : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {Easy : TruthTable n → Prop} {D : Set (TruthTable n → Bool)} {δ : ℚ}
    (prf : PRFFamily n K) (hIn : prf.InClass Easy) (hSec : IsPRFSecure prf D δ)
    (f : TruthTable n) :
    ¬ ∃ C : TruthTable n → Bool, IsNaturalProof C Easy D δ ∧ C f = true := by
  rintro ⟨C, hNat, _⟩
  exact razborov_rudich_no_natural_proof prf hIn hSec ⟨C, hNat⟩

/-! ## Section 4: Asymptotic / Family-Level Razborov–Rudich Barrier -/

/-- An asymptotic ensemble of PRF families indexed by input length `n : ℕ`. -/
structure PRFEnsemble (K : ℕ → Type*) [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] where
  /-- The `n`-variable PRF family at input length `n`. -/
  family : ∀ n, PRFFamily n (K n)

/-- Every family in the PRF ensemble lies in `Easy n` for all `n`. -/
def PRFEnsemble.InClass {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (ens : PRFEnsemble K) (Easy : ∀ n, TruthTable n → Prop) : Prop :=
  ∀ n, (ens.family n).InClass (Easy n)

/-- The PRF ensemble eventually lies in `Easy n` for all sufficiently large `n`. -/
def PRFEnsemble.EventuallyInClass {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (ens : PRFEnsemble K) (Easy : ∀ n, TruthTable n → Prop) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (ens.family n).InClass (Easy n)

theorem PRFEnsemble.InClass.eventuallyInClass {K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {ens : PRFEnsemble K} {Easy : ∀ n, TruthTable n → Prop}
    (h : ens.InClass Easy) : ens.EventuallyInClass Easy :=
  ⟨0, fun n _ => h n⟩

/-- The PRF ensemble is eventually `(D, δ)`-secure: for all sufficiently large `n`,
`ens.family n` is `(D n, δ n)`-secure. -/
def PRFEnsemble.IsEventuallySecure {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (ens : PRFEnsemble K) (D : ∀ n, Set (TruthTable n → Bool)) (δ : ℕ → ℚ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, IsPRFSecure (ens.family n) (D n) (δ n)

/-- A family of combinatorial properties `C` is infinitely often `(Easy, D, δ)`-natural if
for arbitrarily large `n`, `C n` is an `(Easy n, D n, δ n)`-natural proof. -/
def IsInfinitelyOftenNatural (C : ∀ n, TruthTable n → Bool)
    (Easy : ∀ n, TruthTable n → Prop)
    (D : ∀ n, Set (TruthTable n → Bool)) (δ : ℕ → ℚ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, IsNaturalProof (C n) (Easy n) (D n) (δ n)

/-- A family of combinatorial properties `C` is eventually `(Easy, D, δ)`-natural. -/
def IsEventuallyNatural (C : ∀ n, TruthTable n → Bool)
    (Easy : ∀ n, TruthTable n → Prop)
    (D : ∀ n, Set (TruthTable n → Bool)) (δ : ℕ → ℚ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, IsNaturalProof (C n) (Easy n) (D n) (δ n)

theorem IsEventuallyNatural.isInfinitelyOftenNatural {C : ∀ n, TruthTable n → Bool}
    {Easy : ∀ n, TruthTable n → Prop}
    {D : ∀ n, Set (TruthTable n → Bool)} {δ : ℕ → ℚ}
    (h : IsEventuallyNatural C Easy D δ) : IsInfinitelyOftenNatural C Easy D δ := by
  rcases h with ⟨N₀, hN₀⟩
  intro N
  exact ⟨max N N₀, le_max_left N N₀, hN₀ _ (le_max_right N N₀)⟩

/-- **Asymptotic Razborov–Rudich Natural Proofs Barrier**:
An infinitely-often `(Easy, D, δ)`-natural proof family is incompatible with an eventually
`(D, δ)`-secure PRF ensemble that eventually lies in `Easy`. -/
theorem asymptotic_razborov_rudich_barrier
    {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {Easy : ∀ n, TruthTable n → Prop}
    {D : ∀ n, Set (TruthTable n → Bool)}
    {δ : ℕ → ℚ}
    (ens : PRFEnsemble K)
    (hIn : ens.EventuallyInClass Easy)
    (hSec : ens.IsEventuallySecure D δ) :
    ¬ ∃ C : ∀ n, TruthTable n → Bool, IsInfinitelyOftenNatural C Easy D δ := by
  rintro ⟨C, hIO⟩
  rcases hIn with ⟨N₁, hN₁⟩
  rcases hSec with ⟨N₂, hN₂⟩
  rcases hIO (max N₁ N₂) with ⟨n, hn, hNat⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  exact razborov_rudich_no_natural_proof (ens.family n) (hN₁ n hn₁) (hN₂ n hn₂) ⟨C n, hNat⟩

/-! ## Section 5: Self-Contained Straight-Line Boolean Circuits & Shannon Largeness -/

/-- A single Boolean gate over `{const, NOT, AND, OR}` reading from `w` available wires. -/
inductive SLGate (w : ℕ) where
  | const (b : Bool) : SLGate w
  | not (i : Fin w) : SLGate w
  | and (i j : Fin w) : SLGate w
  | or (i j : Fin w) : SLGate w
  deriving DecidableEq

/-- Evaluate a single gate on a wire assignment `wires : Fin w → Bool`. -/
def SLGate.eval {w : ℕ} (g : SLGate w) (wires : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .not i => !wires i
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j

/-- Explicit equivalence exhibiting `SLGate w` as a finite disjoint union of simple types. -/
def slGateEquiv (w : ℕ) :
    SLGate w ≃ (Bool ⊕ Fin w) ⊕ (Fin w × Fin w ⊕ Fin w × Fin w) where
  toFun
    | .const b => Sum.inl (Sum.inl b)
    | .not i => Sum.inl (Sum.inr i)
    | .and i j => Sum.inr (Sum.inl (i, j))
    | .or i j => Sum.inr (Sum.inr (i, j))
  invFun
    | Sum.inl (Sum.inl b) => .const b
    | Sum.inl (Sum.inr i) => .not i
    | Sum.inr (Sum.inl (i, j)) => .and i j
    | Sum.inr (Sum.inr (i, j)) => .or i j
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with (b | i) | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

instance instFintypeSLGate (w : ℕ) : Fintype (SLGate w) :=
  Fintype.ofEquiv _ (slGateEquiv w).symm

theorem card_slGate (w : ℕ) : Fintype.card (SLGate w) = 2 + w + 2 * w ^ 2 := by
  rw [Fintype.card_congr (slGateEquiv w)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- A straight-line Boolean circuit on `n` input wires with exactly `k` internal gates.
Wires `0, ..., n - 1` carry the `n` inputs; gate `j : Fin k` produces wire `n + j` from
the `n + j` previously available wires; `output : Fin (n + k)` selects the output wire. -/
structure SLCircuitOfSize (n k : ℕ) where
  /-- The sequence of `k` gates, where gate `j` reads from wires `0, ..., n + j - 1`. -/
  gates : ∀ j : Fin k, SLGate (n + j.val)
  /-- The designated output wire. -/
  output : Fin (n + k)
  deriving DecidableEq

/-- Explicit equivalence for `SLCircuitOfSize n k` to derive its `Fintype` instance and size. -/
def slCircuitOfSizeEquiv (n k : ℕ) :
    SLCircuitOfSize n k ≃ (∀ j : Fin k, SLGate (n + j.val)) × Fin (n + k) where
  toFun c := (c.gates, c.output)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSLCircuitOfSize (n k : ℕ) : Fintype (SLCircuitOfSize n k) :=
  Fintype.ofEquiv _ (slCircuitOfSizeEquiv n k).symm

/-- Evaluate the first `n + m` wires of a straight-line gate sequence on input `x`. -/
def evalSLWires {n k : ℕ} (gates : ∀ j : Fin k, SLGate (n + j.val))
    (x : Fin n → Bool) : (m : ℕ) → (hm : m ≤ k) → Fin (n + m) → Bool
  | 0, _, i => x (i.cast (Nat.add_zero n))
  | m + 1, hm, i =>
    if h : i.val < n + m then
      evalSLWires gates x m (Nat.le_of_succ_le hm) ⟨i.val, h⟩
    else
      (gates ⟨m, hm⟩).eval (evalSLWires gates x m (Nat.le_of_succ_le hm))

/-- Evaluate a size-`k` straight-line Boolean circuit on input `x`. -/
def SLCircuitOfSize.eval {n k : ℕ} (c : SLCircuitOfSize n k) : TruthTable n :=
  fun x => evalSLWires c.gates x k le_rfl c.output

/-- Pad a size-`k` straight-line circuit to size `s ≥ k` by appending dummy constant gates. -/
def SLCircuitOfSize.pad {n k s : ℕ} (c : SLCircuitOfSize n k) (hk : k ≤ s) :
    SLCircuitOfSize n s where
  gates j := if h : j.val < k then c.gates ⟨j.val, h⟩ else .const false
  output := ⟨c.output.val, Nat.lt_of_lt_of_le c.output.isLt (Nat.add_le_add_left hk n)⟩

private lemma evalSLWires_pad_le {n k s : ℕ} (c : SLCircuitOfSize n k) (hk : k ≤ s)
    (x : Fin n → Bool) :
    ∀ (m : ℕ) (hmk : m ≤ k) (hms : m ≤ s),
      evalSLWires (c.pad hk).gates x m hms = evalSLWires c.gates x m hmk
  | 0, _, _ => by
    funext i
    rfl
  | m + 1, hmk, hms => by
    funext i
    simp only [evalSLWires]
    split_ifs with h
    · have ih := evalSLWires_pad_le c hk x m (Nat.le_of_succ_le hmk) (Nat.le_of_succ_le hms)
      exact congrFun ih ⟨i.val, h⟩
    · have hmLt : m < k := hmk
      have hGate : (c.pad hk).gates ⟨m, hms⟩ = c.gates ⟨m, hmLt⟩ := by
        simp [SLCircuitOfSize.pad, hmLt]
      rw [hGate, evalSLWires_pad_le c hk x m (Nat.le_of_succ_le hmk) (Nat.le_of_succ_le hms)]

private lemma evalSLWires_pad_ge {n k s : ℕ} (c : SLCircuitOfSize n k) (hk : k ≤ s)
    (x : Fin n → Bool) :
    ∀ (m : ℕ), k ≤ m → ∀ (hms : m ≤ s) (i : Fin (n + m)) (hi : i.val < n + k),
      evalSLWires (c.pad hk).gates x m hms i = evalSLWires c.gates x k le_rfl ⟨i.val, hi⟩
  | 0, hkm, hms, i, hi => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    have hEq := evalSLWires_pad_le c hk x 0 le_rfl hms
    exact congrFun hEq i
  | m + 1, hkm, hms, i, hi => by
    by_cases hEq : k = m + 1
    · subst hEq
      have hW := evalSLWires_pad_le c hk x (m + 1) le_rfl hms
      exact congrFun hW i
    · have hkm' : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm hEq)
      have hi' : i.val < n + m := Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hkm' n)
      simp only [evalSLWires, hi', ↓reduceDIte]
      exact evalSLWires_pad_ge c hk x m hkm' (Nat.le_of_succ_le hms) ⟨i.val, hi'⟩ hi

theorem SLCircuitOfSize.eval_pad {n k s : ℕ} (c : SLCircuitOfSize n k) (hk : k ≤ s) :
    (c.pad hk).eval = c.eval := by
  funext x
  exact evalSLWires_pad_ge c hk x s hk le_rfl (c.pad hk).output c.output.isLt

/-- A straight-line Boolean circuit on `n` inputs of arbitrary gate count `size`. -/
structure SLCircuit (n : ℕ) where
  /-- The number of gates in the circuit. -/
  size : ℕ
  /-- The underlying size-`size` circuit. -/
  body : SLCircuitOfSize n size

/-- Evaluate a straight-line Boolean circuit on `n` inputs. -/
def SLCircuit.eval {n : ℕ} (c : SLCircuit n) : TruthTable n :=
  c.body.eval

/-- The Boolean function `f : TruthTable n` can be computed by a straight-line Boolean circuit
of size at most `s`. -/
def HasCircuitSize (n s : ℕ) (f : TruthTable n) : Prop :=
  ∃ c : SLCircuit n, c.size ≤ s ∧ c.eval = f

theorem hasCircuitSize_iff_exists_ofSize (n s : ℕ) (f : TruthTable n) :
    HasCircuitSize n s f ↔ ∃ c : SLCircuitOfSize n s, c.eval = f := by
  constructor
  · rintro ⟨⟨k, body⟩, hk, hEval⟩
    refine ⟨body.pad hk, ?_⟩
    rw [SLCircuitOfSize.eval_pad]
    exact hEval
  · rintro ⟨c, hEval⟩
    exact ⟨⟨s, c⟩, le_rfl, hEval⟩

instance instDecidableHasCircuitSize (n s : ℕ) (f : TruthTable n) :
    Decidable (HasCircuitSize n s f) :=
  decidable_of_iff (∃ c : SLCircuitOfSize n s, c.eval = f)
    (hasCircuitSize_iff_exists_ofSize n s f).symm

theorem HasCircuitSize.mono {n s₁ s₂ : ℕ} {f : TruthTable n}
    (h : HasCircuitSize n s₁ f) (hs : s₁ ≤ s₂) : HasCircuitSize n s₂ f := by
  rcases h with ⟨c, hLe, hEval⟩
  exact ⟨c, le_trans hLe hs, hEval⟩

/-- Every constant `n`-variable Boolean function is computed by a 1-gate circuit. -/
theorem hasCircuitSize_const (n : ℕ) (b : Bool) :
    HasCircuitSize n 1 (fun _ => b) := by
  refine ⟨⟨1, ⟨fun _ => .const b, ⟨n, Nat.lt_succ_self n⟩⟩⟩, le_rfl, ?_⟩
  funext x
  simp [SLCircuit.eval, SLCircuitOfSize.eval, evalSLWires, SLGate.eval]

/-- Every input projection `x ↦ x i` is computed by a 0-gate circuit. -/
theorem hasCircuitSize_var {n : ℕ} (i : Fin n) :
    HasCircuitSize n 0 (fun x => x i) := by
  refine ⟨⟨0, ⟨fun j => Fin.elim0 j, i.cast (Nat.add_zero n).symm⟩⟩, le_rfl, ?_⟩
  funext x
  simp [SLCircuit.eval, SLCircuitOfSize.eval, evalSLWires]

/-- Explicit upper bound on the number of `n`-input Boolean functions computable by straight-line
circuits of size at most `s`. -/
def circuitCountBound (n s : ℕ) : ℕ :=
  (2 * (n + s) ^ 2) ^ s * (n + s)

theorem card_slCircuitOfSize_le (n s : ℕ) :
    Fintype.card (SLCircuitOfSize n s) ≤ circuitCountBound n s := by
  unfold circuitCountBound
  rw [Fintype.card_congr (slCircuitOfSizeEquiv n s)]
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  calc
    ∏ j : Fin s, Fintype.card (SLGate (n + j.val))
      ≤ ∏ _j : Fin s, (2 * (n + s) ^ 2) := by
        apply Finset.prod_le_prod'
        intro j _
        rw [card_slGate]
        have hj : n + j.val + 1 ≤ n + s := by omega
        have h1 : 2 + (n + j.val) + 2 * (n + j.val) ^ 2 ≤ 2 * (n + j.val + 1) ^ 2 := by
          nlinarith
        have h2 : (n + j.val + 1) ^ 2 ≤ (n + s) ^ 2 := Nat.pow_le_pow_left hj 2
        nlinarith
    _ = (2 * (n + s) ^ 2) ^ s := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Circuit Counting Bound**: At most `circuitCountBound n s = (2 * (n + s)^2)^s * (n + s)`
truth tables on `n` variables have circuit size at most `s`. -/
theorem card_hasCircuitSize_le (n s : ℕ) :
    (Finset.univ.filter (fun f : TruthTable n => HasCircuitSize n s f)).card ≤
      circuitCountBound n s := by
  have hSub :
      Finset.univ.filter (fun f : TruthTable n => HasCircuitSize n s f) ⊆
        Finset.univ.image (SLCircuitOfSize.eval (n := n) (k := s)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rcases (hasCircuitSize_iff_exists_ofSize n s f).mp hf with ⟨c, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  calc
    (Finset.univ.filter (fun f : TruthTable n => HasCircuitSize n s f)).card
      ≤ (Finset.univ.image (SLCircuitOfSize.eval (n := n) (k := s))).card :=
        Finset.card_le_card hSub
    _ ≤ (Finset.univ : Finset (SLCircuitOfSize n s)).card := Finset.card_image_le
    _ = Fintype.card (SLCircuitOfSize n s) := Finset.card_univ
    _ ≤ circuitCountBound n s := card_slCircuitOfSize_le n s

/-- The exact circuit-hardness combinatorial property (complement of MCSP): returns `true` iff
`f` has NO straight-line Boolean circuit of size at most `s`. -/
def isHardCircuit (n s : ℕ) (f : TruthTable n) : Bool :=
  !decide (HasCircuitSize n s f)

/-- Exact circuit hardness `isHardCircuit n s` is trivially useful against `HasCircuitSize n s`. -/
theorem shannon_hardness_isUseful (n s : ℕ) :
    IsUseful (isHardCircuit n s) (HasCircuitSize n s) := by
  intro f hf
  simp [isHardCircuit, hf]

/-- **Shannon Counting Lower Bound on Density of Hard Functions**:
At least a `1 - circuitCountBound n s / 2^(2^n)` fraction of all `n`-variable Boolean functions
have circuit size strictly greater than `s`. -/
theorem shannon_hardness_finProb_ge (n s : ℕ) :
    1 - (circuitCountBound n s : ℚ) / (2 ^ 2 ^ n : ℚ) ≤ finProb (isHardCircuit n s) := by
  have hNot : finProb (isHardCircuit n s) =
      1 - finProb (fun f : TruthTable n => decide (HasCircuitSize n s f)) :=
    finProb_not (fun f : TruthTable n => decide (HasCircuitSize n s f))
  rw [hNot]
  have hEasy :
      finProb (fun f : TruthTable n => decide (HasCircuitSize n s f)) ≤
        (circuitCountBound n s : ℚ) / (2 ^ 2 ^ n : ℚ) := by
    have hLe := finProb_le_of_card_le (fun f : TruthTable n => decide (HasCircuitSize n s f))
      (m := circuitCountBound n s) (by
        have hEq :
            Finset.univ.filter (fun f : TruthTable n => decide (HasCircuitSize n s f) = true) =
              Finset.univ.filter (fun f : TruthTable n => HasCircuitSize n s f) := by
          ext f
          simp
        rw [hEq]
        exact card_hasCircuitSize_le n s)
    rw [card_truthTable n] at hLe
    exact_mod_cast hLe
  linarith

/-- **Shannon Hardness Is Large**: whenever `circuitCountBound n s / 2^(2^n) ≤ ε`, the property
`isHardCircuit n s` is `(1 - ε)`-large. -/
theorem shannon_hardness_isLarge {n s : ℕ} {ε : ℚ}
    (h : (circuitCountBound n s : ℚ) / (2 ^ 2 ^ n : ℚ) ≤ ε) :
    IsLarge (isHardCircuit n s) (1 - ε) := by
  unfold IsLarge
  have := shannon_hardness_finProb_ge n s
  linarith

/-- **Shannon Hardness Is `1/2`-Large**: whenever `circuitCountBound n s ≤ 2 ^ (2 ^ n - 1)`,
at least half of all `n`-variable Boolean functions require circuit size `> s`. -/
theorem shannon_hardness_isLarge_half {n s : ℕ}
    (h : circuitCountBound n s ≤ 2 ^ (2 ^ n - 1)) :
    IsLarge (isHardCircuit n s) (1 / 2) := by
  have hHalf : (circuitCountBound n s : ℚ) / (2 ^ 2 ^ n : ℚ) ≤ 1 / 2 := by
    have hPos : (0 : ℚ) < (2 ^ 2 ^ n : ℚ) := by positivity
    rw [div_le_div_iff₀ hPos (by norm_num : (0 : ℚ) < 2)]
    have hPow : 2 * 2 ^ (2 ^ n - 1) = 2 ^ 2 ^ n := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      calc
        2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n - 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (2 ^ n - 1 + 1) := (Nat.pow_succ 2 (2 ^ n - 1)).symm
        _ = 2 ^ 2 ^ n := by rw [Nat.sub_add_cancel h1]
    have hNat : circuitCountBound n s * 2 ≤ 2 ^ 2 ^ n := by
      calc
        circuitCountBound n s * 2 ≤ 2 ^ (2 ^ n - 1) * 2 := Nat.mul_le_mul_right 2 h
        _ = 2 * 2 ^ (2 ^ n - 1) := Nat.mul_comm _ _
        _ = 2 ^ 2 ^ n := hPow
    have hQ : (circuitCountBound n s : ℚ) * 2 ≤ (2 ^ 2 ^ n : ℚ) := by
      exact_mod_cast hNat
    linarith
  have hL := shannon_hardness_isLarge hHalf
  norm_num at hL
  exact hL

/-- **Shannon's Existence Theorem**: whenever `circuitCountBound n s < 2 ^ 2 ^ n`, there exists
an `n`-variable Boolean function with straight-line circuit size strictly greater than `s`. -/
theorem exists_hard_function {n s : ℕ} (h : circuitCountBound n s < 2 ^ 2 ^ n) :
    ∃ f : TruthTable n, ¬ HasCircuitSize n s f := by
  have hPos : 0 < finProb (isHardCircuit n s) := by
    have hGe := shannon_hardness_finProb_ge n s
    have hLt : (circuitCountBound n s : ℚ) / (2 ^ 2 ^ n : ℚ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℚ) < (2 ^ 2 ^ n : ℚ))]
      exact_mod_cast h
    linarith
  by_contra hNone
  have hZero : finProb (isHardCircuit n s) = 0 :=
    finProb_eq_zero_of_forall_false (fun f => by
      have hf : HasCircuitSize n s f := Classical.not_not.mp (fun hNot => hNone ⟨f, hNot⟩)
      simp [isHardCircuit, hf])
  linarith

/-- **MCSP / Circuit-Hardness Non-Constructivity under PRFs**:
If `HasCircuitSize n s` contains a `(D, δ)`-secure PRF family and `isHardCircuit n s` is
`δ`-large, then `isHardCircuit n s` CANNOT be `D`-constructive. -/
theorem shannon_hardness_not_constructive_of_prf
    {n s : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {D : Set (TruthTable n → Bool)} {δ : ℚ}
    (prf : PRFFamily n K)
    (hIn : prf.InClass (HasCircuitSize n s))
    (hSec : IsPRFSecure prf D δ)
    (hLarge : IsLarge (isHardCircuit n s) δ) :
    ¬ IsConstructive (isHardCircuit n s) D := by
  intro hCons
  exact razborov_rudich_no_natural_proof prf hIn hSec
    ⟨isHardCircuit n s, shannon_hardness_isUseful n s, hLarge, hCons⟩

/-- Corollary combining Shannon's `1/2`-largeness bound with PRF security:
under a `(D, 1/2)`-secure PRF in `HasCircuitSize n s` with `circuitCountBound n s ≤ 2^(2^n - 1)`,
exact circuit hardness `isHardCircuit n s` is not in `D`. -/
theorem shannon_hardness_not_constructive_half
    {n s : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {D : Set (TruthTable n → Bool)}
    (prf : PRFFamily n K)
    (hIn : prf.InClass (HasCircuitSize n s))
    (hSec : IsPRFSecure prf D (1 / 2))
    (hBound : circuitCountBound n s ≤ 2 ^ (2 ^ n - 1)) :
    ¬ IsConstructive (isHardCircuit n s) D :=
  shannon_hardness_not_constructive_of_prf prf hIn hSec (shannon_hardness_isLarge_half hBound)

/-! ### Concrete Boolean Circuit Distinguishers on Truth Tables -/

/-- Canonical bijection between `n`-bit inputs `Fin n → Bool` and bit indices `Fin (2 ^ n)`
in a truth table, constructed via `Fintype.equivFin (Fin n → Bool)`. -/
noncomputable def truthTableInputEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans
    (finCongr (by simp [Fintype.card_bool, Fintype.card_fin]))

/-- Encode a truth table `f : TruthTable n` as a `2 ^ n`-bit input vector. -/
noncomputable def truthTableToBits {n : ℕ} (f : TruthTable n) : Fin (2 ^ n) → Bool :=
  fun i => f ((truthTableInputEquiv n).symm i)

/-- The concrete class of truth-table distinguishers computable by straight-line Boolean circuits
of size at most `T` acting on the `2 ^ n`-bit truth table of `f`. -/
def circuitDistinguishers (n T : ℕ) : Set (TruthTable n → Bool) :=
  { A | ∃ c : SLCircuit (2 ^ n), c.size ≤ T ∧ ∀ f : TruthTable n, A f = c.eval (truthTableToBits f) }

theorem circuitDistinguishers_mono {n T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    circuitDistinguishers n T₁ ⊆ circuitDistinguishers n T₂ := by
  rintro A ⟨c, hc, hEval⟩
  exact ⟨c, le_trans hc h, hEval⟩

/-- **End-to-End Razborov–Rudich Barrier for Concrete Boolean Circuits**:
If there exists a PRF family computable by straight-line circuits of size `≤ s` that is
`(circuitDistinguishers n T, δ)`-secure against truth-table circuits of size `≤ T`, then no
`δ`-large property computable by a truth-table circuit of size `≤ T` can be useful against
`HasCircuitSize n s`. -/
theorem razborov_rudich_circuits
    {n s T : ℕ} {K : Type*} [Fintype K] [Nonempty K] {δ : ℚ}
    (prf : PRFFamily n K)
    (hIn : prf.InClass (HasCircuitSize n s))
    (hSec : IsPRFSecure prf (circuitDistinguishers n T) δ) :
    ¬ ∃ C : TruthTable n → Bool,
      IsNaturalProof C (HasCircuitSize n s) (circuitDistinguishers n T) δ :=
  razborov_rudich_no_natural_proof prf hIn hSec

/-- **End-to-End MCSP Lower Bound from Circuit PRFs**:
If `HasCircuitSize n s` contains a PRF family secure against truth-table circuits of size `≤ T`
with advantage `< 1/2`, and `circuitCountBound n s ≤ 2^(2^n - 1)`, then exact circuit hardness
`isHardCircuit n s` cannot be computed by any truth-table circuit of size `≤ T`. -/
theorem shannon_hardness_not_circuit_constructive
    {n s T : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (prf : PRFFamily n K)
    (hIn : prf.InClass (HasCircuitSize n s))
    (hSec : IsPRFSecure prf (circuitDistinguishers n T) (1 / 2))
    (hBound : circuitCountBound n s ≤ 2 ^ (2 ^ n - 1)) :
    isHardCircuit n s ∉ circuitDistinguishers n T :=
  shannon_hardness_not_constructive_half prf hIn hSec hBound

/-- **End-to-End Asymptotic Razborov–Rudich Barrier for Concrete Boolean Circuits**:
An eventually `(circuitDistinguishers n (T n), δ n)`-secure PRF ensemble computable by circuits
of size `≤ s n` rules out any infinitely-often natural proof against `HasCircuitSize n (s n)`
whose constructivity lies in `circuitDistinguishers n (T n)`. -/
theorem asymptotic_razborov_rudich_circuits
    {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {s T : ℕ → ℕ} {δ : ℕ → ℚ}
    (ens : PRFEnsemble K)
    (hIn : ens.EventuallyInClass (fun n => HasCircuitSize n (s n)))
    (hSec : ens.IsEventuallySecure (fun n => circuitDistinguishers n (T n)) δ) :
    ¬ ∃ C : ∀ n, TruthTable n → Bool,
      IsInfinitelyOftenNatural C (fun n => HasCircuitSize n (s n))
        (fun n => circuitDistinguishers n (T n)) δ :=
  asymptotic_razborov_rudich_barrier ens hIn hSec

end ComplexityTheory
