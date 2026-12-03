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

public import Mathlib.Computability.PartrecCode
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Computability.RE
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Abstract Complexity Theory: Blum Axioms, Borodin–Trakhtenbrot Gap, Relatedness & Rabin–Blum

This file formalizes the core machine-independent theorems of Blum's (1967) abstract
complexity theory directly over Mathlib's acceptable numbering `Nat.Partrec.Code`:

1. `BlumMeasure` & `evalnBlumMeasure`: Blum's two axioms instantiated concretely on
   Mathlib's `Nat.Partrec.Code.evaln` step-indexed fuel.
2. `borodin_gap_theorem`: A variant of Borodin's Corollary 3.8 (Borodin–Trakhtenbrot Gap
   Theorem, 1964/1972) via Asperti's bounded pigeonhole search (§5.1) — for any Blum measure
   `M`, any total computable stretch `g` with `∀ k, k ≤ g k`, and any total computable floor
   `r`, there exists a total computable bound `t` with `∀ x, r x ≤ t x` such that for each
   program, its cost avoids `(t x, g (t x)]` for all sufficiently large `x`, yielding
   `BlumIndexClass M t = BlumIndexClass M (g ∘ t)` and `BlumClass M t = BlumClass M (g ∘ t)`.
   (Compared to Borodin 1972, p. 166 and Corollary 3.8—where the paragraph immediately before
   Corollary 3.8 already shows how to impose the floor `t(n) > r(n)` while keeping the witness
   increasing—this Lean theorem makes the floor `∀ x, r x ≤ t x` explicit and drops the
   requirement that the witness `t` be increasing; also, §2 Definition 2.4 restricts index classes
   to everywhere-halting programs, whereas `BlumIndexClass` admits programs halting on all
   sufficiently large inputs.)
3. `blum_recursive_relatedness`: Blum's Recursive Relatedness Theorem (1967, Theorem 3) —
   any two Blum complexity measures on `Nat.Partrec.Code` bound each other via a single
   computable function `r : ℕ → ℕ → ℕ` almost everywhere.
4. `exists_arbitrarily_hard_bool`: Rabin–Blum's (1960/1967) theorem — for every computable
   bound `f`, there exists a computable `0–1` function whose cost exceeds `f` almost
   everywhere under *every* program computing it.

*References:*
- Manuel Blum. *A machine-independent theory of the complexity of recursive functions*.
  Journal of the ACM, 14(2):322–336, 1967.
- Allan Borodin. *Computational complexity and the existence of complexity gaps*.
  Journal of the ACM, 19(1):158–174, 1972.
- Boris A. Trakhtenbrot. *Complexity of Algorithms and Computations*. Novosibirsk, 1967.
- Michael O. Rabin. *Degree of difficulty of computing a function and a partial ordering
  of recursive sets*. Technical Report No. 2, Hebrew University, 1960.
- Andrea Asperti. *Reverse complexity*. Journal of Automated Reasoning, 55(4):373–388, 2015.
-/

@[expose] public section

namespace ComplexityTheory

open Nat.Partrec Filter

section BlumAxioms

/-- An abstract Blum complexity measure over Mathlib's acceptable numbering `Nat.Partrec.Code`.
- Axiom 1 (`dom_iff`): `cost c x` terminates if and only if `Code.eval c x` terminates.
- Axiom 2 (`costEq_computable`): the graph predicate `m ∈ cost c x` is decidable by a
  total computable Boolean function `costEq`. -/
structure BlumMeasure where
  /-- Partial cost function `Φ_c(x)`. -/
  cost : Code → ℕ →. ℕ
  /-- Blum Axiom 1: `Φ_c(x)` halts iff `φ_c(x)` halts. -/
  dom_iff : ∀ c x, (cost c x).Dom ↔ (Code.eval c x).Dom
  /-- Decider for the graph relation `Φ_c(x) = m`. -/
  costEq : Code → ℕ → ℕ → Bool
  /-- Specification of `costEq`. -/
  costEq_iff : ∀ c x m, costEq c x m = true ↔ m ∈ cost c x
  /-- Blum Axiom 2: `costEq` is computable. -/
  costEq_computable : Computable fun p : (Code × ℕ) × ℕ => costEq p.1.1 p.1.2 p.2

private lemma evaln_zero_none (c : Code) (x : ℕ) : Code.evaln 0 c x = Option.none := by
  simp [Code.evaln]

private lemma ofNatCode_encodeCode (c : Code) : Code.ofNatCode (Code.encodeCode c) = c := by
  rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq, Denumerable.ofNat_encode]

/-- Lift a total Boolean predicate on `ℕ` to a partial function `ℕ →. Bool`. -/
def pfunOf (f : ℕ → Bool) : ℕ →. Bool := fun k => Part.some (f k)

/-- Canonical concrete Blum complexity measure on `Nat.Partrec.Code`, measuring the least
`evaln` fuel `k` at which `Code.evaln k c x` produces a value. -/
noncomputable def evalnBlumMeasure : BlumMeasure where
  cost c x := Nat.rfind (pfunOf fun k => (Code.evaln k c x).isSome)
  costEq c x m :=
    decide (0 < m) && (Code.evaln m c x).isSome && !(Code.evaln (m - 1) c x).isSome
  dom_iff := by
    intro c x
    rw [Nat.rfind_dom, Part.dom_iff_mem]
    constructor
    · rintro ⟨k, hk, _⟩
      have hsome : (Code.evaln k c x).isSome = true := by
        simpa [pfunOf] using hk
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨y, Code.evaln_sound hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
      refine ⟨k, ?_, fun _ => trivial⟩
      simp only [pfunOf, Part.mem_some_iff]
      exact (Option.isSome_iff_exists.mpr ⟨y, hk⟩).symm
  costEq_iff := by
    intro c x m
    rw [Nat.mem_rfind]
    simp only [pfunOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Part.mem_some_iff]
    constructor
    · rintro ⟨⟨hm_pos, hm_some⟩, hm_prev⟩
      refine ⟨hm_some.symm, fun {j} hj => ?_⟩
      by_contra hne
      have hj_some : (Code.evaln j c x).isSome = true := by
        cases h : (Code.evaln j c x).isSome with
        | false => exact absurd h.symm hne
        | true => rfl
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hj_some
      have hmono : y ∈ Code.evaln (m - 1) c x := Code.evaln_mono (by omega) hy
      have hprev_true : (Code.evaln (m - 1) c x).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨y, hmono⟩
      rw [hprev_true] at hm_prev
      cases hm_prev
    · rintro ⟨hm_some, hmin⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rw [evaln_zero_none] at hm_some
        simp at hm_some
      refine ⟨⟨hm_pos, hm_some.symm⟩, ?_⟩
      exact (hmin (by omega)).symm
  costEq_computable := by
    have hev : Primrec fun p : (Code × ℕ) × ℕ => (Code.evaln p.2 p.1.1 p.1.2).isSome :=
      Primrec.option_isSome.comp
        (Code.primrec_evaln.comp
          ((Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)))
    have hprev : Primrec fun p : (Code × ℕ) × ℕ => !(Code.evaln (p.2 - 1) p.1.1 p.1.2).isSome :=
      Primrec.not.comp
        (Primrec.option_isSome.comp
          (Code.primrec_evaln.comp
            (((Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).pair
                (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.fst))))
    have hpos : Primrec fun p : (Code × ℕ) × ℕ => decide (0 < p.2) :=
      (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) Primrec.snd).decide
    exact (Primrec.and.comp (Primrec.and.comp hpos hev) hprev).to_comp

/-- The set of program codes whose Blum cost is defined and bounded by `f` on all sufficiently
large inputs. Note that unlike Borodin (1972, §2, Definition 2.4), which restricts index classes
to programs halting everywhere, `BlumIndexClass` admits programs that halt on all sufficiently
large inputs. -/
def BlumIndexClass (M : BlumMeasure) (f : ℕ → ℕ) : Set Code :=
  { c | ∀ᶠ x in atTop, ∃ m ∈ M.cost c x, m ≤ f x }

/-- The Blum complexity class `C_M(f)` of total functions computable with cost `≤ f` a.e. -/
def BlumClass (M : BlumMeasure) (f : ℕ → ℕ) : Set (ℕ → ℕ) :=
  { h | ∃ c ∈ BlumIndexClass M f, ∀ x, h x ∈ Code.eval c x }

end BlumAxioms

section ComputableLoops

/-- Bounded universal quantifier over `k < B`. -/
def boundedAll : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | B + 1, p => boundedAll B p && p B

lemma boundedAll_eq_true_iff (B : ℕ) (p : ℕ → Bool) :
    boundedAll B p = true ↔ ∀ k < B, p k = true := by
  induction B with
  | zero => simp [boundedAll]
  | succ B ih =>
    simp only [boundedAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hlt : k < B
      · exact h1 k hlt
      · have heq : k = B := by omega
        subst heq; exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h B (Nat.lt_succ_self B)⟩

lemma computable_boundedAll {α : Type*} [Primcodable α] {B : α → ℕ} {p : α → ℕ → Bool}
    (hB : Computable B) (hp : Computable₂ p) :
    Computable fun a => boundedAll (B a) (p a) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × Bool) => q.2 && p a q.1) :=
    Primrec.and.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hB (Computable.const true) hstep).of_eq fun a => ?_
  induction B a with
  | zero => rfl
  | succ n ih => exact congrArg (· && p a n) ih

/-- Bounded search for the least `k < B` satisfying `p k = true` (returns `B` if none). -/
def boundedFind : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | B + 1, p =>
    let acc := boundedFind B p
    if acc < B then acc else if p B then B else B + 1

lemma boundedFind_le (B : ℕ) (p : ℕ → Bool) : boundedFind B p ≤ B := by
  induction B with
  | zero => simp [boundedFind]
  | succ B ih =>
    simp only [boundedFind]
    split
    · omega
    · split <;> omega

lemma boundedFind_eq_of_all_false (B : ℕ) (p : ℕ → Bool) (h : ∀ j < B, p j = false) :
    boundedFind B p = B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h B (Nat.lt_succ_self B)
    simp [boundedFind, h1, h2]

lemma boundedFind_spec (B : ℕ) (p : ℕ → Bool) :
    (∃ k < B, p k = true) →
      boundedFind B p < B ∧ p (boundedFind B p) = true := by
  induction B with
  | zero => rintro ⟨k, hk, _⟩; omega
  | succ B ih =>
    rintro ⟨k, hk, hpk⟩
    simp only [boundedFind]
    by_cases hlt : boundedFind B p < B
    · simp only [hlt, ↓reduceIte]
      have hexB : ∃ j < B, p j = true := by
        by_contra hno
        have hEq : boundedFind B p = B := by
          apply boundedFind_eq_of_all_false
          intro j hj
          cases hpj : p j
          · rfl
          · exact absurd ⟨j, hj, hpj⟩ hno
        omega
      obtain ⟨h1, h2⟩ := ih hexB
      exact ⟨by omega, h2⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hpB : p B = true
      · simp [hpB]
      · exfalso
        have hkB : k < B := by
          by_contra hnot
          have hkEq : k = B := by omega
          subst hkEq; exact hpB hpk
        obtain ⟨h1, _⟩ := ih ⟨k, hkB, hpk⟩
        omega

lemma boundedFind_le_of_true (B : ℕ) (p : ℕ → Bool) {k : ℕ} (hk : k < B) (hpk : p k = true) :
    boundedFind B p ≤ k := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [boundedFind]
    by_cases hlt : boundedFind B p < B
    · simp only [hlt, ↓reduceIte]
      by_cases hkB : k < B
      · exact ih hkB
      · omega
    · simp only [hlt, ↓reduceIte]
      by_cases hkB : k < B
      · have := ih hkB
        omega
      · have hkeq : k = B := by omega
        subst hkeq
        simp [hpk]

lemma computable_boundedFind {α : Type*} [Primcodable α] {B : α → ℕ} {p : α → ℕ → Bool}
    (hB : Computable B) (hp : Computable₂ p) :
    Computable fun a => boundedFind (B a) (p a) := by
  have hlt : Computable fun q : α × (ℕ × ℕ) => decide (q.2.2 < q.2.1) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).decide.to_comp
  have hstep : Computable₂ (fun (a : α) (q : ℕ × ℕ) =>
      cond (decide (q.2 < q.1)) q.2 (cond (p a q.1) q.1 (q.1 + 1))) :=
    Computable.cond hlt
      (Computable.snd.comp Computable.snd)
      (Computable.cond
        (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.fst.comp Computable.snd)
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hB (Computable.const 0) hstep).of_eq fun a => ?_
  induction B a with
  | zero => rfl
  | succ n ih =>
    dsimp only [boundedFind]
    rw [ih]
    by_cases h : boundedFind n (p a) < n
    · simp [h]
    · cases p a n <;> simp [h]

/-- Bounded maximum of `f k` over `k < B`. -/
def boundedMax : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | B + 1, f => max (boundedMax B f) (f B)

lemma le_boundedMax (B : ℕ) (f : ℕ → ℕ) {k : ℕ} (hk : k < B) :
    f k ≤ boundedMax B f := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [boundedMax]
    by_cases hlt : k < B
    · exact le_trans (ih hlt) (le_max_left _ _)
    · have heq : k = B := by omega
      subst heq; exact le_max_right _ _

lemma computable_boundedMax {α : Type*} [Primcodable α] {B : α → ℕ} {f : α → ℕ → ℕ}
    (hB : Computable B) (hf : Computable₂ f) :
    Computable fun a => boundedMax (B a) (f a) := by
  have hstep : Computable₂ (fun (a : α) (q : ℕ × ℕ) => max q.2 (f a q.1)) :=
    Primrec.nat_max.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hB (Computable.const 0) hstep).of_eq fun a => ?_
  induction B a with
  | zero => rfl
  | succ n ih => exact congrArg (max · (f a n)) ih

lemma computable_iterate {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → σ → σ} {n : α → ℕ} {a : α → σ}
    (hf : Computable₂ f) (hn : Computable n) (ha : Computable a) :
    Computable fun x => (f x)^[n x] (a x) := by
  have hstep : Computable₂ (fun (x : α) (q : ℕ × σ) => f x q.2) :=
    hf.comp Computable.fst (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec hn ha hstep).of_eq fun x => ?_
  induction n x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]

/-- `Code.ofNatCode` is computable (via `Primrec.ofNat`). -/
lemma computable_ofNatCode : Computable Code.ofNatCode := by
  rw [← Code.ofNatCode_eq]
  exact (Primrec.ofNat Code).to_comp

end ComputableLoops

section BorodinGap

/-- **Borodin–Trakhtenbrot Gap Theorem (1964/1972; variant of Borodin's Corollary 3.8):**
For any Blum complexity measure `M`, any total computable stretch `g : ℕ → ℕ` with
`∀ k, k ≤ g k`, and any total computable lower bound `r : ℕ → ℕ`, there exists a total
computable bound `t : ℕ → ℕ` with `∀ x, r x ≤ t x` such that for each program, its cost avoids
`(t x, g (t x)]` for all sufficiently large `x` (the search at input `x` only checks program
indices below `x`, so the cutoff depends on the program, matching the quantifier order in
Asperti's formal gap theorem, §5.1), hence `BlumIndexClass M t = BlumIndexClass M (g ∘ t)` and
`BlumClass M t = BlumClass M (g ∘ t)`.

*Comparison with Borodin (1972):* The paragraph immediately before Corollary 3.8 (p. 166)
already shows how to impose a floor `t(n) > r(n)` while keeping the witness increasing; this Lean
theorem makes the floor `∀ x, r x ≤ t x` explicit and drops the requirement that the witness `t`
be increasing. Also, Borodin's index class (§2, Definition 2.4) requires programs to halt
everywhere, whereas `BlumIndexClass` admits programs that halt on all sufficiently large inputs
(making the index-class equality stronger in that respect). -/
theorem borodin_gap_theorem (M : BlumMeasure) {g r : ℕ → ℕ}
    (hg : Computable g) (hg_ge : ∀ k, k ≤ g k) (hr : Computable r) :
    ∃ t : ℕ → ℕ, Computable t ∧ (∀ x, r x ≤ t x) ∧
      BlumIndexClass M t = BlumIndexClass M (g ∘ t) ∧
      BlumClass M t = BlumClass M (g ∘ t) := by
  let b : ℕ → ℕ → ℕ := fun x j => g^[j] (r x)
  have hb_mono : ∀ x {j₁ j₂}, j₁ ≤ j₂ → b x j₁ ≤ b x j₂ := by
    intro x j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | step _ ih =>
      dsimp only [b] at ih ⊢
      rw [Function.iterate_succ_apply']
      exact ih.trans (hg_ge _)
  have hb_comp : Computable₂ b :=
    computable_iterate (hg.comp Computable.snd) Computable.snd (hr.comp Computable.fst)
  -- `gapAt x j` holds iff no code `i < x` has Blum cost on `x` in `(b x j, g (b x j)]`.
  let gapAt : ℕ → ℕ → Bool := fun x j =>
    boundedAll x fun i =>
      boundedAll (g (b x j) + 1) fun m =>
        !(decide (b x j < m) && M.costEq (Code.ofNatCode i) x m)
  have hgap_comp : Computable₂ gapAt := by
    refine computable_boundedAll Computable.fst ?_
    refine computable_boundedAll
      (Computable.succ.comp (hg.comp (hb_comp.comp
        (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)))) ?_
    refine Primrec.not.to_comp.comp (Primrec.and.to_comp.comp ?_ ?_)
    · exact Primrec.nat_lt.decide.to_comp.comp
        (hb_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd
    · exact M.costEq_computable.comp
        (((computable_ofNatCode.comp (Computable.snd.comp Computable.fst)).pair
          (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair Computable.snd)
  -- Pigeonhole: for every `x`, at least one `j < x + 1` satisfies `gapAt x j = true`.
  have hex_gap : ∀ x, ∃ j < x + 1, gapAt x j = true := by
    intro x
    by_contra hno
    push Not at hno
    -- Every `j : Fin (x + 1)` is hit by some `i : Fin x` with `b x j < m ≤ g (b x j)`.
    have hhit : ∀ j : Fin (x + 1),
        ∃ i : Fin x, ∃ m ∈ M.cost (Code.ofNatCode i.val) x, b x j.val < m ∧ m ≤ g (b x j.val) := by
      intro j
      have hfalse : gapAt x j.val ≠ true := hno j.val j.isLt
      have hnotAll : ¬ ∀ i < x, ∀ m < g (b x j.val) + 1,
          (!(decide (b x j.val < m) && M.costEq (Code.ofNatCode i) x m)) = true := by
        intro hall
        apply hfalse
        rw [boundedAll_eq_true_iff]
        intro i hi
        rw [boundedAll_eq_true_iff]
        exact hall i hi
      push Not at hnotAll
      obtain ⟨i, hi, m, hm_lt, hbad⟩ := hnotAll
      have hboth : decide (b x j.val < m) = true ∧ M.costEq (Code.ofNatCode i) x m = true := by
        cases h1 : decide (b x j.val < m) <;> cases h2 : M.costEq (Code.ofNatCode i) x m <;>
          simp_all
      exact ⟨⟨i, hi⟩, m, (M.costEq_iff _ _ _).mp hboth.2, of_decide_eq_true hboth.1, by omega⟩
    choose f hf using hhit
    have hfinj : Function.Injective f := by
      intro j₁ j₂ hEq
      obtain ⟨m₁, hm₁, hlo₁, hhi₁⟩ := hf j₁
      obtain ⟨m₂, hm₂, hlo₂, hhi₂⟩ := hf j₂
      rw [hEq] at hm₁
      have hm_eq : m₁ = m₂ := Part.mem_unique hm₁ hm₂
      subst hm_eq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : g (b x j₁.val) ≤ b x j₂.val := by
          have hstep : g (b x j₁.val) = b x (j₁.val + 1) :=
            (Function.iterate_succ_apply' g j₁.val (r x)).symm
          rw [hstep]
          exact hb_mono x hlt
        omega
      · have hle : g (b x j₂.val) ≤ b x j₁.val := by
          have hstep : g (b x j₂.val) = b x (j₂.val + 1) :=
            (Function.iterate_succ_apply' g j₂.val (r x)).symm
          rw [hstep]
          exact hb_mono x hgt
        omega
    have hcard := Fintype.card_le_of_injective f hfinj
    simp at hcard
  let jStar : ℕ → ℕ := fun x => boundedFind (x + 1) (gapAt x)
  let t : ℕ → ℕ := fun x => b x (jStar x)
  have hjStar_comp : Computable jStar :=
    computable_boundedFind (Computable.succ.comp Computable.id) hgap_comp
  have ht_comp : Computable t := hb_comp.comp Computable.id hjStar_comp
  have ht_ge : ∀ x, r x ≤ t x := fun x => hb_mono x (Nat.zero_le _)
  have hno_in_gap : ∀ c : Code, ∀ x, Code.encodeCode c < x →
      ∀ m ∈ M.cost c x, m ≤ g (t x) → m ≤ t x := by
    intro c x hx m hm hle
    have hgap : gapAt x (jStar x) = true := (boundedFind_spec (x + 1) (gapAt x) (hex_gap x)).2
    have h1 := (boundedAll_eq_true_iff x _).mp hgap (Code.encodeCode c) hx
    have h2 := (boundedAll_eq_true_iff (g (t x) + 1) _).mp h1 m (by omega)
    rw [ofNatCode_encodeCode c] at h2
    have hcm : M.costEq c x m = true := (M.costEq_iff c x m).mpr hm
    simp [hcm] at h2
    exact h2
  have hidx_eq : BlumIndexClass M t = BlumIndexClass M (g ∘ t) := by
    ext c
    simp only [BlumIndexClass, Set.mem_ofPred_eq, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun x hx => ?_⟩
      obtain ⟨m, hm, hle⟩ := hN x hx
      exact ⟨m, hm, hle.trans (hg_ge (t x))⟩
    · rintro ⟨N, hN⟩
      refine ⟨max N (Code.encodeCode c + 1), fun x hx => ?_⟩
      obtain ⟨m, hm, hle⟩ := hN x (le_trans (le_max_left _ _) hx)
      have hcx : Code.encodeCode c < x := by
        have := le_trans (le_max_right N (Code.encodeCode c + 1)) hx
        omega
      exact ⟨m, hm, hno_in_gap c x hcx m hm hle⟩
  have hcls_eq : BlumClass M t = BlumClass M (g ∘ t) := by
    ext h
    simp only [BlumClass, Set.mem_ofPred_eq, hidx_eq]
  exact ⟨t, ht_comp, ht_ge, hidx_eq, hcls_eq⟩

end BorodinGap

section BlumRelatedness

/-- Helper: given a Blum measure `M`, computably find `M.cost c x` as a partial function. -/
private noncomputable def findCost (M : BlumMeasure) (c : Code) (x : ℕ) : Part ℕ :=
  Nat.rfind (pfunOf fun k => M.costEq c x k)

private lemma mem_findCost_iff (M : BlumMeasure) (c : Code) (x m : ℕ) :
    m ∈ findCost M c x ↔ m ∈ M.cost c x := by
  rw [findCost, Nat.mem_rfind]
  simp only [pfunOf, Part.mem_some_iff]
  constructor
  · rintro ⟨hm, _⟩
    exact (M.costEq_iff c x m).mp hm.symm
  · intro hm
    refine ⟨((M.costEq_iff c x m).mpr hm).symm, fun {j} hj => ?_⟩
    cases h : M.costEq c x j
    · rfl
    · have hj_mem := (M.costEq_iff c x j).mp h
      have hEq := Part.mem_unique hj_mem hm
      omega

private lemma partrec_findCost (M : BlumMeasure) :
    Partrec fun p : Code × ℕ => findCost M p.1 p.2 := by
  refine Partrec.rfind ?_
  exact (M.costEq_computable.comp
    (((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.fst)).pair
      Computable.snd)).partrec

/-- **Blum's Recursive Relatedness Theorem (1967, Theorem 3):**
Any two Blum complexity measures `M₁`, `M₂` on `Nat.Partrec.Code` are computably bounded
by each other: there exists a total computable function `r : ℕ → ℕ → ℕ` such that for
every program code `c`, for all sufficiently large `x`,
`m₁ ≤ r x m₂ ∧ m₂ ≤ r x m₁` whenever `m₁ ∈ M₁.cost c x` and `m₂ ∈ M₂.cost c x`. -/
theorem blum_recursive_relatedness (M₁ M₂ : BlumMeasure) :
    ∃ r : ℕ → ℕ → ℕ, Computable₂ r ∧
      ∀ c : Code, ∀ᶠ x in atTop,
        ∀ m₁ ∈ M₁.cost c x, ∀ m₂ ∈ M₂.cost c x,
          m₁ ≤ r x m₂ ∧ m₂ ≤ r x m₁ := by
  -- Define partial functions `f12`, `f21` that are provably total:
  -- if `M₁.costEq c x m` then find `M₂.cost c x`, else 0; take `max` with symmetric case.
  let f12 : (ℕ × ℕ) × ℕ →. ℕ := fun p =>
    let x := p.1.1; let m := p.1.2; let c := Code.ofNatCode p.2
    if M₁.costEq c x m then findCost M₂ c x else Part.some 0
  let f21 : (ℕ × ℕ) × ℕ →. ℕ := fun p =>
    let x := p.1.1; let m := p.1.2; let c := Code.ofNatCode p.2
    if M₂.costEq c x m then findCost M₁ c x else Part.some 0
  have hf12_dom : ∀ p, (f12 p).Dom := by
    rintro ⟨⟨x, m⟩, i⟩
    dsimp only [f12]
    split
    · rename_i h1
      have hm1 : m ∈ M₁.cost (Code.ofNatCode i) x := (M₁.costEq_iff _ _ _).mp h1
      have hdom2 : (M₂.cost (Code.ofNatCode i) x).Dom :=
        (M₂.dom_iff _ _).mpr ((M₁.dom_iff _ _).mp (Part.dom_iff_mem.mpr ⟨m, hm1⟩))
      obtain ⟨m2, hm2⟩ := Part.dom_iff_mem.mp hdom2
      exact Part.dom_iff_mem.mpr ⟨m2, (mem_findCost_iff M₂ _ _ _).mpr hm2⟩
    · trivial
  have hf21_dom : ∀ p, (f21 p).Dom := by
    rintro ⟨⟨x, m⟩, i⟩
    dsimp only [f21]
    split
    · rename_i h2
      have hm2 : m ∈ M₂.cost (Code.ofNatCode i) x := (M₂.costEq_iff _ _ _).mp h2
      have hdom1 : (M₁.cost (Code.ofNatCode i) x).Dom :=
        (M₁.dom_iff _ _).mpr ((M₂.dom_iff _ _).mp (Part.dom_iff_mem.mpr ⟨m, hm2⟩))
      obtain ⟨m1, hm1⟩ := Part.dom_iff_mem.mp hdom1
      exact Part.dom_iff_mem.mpr ⟨m1, (mem_findCost_iff M₁ _ _ _).mpr hm1⟩
    · trivial
  have hf12_partrec : Partrec f12 := by
    have hc : Computable fun p : (ℕ × ℕ) × ℕ => M₁.costEq (Code.ofNatCode p.2) p.1.1 p.1.2 :=
      M₁.costEq_computable.comp
        (((computable_ofNatCode.comp Computable.snd).pair
          (Computable.fst.comp Computable.fst)).pair (Computable.snd.comp Computable.fst))
    have hfc : Partrec fun p : (ℕ × ℕ) × ℕ => findCost M₂ (Code.ofNatCode p.2) p.1.1 :=
      (partrec_findCost M₂).comp
        ((computable_ofNatCode.comp Computable.snd).pair (Computable.fst.comp Computable.fst))
    exact (Partrec.cond hc hfc (Computable.const 0).partrec).of_eq fun p => by
      dsimp only [f12]
      cases M₁.costEq (Code.ofNatCode p.2) p.1.1 p.1.2 <;> rfl
  have hf21_partrec : Partrec f21 := by
    have hc : Computable fun p : (ℕ × ℕ) × ℕ => M₂.costEq (Code.ofNatCode p.2) p.1.1 p.1.2 :=
      M₂.costEq_computable.comp
        (((computable_ofNatCode.comp Computable.snd).pair
          (Computable.fst.comp Computable.fst)).pair (Computable.snd.comp Computable.fst))
    have hfc : Partrec fun p : (ℕ × ℕ) × ℕ => findCost M₁ (Code.ofNatCode p.2) p.1.1 :=
      (partrec_findCost M₁).comp
        ((computable_ofNatCode.comp Computable.snd).pair (Computable.fst.comp Computable.fst))
    exact (Partrec.cond hc hfc (Computable.const 0).partrec).of_eq fun p => by
      dsimp only [f21]
      cases M₂.costEq (Code.ofNatCode p.2) p.1.1 p.1.2 <;> rfl
  let g12 : (ℕ × ℕ) × ℕ → ℕ := fun p => (f12 p).get (hf12_dom p)
  let g21 : (ℕ × ℕ) × ℕ → ℕ := fun p => (f21 p).get (hf21_dom p)
  have hg12_comp : Computable g12 :=
    hf12_partrec.of_eq fun p => (Part.some_get (hf12_dom p)).symm
  have hg21_comp : Computable g21 :=
    hf21_partrec.of_eq fun p => (Part.some_get (hf21_dom p)).symm
  let step : ℕ × ℕ → ℕ → ℕ := fun xm i => max (g12 (xm, i)) (g21 (xm, i))
  have hstep_comp : Computable₂ step :=
    Primrec.nat_max.to_comp.comp hg12_comp hg21_comp
  let r : ℕ → ℕ → ℕ := fun x m => boundedMax x (step (x, m))
  have hr_comp : Computable₂ r :=
    computable_boundedMax Computable.fst hstep_comp
  refine ⟨r, hr_comp, fun c => ?_⟩
  rw [eventually_atTop]
  refine ⟨Code.encodeCode c + 1, fun x hx m₁ hm₁ m₂ hm₂ => ?_⟩
  have hcx : Code.encodeCode c < x := by omega
  have hcode : Code.ofNatCode (Code.encodeCode c) = c := ofNatCode_encodeCode c
  constructor
  · -- Show `m₁ ≤ r x m₂`.
    have h1 : g21 ((x, m₂), Code.encodeCode c) = m₁ := by
      have hmem : g21 ((x, m₂), Code.encodeCode c) ∈ f21 ((x, m₂), Code.encodeCode c) :=
        Part.get_mem (hf21_dom _)
      have hcm2 : M₂.costEq c x m₂ = true := (M₂.costEq_iff c x m₂).mpr hm₂
      have hm1_in : m₁ ∈ f21 ((x, m₂), Code.encodeCode c) := by
        dsimp only [f21]
        rw [hcode, hcm2]
        simpa using (mem_findCost_iff M₁ c x m₁).mpr hm₁
      exact Part.mem_unique hmem hm1_in
    calc m₁ = g21 ((x, m₂), Code.encodeCode c) := h1.symm
      _ ≤ step (x, m₂) (Code.encodeCode c) := le_max_right _ _
      _ ≤ r x m₂ := le_boundedMax x (step (x, m₂)) hcx
  · -- Show `m₂ ≤ r x m₁`.
    have h2 : g12 ((x, m₁), Code.encodeCode c) = m₂ := by
      have hmem : g12 ((x, m₁), Code.encodeCode c) ∈ f12 ((x, m₁), Code.encodeCode c) :=
        Part.get_mem (hf12_dom _)
      have hcm1 : M₁.costEq c x m₁ = true := (M₁.costEq_iff c x m₁).mpr hm₁
      have hm2_in : m₂ ∈ f12 ((x, m₁), Code.encodeCode c) := by
        dsimp only [f12]
        rw [hcode, hcm1]
        simpa using (mem_findCost_iff M₂ c x m₂).mpr hm₂
      exact Part.mem_unique hmem hm2_in
    calc m₂ = g12 ((x, m₁), Code.encodeCode c) := h2.symm
      _ ≤ step (x, m₁) (Code.encodeCode c) := le_max_left _ _
      _ ≤ r x m₁ := le_boundedMax x (step (x, m₁)) hcx

end BlumRelatedness

section RabinBlumHardness

private def listMem (l : List ℕ) (i : ℕ) : Bool :=
  l.foldl (fun acc a => acc || decide (a = i)) false

private lemma foldl_or_decide_eq_true (l : List ℕ) (i : ℕ) (b : Bool) :
    l.foldl (fun acc a => acc || decide (a = i)) b = true ↔ b = true ∨ i ∈ l := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

private lemma listMem_eq_true_iff (l : List ℕ) (i : ℕ) : listMem l i = true ↔ i ∈ l := by
  simpa [listMem] using foldl_or_decide_eq_true l i false

private lemma primrec_listMem : Primrec₂ listMem := by
  unfold listMem
  have hstep : Primrec₂ (fun (p : List ℕ × ℕ) (q : Bool × ℕ) => q.1 || decide (q.2 = p.2)) :=
    Primrec.or.comp
      (Primrec.fst.comp Primrec.snd)
      (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_foldl Primrec.fst (Primrec.const false) hstep

/-- **Rabin–Blum Arbitrarily Complex 0–1 Function (1960/1967):**
For any Blum complexity measure `M` and any total computable bound `f : ℕ → ℕ`, there exists
a total computable Boolean function `h : ℕ → Bool` such that every program `c : Code`
computing `h` (as `0`/`1`) has Blum cost strictly exceeding `f x` for all sufficiently large `x`. -/
theorem exists_arbitrarily_hard_bool (M : BlumMeasure) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ h : ℕ → Bool, Computable h ∧
      ∀ c : Code, (∀ x, (if h x then 1 else 0) ∈ Code.eval c x) →
        ∀ᶠ x in atTop, ∀ m ∈ M.cost c x, f x < m := by
  -- `cheap x i` holds iff code `i` has Blum cost `≤ f x` on input `x`.
  let cheap : ℕ → ℕ → Bool := fun x i =>
    !(boundedAll (f x + 1) fun m => !(M.costEq (Code.ofNatCode i) x m))
  have hcheap_iff : ∀ x i, cheap x i = true ↔ ∃ m ≤ f x, m ∈ M.cost (Code.ofNatCode i) x := by
    intro x i
    simp only [cheap, Bool.not_eq_true']
    constructor
    · intro h
      by_contra hno
      push Not at hno
      have hall : boundedAll (f x + 1) (fun m => !(M.costEq (Code.ofNatCode i) x m)) = true := by
        rw [boundedAll_eq_true_iff]
        intro m hm
        cases hc : M.costEq (Code.ofNatCode i) x m
        · rfl
        · exact absurd ((M.costEq_iff _ _ _).mp hc) (hno m (by omega))
      rw [hall] at h
      cases h
    · rintro ⟨m, hmle, hm⟩
      cases hb : boundedAll (f x + 1) (fun m => !(M.costEq (Code.ofNatCode i) x m))
      · rfl
      · have h1 := (boundedAll_eq_true_iff (f x + 1) _).mp hb m (by omega)
        have hcm := (M.costEq_iff _ _ _).mpr hm
        simp [hcm] at h1
  have hcheap_comp : Computable₂ cheap := by
    refine Primrec.not.to_comp.comp ?_
    refine computable_boundedAll (Computable.succ.comp (hf.comp Computable.fst)) ?_
    exact Primrec.not.to_comp.comp
      (M.costEq_computable.comp
        (((computable_ofNatCode.comp (Computable.snd.comp Computable.fst)).pair
          (Computable.fst.comp Computable.fst)).pair Computable.snd))
  let pick : ℕ → List ℕ → ℕ := fun x canc =>
    boundedFind (x + 1) fun i => !(listMem canc i) && cheap x i
  have hpick_comp : Computable₂ pick := by
    refine computable_boundedFind (Computable.succ.comp Computable.fst) ?_
    exact Primrec.and.to_comp.comp
      (Primrec.not.to_comp.comp
        (primrec_listMem.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
      (hcheap_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hpick_spec : ∀ x canc, pick x canc < x + 1 →
      pick x canc ∉ canc ∧ cheap x (pick x canc) = true := by
    intro x canc hlt
    have hex : ∃ k < x + 1, (!(listMem canc k) && cheap x k) = true := by
      by_contra hno
      have hEq : pick x canc = x + 1 := by
        apply boundedFind_eq_of_all_false
        intro j hj
        cases hb : !(listMem canc j) && cheap x j
        · rfl
        · exact absurd ⟨j, hj, hb⟩ hno
      omega
    have hsp := (boundedFind_spec (x + 1) _ hex).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsp
    refine ⟨?_, hsp.2⟩
    intro hmem
    have htr := (listMem_eq_true_iff canc (pick x canc)).mpr hmem
    rw [htr] at hsp
    cases hsp.1
  let evalFlipPart : ℕ × List ℕ →. List ℕ × Bool := fun p =>
    let x := p.1; let canc := p.2; let i := pick x canc
    if i < x + 1 then
      (Code.eval (Code.ofNatCode i) x).map fun v => (i :: canc, decide (v = 0))
    else
      Part.some (canc, false)
  have hevalFlip_dom : ∀ p, (evalFlipPart p).Dom := by
    rintro ⟨x, canc⟩
    dsimp only [evalFlipPart]
    split
    · rename_i hlt
      obtain ⟨_, hch⟩ := hpick_spec x canc hlt
      obtain ⟨m, _, hm⟩ := (hcheap_iff x (pick x canc)).mp hch
      have hdom : (Code.eval (Code.ofNatCode (pick x canc)) x).Dom :=
        (M.dom_iff _ _).mp (Part.dom_iff_mem.mpr ⟨m, hm⟩)
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hv⟩
    · trivial
  have hevalFlip_partrec : Partrec evalFlipPart := by
    have hlt_comp : Computable fun p : ℕ × List ℕ => decide (pick p.1 p.2 < p.1 + 1) :=
      Primrec.nat_lt.decide.to_comp.comp hpick_comp (Computable.succ.comp Computable.fst)
    have h1 : Partrec fun p : ℕ × List ℕ => Code.eval (Code.ofNatCode (pick p.1 p.2)) p.1 :=
      Code.eval_part.comp (computable_ofNatCode.comp hpick_comp) Computable.fst
    have h2 : Computable₂ fun (p : ℕ × List ℕ) (v : ℕ) =>
        (pick p.1 p.2 :: p.2, decide (v = 0)) :=
      (Computable.list_cons.comp
        (hpick_comp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).pair
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
    have hev_partrec : Partrec fun p : ℕ × List ℕ =>
        (Code.eval (Code.ofNatCode (pick p.1 p.2)) p.1).map fun v =>
          (pick p.1 p.2 :: p.2, decide (v = 0)) :=
      h1.map h2
    exact (Partrec.cond hlt_comp hev_partrec
      (Computable.snd.pair (Computable.const false)).partrec).of_eq fun p => by
        dsimp only [evalFlipPart]
        by_cases hlt : pick p.1 p.2 < p.1 + 1 <;> simp [hlt]
  let evalFlip : ℕ × List ℕ → List ℕ × Bool := fun p => (evalFlipPart p).get (hevalFlip_dom p)
  have hevalFlip_comp : Computable evalFlip :=
    hevalFlip_partrec.of_eq fun p => (Part.some_get (hevalFlip_dom p)).symm
  let canc : ℕ → List ℕ := fun x => Nat.rec [] (fun k l => (evalFlip (k, l)).1) x
  let h : ℕ → Bool := fun x => (evalFlip (x, canc x)).2
  have hcanc_comp : Computable canc :=
    Computable.nat_rec Computable.id (Computable.const [])
      (show Computable₂ fun (_ : ℕ) (q : ℕ × List ℕ) => (evalFlip q).1 from
        Computable.fst.comp (hevalFlip_comp.comp Computable.snd))
  have hh_comp : Computable h :=
    Computable.snd.comp (hevalFlip_comp.comp (Computable.id.pair hcanc_comp))
  -- Analyze `evalFlip (x, canc x)`:
  have hstep_lt : ∀ x, pick x (canc x) < x + 1 →
      canc (x + 1) = pick x (canc x) :: canc x ∧
      (if h x then 1 else 0) ∉ Code.eval (Code.ofNatCode (pick x (canc x))) x := by
    intro x hlt
    have hmem : evalFlip (x, canc x) ∈ evalFlipPart (x, canc x) := Part.get_mem (hevalFlip_dom _)
    dsimp only [evalFlipPart] at hmem
    simp only [hlt, ↓reduceIte, Part.mem_map_iff] at hmem
    obtain ⟨v, hv, hv_eq⟩ := hmem
    have h1 : canc (x + 1) = pick x (canc x) :: canc x := by
      change (evalFlip (x, canc x)).1 = _
      rw [← hv_eq]
    have h2 : h x = decide (v = 0) := by
      change (evalFlip (x, canc x)).2 = _
      rw [← hv_eq]
    refine ⟨h1, ?_⟩
    intro hbad
    have hvEq : (if h x then 1 else 0) = v := Part.mem_unique hbad hv
    rw [h2] at hvEq
    by_cases hv0 : v = 0
    · simp [hv0] at hvEq
    · simp [hv0] at hvEq
      exact hv0 hvEq.symm
  have hstep_ge : ∀ x, ¬ pick x (canc x) < x + 1 → canc (x + 1) = canc x := by
    intro x hnot
    have hmem : evalFlip (x, canc x) ∈ evalFlipPart (x, canc x) := Part.get_mem (hevalFlip_dom _)
    dsimp only [evalFlipPart] at hmem
    simp only [hnot, ↓reduceIte, Part.mem_some_iff] at hmem
    change (evalFlip (x, canc x)).1 = canc x
    rw [hmem]
  have hcanc_mono : ∀ {x₁ x₂ : ℕ}, x₁ ≤ x₂ → ∀ {j}, j ∈ canc x₁ → j ∈ canc x₂ := by
    intro x₁ x₂ hle
    induction hle with
    | refl => intro _ hj; exact hj
    | @step k _ ih =>
      intro j hj
      have hjk := ih hj
      by_cases hlt : pick k (canc k) < k + 1
      · rw [(hstep_lt k hlt).1]; exact List.mem_cons_of_mem _ hjk
      · rw [hstep_ge k hlt]; exact hjk
  -- If `j ∈ canc x`, then `j` was picked at some earlier step `y < x`.
  have hex_picked_of_mem : ∀ x j, j ∈ canc x → ∃ y < x, pick y (canc y) = j ∧ j < y + 1 := by
    intro x j
    induction x with
    | zero => intro hj; cases hj
    | succ x ih =>
      intro hj
      by_cases hlt : pick x (canc x) < x + 1
      · rw [(hstep_lt x hlt).1, List.mem_cons] at hj
        rcases hj with rfl | hj'
        · exact ⟨x, Nat.lt_succ_self x, rfl, hlt⟩
        · obtain ⟨y, hy, hp, hylt⟩ := ih hj'
          exact ⟨y, by omega, hp, hylt⟩
      · rw [hstep_ge x hlt] at hj
        obtain ⟨y, hy, hp, hylt⟩ := ih hj
        exact ⟨y, by omega, hp, hylt⟩
  refine ⟨h, hh_comp, fun c hc => ?_⟩
  classical
  let i := Code.encodeCode c
  have hcode_i : Code.ofNatCode i = c := ofNatCode_encodeCode c
  -- Each `j < i` is picked at most once; bound all cancellation steps for `j < i`.
  let boundOf : ℕ → ℕ := fun j =>
    if h : ∃ y, pick y (canc y) = j ∧ j < y + 1 then Classical.choose h + 1 else 0
  let X₀ : ℕ := max (i + 1) ((Finset.range i).sup boundOf)
  rw [eventually_atTop]
  refine ⟨X₀, fun x hx m hm => ?_⟩
  by_contra hnotgt
  have hmle : m ≤ f x := by omega
  have hi_not_canc : i ∉ canc x := by
    intro hmem
    obtain ⟨y, _, hpy, hylt⟩ := hex_picked_of_mem x i hmem
    have hkill := (hstep_lt y (by rw [hpy]; exact hylt)).2
    rw [hpy, hcode_i] at hkill
    exact hkill (hc y)
  have hi_lt : i < x + 1 := by
    have : i + 1 ≤ X₀ := le_max_left _ _
    omega
  have hi_cheap : cheap x i = true :=
    (hcheap_iff x i).mpr ⟨m, hmle, by rwa [hcode_i]⟩
  have hi_good : (!(listMem (canc x) i) && cheap x i) = true := by
    have hnm : listMem (canc x) i = false := by
      cases hm' : listMem (canc x) i
      · rfl
      · exact absurd ((listMem_eq_true_iff _ _).mp hm') hi_not_canc
    simp [hnm, hi_cheap]
  have hp_le : pick x (canc x) ≤ i :=
    boundedFind_le_of_true (x + 1) _ hi_lt hi_good
  have hp_lt : pick x (canc x) < x + 1 := by omega
  rcases Nat.eq_or_lt_of_le hp_le with hpeq | hplt
  · have hkill := (hstep_lt x hp_lt).2
    rw [hpeq, hcode_i] at hkill
    exact hkill (hc x)
  · -- `j = pick x (canc x) < i` was already picked at `y₀ < X₀ ≤ x`, so `j ∈ canc x`, contradiction!
    set j := pick x (canc x)
    have hj_not_canc : j ∉ canc x := (hpick_spec x (canc x) hp_lt).1
    have hex_j : ∃ y, pick y (canc y) = j ∧ j < y + 1 := ⟨x, rfl, hp_lt⟩
    let y₀ := Classical.choose hex_j
    have hy₀ : pick y₀ (canc y₀) = j ∧ j < y₀ + 1 := Classical.choose_spec hex_j
    have hy₀_lt_x : y₀ + 1 ≤ x := by
      have h1 : boundOf j ≤ (Finset.range i).sup boundOf :=
        Finset.le_sup (Finset.mem_range.mpr hplt)
      have h2 : boundOf j = y₀ + 1 := by simp [boundOf, hex_j, y₀]
      have h3 : (Finset.range i).sup boundOf ≤ X₀ := le_max_right _ _
      omega
    have hj_in_y₀ : j ∈ canc (y₀ + 1) := by
      have hstep := (hstep_lt y₀ (by rw [hy₀.1]; exact hy₀.2)).1
      rw [hstep, hy₀.1]
      exact List.mem_cons_self
    exact hj_not_canc (hcanc_mono hy₀_lt_x hj_in_y₀)

end RabinBlumHardness

end ComplexityTheory
