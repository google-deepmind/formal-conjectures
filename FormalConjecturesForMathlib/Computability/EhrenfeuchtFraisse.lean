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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum

/-!
# Ehrenfeucht–Fraïssé Games, Quantifier-Rank Equivalence, and Inexpressibility of EVEN

This file formalizes the Ehrenfeucht–Fraïssé characterization of first-order logic over
relational signatures and applies it to prove that parity (`EVEN`) is not first-order
definable over finite linear orders:

1. `RelSig`, `RelStruct`, `FOFormula`, `FOFormula.eval`, `FOFormula.quantifierRank`:
   Relational signatures, relational structures, first-order formulas with `m` free variables,
   Tarskian semantics, and quantifier rank.
2. `IsPartialIso` and `DuplicatorWins`: Partial isomorphisms and the `k`-round
   Ehrenfeucht–Fraïssé back-and-forth game, together with reflexivity, symmetry, transitivity,
   reindexing invariance, and round monotonicity.
3. `duplicatorWins_implies_fo_equiv`: Ehrenfeucht–Fraïssé Soundness — if Duplicator has a
   winning strategy in the `k`-round game, the structures agree on all first-order formulas of
   quantifier rank at most `k`.
4. `hintikkaFormula`, `fo_equiv_implies_duplicatorWins`, `duplicatorWins_iff_fo_equiv`:
   Ehrenfeucht–Fraïssé Completeness over any finite relational signature `[Fintype σ.Rel]`
   (for arbitrary, not necessarily finite, domains!) via canonical Hintikka/Scott rank-`k`
   characteristic formulas.
5. `linOrderSig`, `finLinearOrder`, `finLinearOrder_duplicatorWins`,
   `even_not_fo_definable_linearOrder`: Duplicator wins the `k`-round game between any two
   finite linear orders of sizes `m, n ≥ 2 ^ k` (indeed `≥ 2 ^ k - 1`) via the `2 ^ k`-capped
   distance-matching invariant, yielding the classic inexpressibility of `Even` in first-order
   logic over finite linear orders.

*References:*
- Andrzej Ehrenfeucht. *An application of games to the completeness problem for formalized
  theories*. Fundamenta Mathematicae, 49(2):129–141, 1961.
- Roland Fraïssé. *Sur quelques classifications des systèmes de relations*. Publications
  Scientifiques de l'Université d'Alger, Série A, 1:35–182, 1954.
- Leonid Libkin. *Elements of Finite Model Theory*. Springer, 2004, Chapter 3.
- Heinz-Dieter Ebbinghaus and Jörg Flum. *Finite Model Theory*. Springer, 1995, Chapter 2.
-/

@[expose] public section

namespace ComplexityTheory

/-! ### Relational Signatures and Structures -/

/-- A relational signature consists of a type of relation symbols together with an arity for
each relation symbol. -/
structure RelSig where
  /-- The type of relation symbols. -/
  Rel : Type
  /-- The arity of each relation symbol. -/
  arity : Rel → ℕ

/-- A relational structure interpreting a signature `σ`. -/
structure RelStruct (σ : RelSig) where
  /-- The underlying domain (universe) of the structure. -/
  Dom : Type
  /-- The interpretation of each relation symbol of `σ`. -/
  rel : ∀ r : σ.Rel, (Fin (σ.arity r) → Dom) → Prop

/-! ### First-Order Formulas, Semantics, and Quantifier Rank -/

/-- First-order formulas over a relational signature `σ` with `m` free variables indexed by
`Fin m`. -/
inductive FOFormula (σ : RelSig) : ℕ → Type where
  /-- Equality of two variables. -/
  | eq {m : ℕ} (i j : Fin m) : FOFormula σ m
  /-- Atomic relational formula applying `r` to a tuple of variables. -/
  | rel {m : ℕ} (r : σ.Rel) (v : Fin (σ.arity r) → Fin m) : FOFormula σ m
  /-- Logical falsity `⊥`. -/
  | bot {m : ℕ} : FOFormula σ m
  /-- Logical implication `φ → ψ`. -/
  | imp {m : ℕ} (φ ψ : FOFormula σ m) : FOFormula σ m
  /-- Existential quantification `∃ x, φ`, binding the last variable `Fin.last m`. -/
  | ex {m : ℕ} (φ : FOFormula σ (m + 1)) : FOFormula σ m

namespace FOFormula

variable {σ : RelSig}

/-- Tarskian evaluation of a first-order formula `φ` in a structure `A` under variable
assignment `a : Fin m → A.Dom`. -/
def eval : ∀ {m : ℕ}, FOFormula σ m → (A : RelStruct σ) → (Fin m → A.Dom) → Prop
  | _, .eq i j, _, a => a i = a j
  | _, .rel r v, A, a => A.rel r (a ∘ v)
  | _, .bot, _, _ => False
  | _, .imp φ ψ, A, a => φ.eval A a → ψ.eval A a
  | _, .ex φ, A, a => ∃ x : A.Dom, φ.eval A (Fin.snoc a x)

/-- The quantifier rank (maximum quantifier nesting depth) of a first-order formula. -/
def quantifierRank : ∀ {m : ℕ}, FOFormula σ m → ℕ
  | _, .eq _ _ => 0
  | _, .rel _ _ => 0
  | _, .bot => 0
  | _, .imp φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .ex φ => φ.quantifierRank + 1

/-- Logical negation `¬φ`, defined as `φ → ⊥`. -/
def not {m : ℕ} (φ : FOFormula σ m) : FOFormula σ m :=
  φ.imp .bot

/-- Logical truth `⊤`, defined as `⊥ → ⊥`. -/
def top {m : ℕ} : FOFormula σ m :=
  .imp .bot .bot

/-- Logical conjunction `φ ∧ ψ`, defined classically as `¬(φ → ¬ψ)`. -/
def and {m : ℕ} (φ ψ : FOFormula σ m) : FOFormula σ m :=
  (φ.imp ψ.not).not

/-- Logical disjunction `φ ∨ ψ`, defined classically as `¬φ → ψ`. -/
def or {m : ℕ} (φ ψ : FOFormula σ m) : FOFormula σ m :=
  φ.not.imp ψ

/-- Universal quantification `∀ x, φ`, defined classically as `¬∃ x, ¬φ`. -/
def all {m : ℕ} (φ : FOFormula σ (m + 1)) : FOFormula σ m :=
  (FOFormula.ex φ.not).not

/-- Conjunction of a list of formulas. -/
def conjList {m : ℕ} : List (FOFormula σ m) → FOFormula σ m
  | [] => .top
  | φ :: l => φ.and (conjList l)

@[simp]
theorem eval_not {m : ℕ} (φ : FOFormula σ m) (A : RelStruct σ) (a : Fin m → A.Dom) :
    φ.not.eval A a ↔ ¬ φ.eval A a :=
  Iff.rfl

@[simp]
theorem eval_top {m : ℕ} (A : RelStruct σ) (a : Fin m → A.Dom) :
    (FOFormula.top (σ := σ) (m := m)).eval A a ↔ True :=
  ⟨fun _ => trivial, fun _ h => h⟩

@[simp]
theorem eval_and {m : ℕ} (φ ψ : FOFormula σ m) (A : RelStruct σ) (a : Fin m → A.Dom) :
    (φ.and ψ).eval A a ↔ φ.eval A a ∧ ψ.eval A a := by
  classical
  simp only [and, not, eval]
  tauto

@[simp]
theorem eval_or {m : ℕ} (φ ψ : FOFormula σ m) (A : RelStruct σ) (a : Fin m → A.Dom) :
    (φ.or ψ).eval A a ↔ φ.eval A a ∨ ψ.eval A a := by
  classical
  simp only [or, not, eval]
  tauto

@[simp]
theorem eval_all {m : ℕ} (φ : FOFormula σ (m + 1)) (A : RelStruct σ) (a : Fin m → A.Dom) :
    φ.all.eval A a ↔ ∀ x : A.Dom, φ.eval A (Fin.snoc a x) := by
  simp only [all, not, eval]
  constructor
  · intro h x
    by_contra hx
    exact h ⟨x, hx⟩
  · rintro h ⟨x, hx⟩
    exact hx (h x)

@[simp]
theorem eval_conjList {m : ℕ} (l : List (FOFormula σ m)) (A : RelStruct σ) (a : Fin m → A.Dom) :
    (conjList l).eval A a ↔ ∀ φ ∈ l, φ.eval A a := by
  induction l with
  | nil => simp [conjList]
  | cons φ l ih => simp [conjList, ih]

@[simp]
theorem quantifierRank_not {m : ℕ} (φ : FOFormula σ m) :
    φ.not.quantifierRank = φ.quantifierRank := by
  simp [not, quantifierRank]

@[simp]
theorem quantifierRank_top {m : ℕ} :
    (FOFormula.top (σ := σ) (m := m)).quantifierRank = 0 :=
  rfl

@[simp]
theorem quantifierRank_and {m : ℕ} (φ ψ : FOFormula σ m) :
    (φ.and ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  simp [and, not, quantifierRank]

@[simp]
theorem quantifierRank_or {m : ℕ} (φ ψ : FOFormula σ m) :
    (φ.or ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := by
  simp [or, not, quantifierRank]

@[simp]
theorem quantifierRank_all {m : ℕ} (φ : FOFormula σ (m + 1)) :
    φ.all.quantifierRank = φ.quantifierRank + 1 := by
  simp [all, not, quantifierRank]

theorem quantifierRank_conjList_le {m k : ℕ} (l : List (FOFormula σ m))
    (h : ∀ φ ∈ l, φ.quantifierRank ≤ k) :
    (conjList l).quantifierRank ≤ k := by
  induction l with
  | nil => simp [conjList]
  | cons φ l ih =>
    simp only [conjList, quantifierRank_and, max_le_iff]
    exact ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

end FOFormula

/-! ### Partial Isomorphisms and Ehrenfeucht–Fraïssé Games -/

/-- The map `a i ↦ b i` is a partial isomorphism between `A` and `B`: it preserves equality
and every relation symbol of `σ`. -/
def IsPartialIso {σ : RelSig} {m : ℕ} (A B : RelStruct σ)
    (a : Fin m → A.Dom) (b : Fin m → B.Dom) : Prop :=
  (∀ i j : Fin m, a i = a j ↔ b i = b j) ∧
  (∀ (r : σ.Rel) (v : Fin (σ.arity r) → Fin m), A.rel r (a ∘ v) ↔ B.rel r (b ∘ v))

namespace IsPartialIso

variable {σ : RelSig}

theorem refl {m : ℕ} (A : RelStruct σ) (a : Fin m → A.Dom) :
    IsPartialIso A A a a :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem symm {m : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : IsPartialIso A B a b) : IsPartialIso B A b a :=
  ⟨fun i j => (h.1 i j).symm, fun r v => (h.2 r v).symm⟩

theorem trans {m : ℕ} {A B C : RelStruct σ}
    {a : Fin m → A.Dom} {b : Fin m → B.Dom} {c : Fin m → C.Dom}
    (hab : IsPartialIso A B a b) (hbc : IsPartialIso B C b c) :
    IsPartialIso A C a c :=
  ⟨fun i j => (hab.1 i j).trans (hbc.1 i j), fun r v => (hab.2 r v).trans (hbc.2 r v)⟩

theorem comp {m m' : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : IsPartialIso A B a b) (f : Fin m' → Fin m) :
    IsPartialIso A B (a ∘ f) (b ∘ f) :=
  ⟨fun i j => h.1 (f i) (f j), fun r v => h.2 r (f ∘ v)⟩

end IsPartialIso

/-- `DuplicatorWins k A B a b` asserts that Duplicator has a winning strategy in the `k`-round
Ehrenfeucht–Fraïssé game between `A` and `B` starting from pebble configuration `(a, b)`.

At round `0`, `(a, b)` must be a partial isomorphism. At round `k + 1`, `(a, b)` is a partial
isomorphism and every Spoiler move in either structure can be answered by Duplicator to reach
a `k`-round winning position. (Including `IsPartialIso A B a b` at `k + 1` ensures soundness
and completeness hold unconditionally even for empty structures with `0`-ary relations; when
either domain is nonempty it is redundant, see `DuplicatorWins.succ_iff_of_nonempty`.) -/
def DuplicatorWins {σ : RelSig} :
    ℕ → ∀ {m : ℕ} (A B : RelStruct σ), (Fin m → A.Dom) → (Fin m → B.Dom) → Prop
  | 0, _, A, B, a, b => IsPartialIso A B a b
  | k + 1, _, A, B, a, b =>
    IsPartialIso A B a b ∧
    (∀ x : A.Dom, ∃ y : B.Dom, DuplicatorWins k A B (Fin.snoc a x) (Fin.snoc b y)) ∧
    (∀ y : B.Dom, ∃ x : A.Dom, DuplicatorWins k A B (Fin.snoc a x) (Fin.snoc b y))

namespace DuplicatorWins

variable {σ : RelSig}

/-- Any winning position in a `k`-round EF game is in particular a partial isomorphism. -/
theorem isPartialIso {k m : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : DuplicatorWins k A B a b) : IsPartialIso A B a b := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1

/-- Reflexivity of the `k`-round Ehrenfeucht–Fraïssé equivalence. -/
theorem refl (k : ℕ) {m : ℕ} (A : RelStruct σ) (a : Fin m → A.Dom) :
    DuplicatorWins k A A a a := by
  induction k generalizing m with
  | zero => exact IsPartialIso.refl A a
  | succ k ih =>
    exact ⟨IsPartialIso.refl A a,
      fun x => ⟨x, ih (Fin.snoc a x)⟩,
      fun y => ⟨y, ih (Fin.snoc a y)⟩⟩

/-- Symmetry of the `k`-round Ehrenfeucht–Fraïssé equivalence. -/
theorem symm {k m : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : DuplicatorWins k A B a b) : DuplicatorWins k B A b a := by
  induction k generalizing m with
  | zero => exact IsPartialIso.symm h
  | succ k ih =>
    refine ⟨h.1.symm, ?_, ?_⟩
    · intro y
      obtain ⟨x, hx⟩ := h.2.2 y
      exact ⟨x, ih hx⟩
    · intro x
      obtain ⟨y, hy⟩ := h.2.1 x
      exact ⟨y, ih hy⟩

/-- Transitivity of the `k`-round Ehrenfeucht–Fraïssé equivalence. -/
theorem trans {k m : ℕ} {A B C : RelStruct σ}
    {a : Fin m → A.Dom} {b : Fin m → B.Dom} {c : Fin m → C.Dom}
    (hab : DuplicatorWins k A B a b) (hbc : DuplicatorWins k B C b c) :
    DuplicatorWins k A C a c := by
  induction k generalizing m with
  | zero => exact IsPartialIso.trans hab hbc
  | succ k ih =>
    refine ⟨hab.1.trans hbc.1, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := hab.2.1 x
      obtain ⟨z, hz⟩ := hbc.2.1 y
      exact ⟨z, ih hy hz⟩
    · intro z
      obtain ⟨y, hy⟩ := hbc.2.2 z
      obtain ⟨x, hx⟩ := hab.2.2 y
      exact ⟨x, ih hx hy⟩

/-- Reindexing / restriction invariance of `DuplicatorWins`. -/
theorem comp {k m m' : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : DuplicatorWins k A B a b) (f : Fin m' → Fin m) :
    DuplicatorWins k A B (a ∘ f) (b ∘ f) := by
  induction k generalizing m m' with
  | zero => exact IsPartialIso.comp h f
  | succ k ih =>
    let f' : Fin (m' + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ f)
    have hsnoc : ∀ {α : Type} (u : Fin m → α) (z : α),
        Fin.snoc u z ∘ f' = Fin.snoc (u ∘ f) z := by
      intro α u z
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [f']
      · intro j
        simp [f']
    refine ⟨h.1.comp f, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := h.2.1 x
      refine ⟨y, ?_⟩
      simpa [hsnoc] using ih hy f'
    · intro y
      obtain ⟨x, hx⟩ := h.2.2 y
      refine ⟨x, ?_⟩
      simpa [hsnoc] using ih hx f'

/-- Dropping one round from a winning strategy. -/
theorem pred {k m : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : DuplicatorWins (k + 1) A B a b) : DuplicatorWins k A B a b := by
  induction k generalizing m with
  | zero => exact h.1
  | succ k ih =>
    refine ⟨h.1, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := h.2.1 x
      exact ⟨y, ih hy⟩
    · intro y
      obtain ⟨x, hx⟩ := h.2.2 y
      exact ⟨x, ih hx⟩

/-- Monotonicity of `DuplicatorWins` in the number of rounds: winning for `k` rounds implies
winning for any `k' ≤ k` rounds. -/
theorem mono {k k' m : ℕ} {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (h : DuplicatorWins k A B a b) (hle : k' ≤ k) : DuplicatorWins k' A B a b := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- When either structure has a nonempty domain, the `IsPartialIso` guard at step `k + 1` is
automatically implied by the back-and-forth condition. -/
theorem succ_iff_of_nonempty {k m : ℕ} {A B : RelStruct σ}
    {a : Fin m → A.Dom} {b : Fin m → B.Dom} (hne : Nonempty A.Dom ∨ Nonempty B.Dom) :
    DuplicatorWins (k + 1) A B a b ↔
      (∀ x : A.Dom, ∃ y : B.Dom, DuplicatorWins k A B (Fin.snoc a x) (Fin.snoc b y)) ∧
      (∀ y : B.Dom, ∃ x : A.Dom, DuplicatorWins k A B (Fin.snoc a x) (Fin.snoc b y)) := by
  constructor
  · intro h
    exact h.2
  · rintro ⟨hforth, hback⟩
    refine ⟨?_, hforth, hback⟩
    rcases hne with ⟨⟨x⟩⟩ | ⟨⟨y⟩⟩
    · obtain ⟨y, hy⟩ := hforth x
      have hpi := hy.isPartialIso.comp Fin.castSucc
      simpa [Function.comp_def] using hpi
    · obtain ⟨x, hx⟩ := hback y
      have hpi := hx.isPartialIso.comp Fin.castSucc
      simpa [Function.comp_def] using hpi

end DuplicatorWins

/-! ### Ehrenfeucht–Fraïssé Soundness -/

/-- **Ehrenfeucht–Fraïssé Soundness**: If Duplicator wins the `k`-round EF game starting from
`(a, b)`, then `(A, a)` and `(B, b)` agree on every first-order formula of quantifier rank at
most `k`. -/
theorem duplicatorWins_implies_fo_equiv {σ : RelSig} {k m : ℕ}
    {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (hwin : DuplicatorWins k A B a b) (φ : FOFormula σ m) (hrank : φ.quantifierRank ≤ k) :
    φ.eval A a ↔ φ.eval B b := by
  induction φ generalizing k with
  | eq i j =>
    exact hwin.isPartialIso.1 i j
  | rel r v =>
    exact hwin.isPartialIso.2 r v
  | bot =>
    exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [FOFormula.quantifierRank, max_le_iff] at hrank
    exact imp_congr (ihφ hwin hrank.1) (ihψ hwin hrank.2)
  | ex φ ih =>
    cases k with
    | zero =>
      simp [FOFormula.quantifierRank] at hrank
    | succ k =>
      simp only [FOFormula.quantifierRank, Nat.add_le_add_iff_right] at hrank
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hwin.2.1 x
        exact ⟨y, (ih hy hrank).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := hwin.2.2 y
        exact ⟨x, (ih hx hrank).mpr hy⟩

/-! ### Canonical Hintikka Formulas and Ehrenfeucht–Fraïssé Completeness -/

section Completeness

variable {σ : RelSig}

/-- The finite set of all atomic formulas over a finite relational signature `σ` in `m` free
variables. -/
noncomputable def atomicFormulas (σ : RelSig) [Fintype σ.Rel] (m : ℕ) :
    Finset (FOFormula σ m) :=
  open scoped Classical in
  (Finset.univ.image fun p : Fin m × Fin m => FOFormula.eq p.1 p.2) ∪
  (Finset.univ.image fun p : Σ r : σ.Rel, Fin (σ.arity r) → Fin m => FOFormula.rel p.1 p.2)

theorem mem_atomicFormulas_eq [Fintype σ.Rel] {m : ℕ} (i j : Fin m) :
    FOFormula.eq (σ := σ) i j ∈ atomicFormulas σ m := by
  classical
  simp only [atomicFormulas, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨(i, j), rfl⟩

theorem mem_atomicFormulas_rel [Fintype σ.Rel] {m : ℕ} (r : σ.Rel)
    (v : Fin (σ.arity r) → Fin m) :
    FOFormula.rel r v ∈ atomicFormulas σ m := by
  classical
  simp only [atomicFormulas, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨⟨r, v⟩, rfl⟩

theorem quantifierRank_eq_zero_of_mem_atomicFormulas [Fintype σ.Rel] {m : ℕ}
    {φ : FOFormula σ m} (hφ : φ ∈ atomicFormulas σ m) :
    φ.quantifierRank = 0 := by
  classical
  simp only [atomicFormulas, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hφ
  rcases hφ with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rfl

/-- Given a finite pool `U` of formulas and a subset `S`, `literalConj U S` asserts that each
`φ ∈ U` holds if and only if `φ ∈ S`. -/
noncomputable def literalConj {m : ℕ} (U S : Finset (FOFormula σ m)) : FOFormula σ m :=
  open scoped Classical in
  FOFormula.conjList (U.toList.map fun φ => if φ ∈ S then φ else φ.not)

theorem eval_literalConj {m : ℕ} (U S : Finset (FOFormula σ m))
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    (literalConj U S).eval A a ↔ ∀ φ ∈ U, (φ.eval A a ↔ φ ∈ S) := by
  classical
  simp only [literalConj, FOFormula.eval_conjList, List.mem_map, Finset.mem_toList]
  constructor
  · intro h φ hφ
    have h1 := h _ ⟨φ, hφ, rfl⟩
    by_cases hS : φ ∈ S
    · simp only [if_pos hS] at h1
      exact ⟨fun _ => hS, fun _ => h1⟩
    · simp only [if_neg hS, FOFormula.eval_not] at h1
      exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 hS⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    have h1 := h φ hφ
    by_cases hS : φ ∈ S
    · simpa [if_pos hS] using h1.mpr hS
    · simpa [if_neg hS] using mt h1.mp hS

theorem quantifierRank_literalConj_le {m k : ℕ} (U S : Finset (FOFormula σ m))
    (hU : ∀ φ ∈ U, φ.quantifierRank ≤ k) :
    (literalConj U S).quantifierRank ≤ k := by
  classical
  apply FOFormula.quantifierRank_conjList_le
  intro ψ hψ
  simp only [List.mem_map, Finset.mem_toList] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  split_ifs
  · exact hU φ hφ
  · simpa using hU φ hφ

/-- Given a finite pool `U` of `(m + 1)`-variable formulas and a subset `S`, `exConj U S`
asserts that each `∃ x, ψ` (for `ψ ∈ U`) holds if and only if `ψ ∈ S`. -/
noncomputable def exConj {m : ℕ} (U S : Finset (FOFormula σ (m + 1))) : FOFormula σ m :=
  open scoped Classical in
  FOFormula.conjList (U.toList.map fun ψ => if ψ ∈ S then ψ.ex else ψ.ex.not)

theorem eval_exConj {m : ℕ} (U S : Finset (FOFormula σ (m + 1)))
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    (exConj U S).eval A a ↔ ∀ ψ ∈ U, ((∃ x : A.Dom, ψ.eval A (Fin.snoc a x)) ↔ ψ ∈ S) := by
  classical
  simp only [exConj, FOFormula.eval_conjList, List.mem_map, Finset.mem_toList]
  constructor
  · intro h ψ hψ
    have h1 := h _ ⟨ψ, hψ, rfl⟩
    by_cases hS : ψ ∈ S
    · simp only [if_pos hS, FOFormula.eval] at h1
      exact ⟨fun _ => hS, fun _ => h1⟩
    · simp only [if_neg hS, FOFormula.eval_not, FOFormula.eval] at h1
      exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 hS⟩
  · rintro h _ ⟨ψ, hψ, rfl⟩
    have h1 := h ψ hψ
    by_cases hS : ψ ∈ S
    · simpa [if_pos hS, FOFormula.eval] using h1.mpr hS
    · simpa [if_neg hS, FOFormula.eval] using mt h1.mp hS

theorem quantifierRank_exConj_le {m k : ℕ} (U S : Finset (FOFormula σ (m + 1)))
    (hU : ∀ ψ ∈ U, ψ.quantifierRank ≤ k) :
    (exConj U S).quantifierRank ≤ k + 1 := by
  classical
  apply FOFormula.quantifierRank_conjList_le
  intro χ hχ
  simp only [List.mem_map, Finset.mem_toList] at hχ
  obtain ⟨ψ, hψ, rfl⟩ := hχ
  split_ifs
  · exact Nat.add_le_add_right (hU ψ hψ) 1
  · simpa [FOFormula.quantifierRank] using Nat.add_le_add_right (hU ψ hψ) 1

/-- The finite pool of all canonical rank-`k` Hintikka formulas in `m` free variables over a
finite relational signature `σ`. Crucially, this pool depends only on `σ`, `k`, and `m`, not
on any structure, so completeness holds for arbitrary (including infinite) domains. -/
noncomputable def hintikkaPool (σ : RelSig) [Fintype σ.Rel] :
    ℕ → ∀ (m : ℕ), Finset (FOFormula σ m)
  | 0, m =>
    open scoped Classical in
    (atomicFormulas σ m).powerset.image (literalConj (atomicFormulas σ m))
  | k + 1, m =>
    open scoped Classical in
    ((atomicFormulas σ m).powerset ×ˢ (hintikkaPool σ k (m + 1)).powerset).image fun p =>
      (literalConj (atomicFormulas σ m) p.1).and (exConj (hintikkaPool σ k (m + 1)) p.2)

theorem quantifierRank_le_of_mem_hintikkaPool [Fintype σ.Rel] :
    ∀ (k m : ℕ) {φ : FOFormula σ m}, φ ∈ hintikkaPool σ k m → φ.quantifierRank ≤ k
  | 0, m, φ, hφ => by
    classical
    simp only [hintikkaPool, Finset.mem_image, Finset.mem_powerset] at hφ
    obtain ⟨S, _, rfl⟩ := hφ
    exact quantifierRank_literalConj_le _ _ fun α hα =>
      le_of_eq (quantifierRank_eq_zero_of_mem_atomicFormulas hα)
  | k + 1, m, φ, hφ => by
    classical
    simp only [hintikkaPool, Finset.mem_image, Finset.mem_product, Finset.mem_powerset] at hφ
    obtain ⟨⟨S₀, S₁⟩, _, rfl⟩ := hφ
    simp only [FOFormula.quantifierRank_and, max_le_iff]
    refine ⟨?_, ?_⟩
    · exact quantifierRank_literalConj_le _ _ fun α hα => by
        rw [quantifierRank_eq_zero_of_mem_atomicFormulas hα]
        exact Nat.zero_le _
    · exact quantifierRank_exConj_le _ _ fun ψ hψ =>
        quantifierRank_le_of_mem_hintikkaPool k (m + 1) hψ

/-- The canonical rank-`k` Hintikka (characteristic) formula of `(A, a)` over a finite
relational signature `σ`. -/
noncomputable def hintikkaFormula [Fintype σ.Rel] :
    ℕ → ∀ {m : ℕ} (A : RelStruct σ), (Fin m → A.Dom) → FOFormula σ m
  | 0, m, A, a =>
    open scoped Classical in
    literalConj (atomicFormulas σ m) ((atomicFormulas σ m).filter fun α => α.eval A a)
  | k + 1, m, A, a =>
    open scoped Classical in
    (literalConj (atomicFormulas σ m) ((atomicFormulas σ m).filter fun α => α.eval A a)).and
      (exConj (hintikkaPool σ k (m + 1))
        ((hintikkaPool σ k (m + 1)).filter fun ψ => ∃ x : A.Dom, ψ.eval A (Fin.snoc a x)))

theorem hintikkaFormula_mem_pool [Fintype σ.Rel] (k : ℕ) {m : ℕ}
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    hintikkaFormula k A a ∈ hintikkaPool σ k m := by
  classical
  cases k with
  | zero =>
    simp only [hintikkaFormula, hintikkaPool, Finset.mem_image, Finset.mem_powerset]
    exact ⟨_, Finset.filter_subset _ _, rfl⟩
  | succ k =>
    simp only [hintikkaFormula, hintikkaPool, Finset.mem_image, Finset.mem_product,
      Finset.mem_powerset]
    exact ⟨(_, _), ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, rfl⟩

theorem hintikkaFormula_quantifierRank_le [Fintype σ.Rel] (k : ℕ) {m : ℕ}
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    (hintikkaFormula k A a).quantifierRank ≤ k :=
  quantifierRank_le_of_mem_hintikkaPool k m (hintikkaFormula_mem_pool k A a)

theorem hintikkaFormula_eval_self [Fintype σ.Rel] (k : ℕ) {m : ℕ}
    (A : RelStruct σ) (a : Fin m → A.Dom) :
    (hintikkaFormula k A a).eval A a := by
  classical
  cases k with
  | zero =>
    rw [hintikkaFormula, eval_literalConj]
    intro α hα
    simp [hα]
  | succ k =>
    rw [hintikkaFormula, FOFormula.eval_and, eval_literalConj, eval_exConj]
    refine ⟨fun α hα => by simp [hα], fun ψ hψ => by simp [hψ]⟩

private theorem hintikkaFormula_eval_implies_duplicatorWins [Fintype σ.Rel] (k : ℕ) :
    ∀ {m : ℕ} (A B : RelStruct σ) (a : Fin m → A.Dom) (b : Fin m → B.Dom),
      (hintikkaFormula k A a).eval B b → DuplicatorWins k A B a b := by
  induction k with
  | zero =>
    intro m A B a b h
    classical
    rw [hintikkaFormula, eval_literalConj] at h
    constructor
    · intro i j
      have hij := h (FOFormula.eq i j) (mem_atomicFormulas_eq i j)
      simp only [Finset.mem_filter, mem_atomicFormulas_eq, true_and, FOFormula.eval] at hij
      exact hij.symm
    · intro r v
      have hrv := h (FOFormula.rel r v) (mem_atomicFormulas_rel r v)
      simp only [Finset.mem_filter, mem_atomicFormulas_rel, true_and, FOFormula.eval] at hrv
      exact hrv.symm
  | succ k ih =>
    intro m A B a b h
    classical
    rw [hintikkaFormula, FOFormula.eval_and, eval_literalConj, eval_exConj] at h
    obtain ⟨hatom, hex⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro i j
        have hij := hatom (FOFormula.eq i j) (mem_atomicFormulas_eq i j)
        simp only [Finset.mem_filter, mem_atomicFormulas_eq, true_and, FOFormula.eval] at hij
        exact hij.symm
      · intro r v
        have hrv := hatom (FOFormula.rel r v) (mem_atomicFormulas_rel r v)
        simp only [Finset.mem_filter, mem_atomicFormulas_rel, true_and, FOFormula.eval] at hrv
        exact hrv.symm
    · intro x
      let ψ := hintikkaFormula k A (Fin.snoc a x)
      have hψ_mem : ψ ∈ hintikkaPool σ k (m + 1) := hintikkaFormula_mem_pool k A (Fin.snoc a x)
      have hψ_ex := hex ψ hψ_mem
      simp only [Finset.mem_filter, hψ_mem, true_and] at hψ_ex
      have hB : ∃ y : B.Dom, ψ.eval B (Fin.snoc b y) :=
        hψ_ex.mpr ⟨x, hintikkaFormula_eval_self k A (Fin.snoc a x)⟩
      obtain ⟨y, hy⟩ := hB
      exact ⟨y, ih A B (Fin.snoc a x) (Fin.snoc b y) hy⟩
    · intro y
      let ψ := hintikkaFormula k B (Fin.snoc b y)
      have hψ_mem : ψ ∈ hintikkaPool σ k (m + 1) := hintikkaFormula_mem_pool k B (Fin.snoc b y)
      have hψ_ex := hex ψ hψ_mem
      simp only [Finset.mem_filter, hψ_mem, true_and] at hψ_ex
      have hA : ∃ x : A.Dom, ψ.eval A (Fin.snoc a x) :=
        hψ_ex.mp ⟨y, hintikkaFormula_eval_self k B (Fin.snoc b y)⟩
      obtain ⟨x, hx⟩ := hA
      exact ⟨x, (ih B A (Fin.snoc b y) (Fin.snoc a x) hx).symm⟩

/-- Characteristic property of the rank-`k` Hintikka formula: `(B, b)` satisfies the rank-`k`
Hintikka formula of `(A, a)` if and only if Duplicator wins the `k`-round EF game between
`(A, a)` and `(B, b)`. -/
theorem hintikkaFormula_eval_iff [Fintype σ.Rel] (k : ℕ) {m : ℕ}
    (A B : RelStruct σ) (a : Fin m → A.Dom) (b : Fin m → B.Dom) :
    (hintikkaFormula k A a).eval B b ↔ DuplicatorWins k A B a b :=
  ⟨hintikkaFormula_eval_implies_duplicatorWins k A B a b, fun hwin =>
    (duplicatorWins_implies_fo_equiv hwin (hintikkaFormula k A a)
      (hintikkaFormula_quantifierRank_le k A a)).mp (hintikkaFormula_eval_self k A a)⟩

/-- **Ehrenfeucht–Fraïssé Completeness**: Over any finite relational signature `[Fintype σ.Rel]`,
if `(A, a)` and `(B, b)` agree on all first-order formulas of quantifier rank at most `k`, then
Duplicator has a winning strategy in the `k`-round EF game. -/
theorem fo_equiv_implies_duplicatorWins [Fintype σ.Rel] {k m : ℕ}
    {A B : RelStruct σ} {a : Fin m → A.Dom} {b : Fin m → B.Dom}
    (heq : ∀ φ : FOFormula σ m, φ.quantifierRank ≤ k → (φ.eval A a ↔ φ.eval B b)) :
    DuplicatorWins k A B a b :=
  (hintikkaFormula_eval_iff k A B a b).mp
    ((heq (hintikkaFormula k A a) (hintikkaFormula_quantifierRank_le k A a)).mp
      (hintikkaFormula_eval_self k A a))

/-- **The Ehrenfeucht–Fraïssé Theorem**: Over a finite relational signature, Duplicator wins the
`k`-round game between `(A, a)` and `(B, b)` if and only if `(A, a)` and `(B, b)` agree on all
first-order formulas of quantifier rank at most `k`. -/
theorem duplicatorWins_iff_fo_equiv [Fintype σ.Rel] {k m : ℕ}
    (A B : RelStruct σ) (a : Fin m → A.Dom) (b : Fin m → B.Dom) :
    DuplicatorWins k A B a b ↔
      ∀ φ : FOFormula σ m, φ.quantifierRank ≤ k → (φ.eval A a ↔ φ.eval B b) :=
  ⟨duplicatorWins_implies_fo_equiv, fo_equiv_implies_duplicatorWins⟩

end Completeness

/-! ### Application: Finite Linear Orders and Inexpressibility of EVEN -/

/-- The relational signature of linear orders, consisting of a single binary relation `<`. -/
def linOrderSig : RelSig where
  Rel := Unit
  arity := fun _ => 2

/-- The finite linear order of size `n`, with domain `Fin n` and the standard strict order `<`. -/
def finLinearOrder (n : ℕ) : RelStruct linOrderSig where
  Dom := Fin n
  rel := fun _ v => v ⟨0, Nat.zero_lt_two⟩ < v ⟨1, Nat.one_lt_two⟩

section LinearOrderEF

/-- Extended coordinates for a pebble tuple `a : Fin r → Fin m`, shifting domain elements by `+1`
into `{1, ..., m}` and adjoining virtual left (`0`) and right (`m + 1`) endpoints. -/
private def extCoord {m r : ℕ} (a : Fin r → Fin m) : Fin r ⊕ Bool → ℕ
  | .inl i => (a i).val + 1
  | .inr false => 0
  | .inr true => m + 1

private theorem extCoord_le {m r : ℕ} (a : Fin r → Fin m) (p : Fin r ⊕ Bool) :
    extCoord a p ≤ m + 1 := by
  cases p with
  | inl i => exact Nat.succ_le_succ (Nat.le_of_lt (a i).isLt)
  | inr b => cases b <;> simp [extCoord]

/-- The `2 ^ k`-capped distance-matching invariant between pebbled finite linear orders:
extended points (pebbles plus virtual endpoints `0` and `m + 1` / `n + 1`) have the same
relative order, and every pairwise distance agrees up to threshold `2 ^ k`. -/
private def LinOrderMatch (k m n : ℕ) {r : ℕ} (a : Fin r → Fin m) (b : Fin r → Fin n) : Prop :=
  ∀ p q : Fin r ⊕ Bool,
    (extCoord a p < extCoord a q ↔ extCoord b p < extCoord b q) ∧
    min (extCoord a q - extCoord a p) (2 ^ k) = min (extCoord b q - extCoord b p) (2 ^ k)

private theorem LinOrderMatch.symm {k m n r : ℕ} {a : Fin r → Fin m} {b : Fin r → Fin n}
    (h : LinOrderMatch k m n a b) : LinOrderMatch k n m b a :=
  fun p q => ⟨(h p q).1.symm, (h p q).2.symm⟩

private theorem LinOrderMatch.le_iff {k m n r : ℕ} {a : Fin r → Fin m} {b : Fin r → Fin n}
    (h : LinOrderMatch k m n a b) (p q : Fin r ⊕ Bool) :
    extCoord a p ≤ extCoord a q ↔ extCoord b p ≤ extCoord b q := by
  rw [← not_lt, ← not_lt, (h q p).1]

private theorem LinOrderMatch.isPartialIso {k m n r : ℕ}
    {a : Fin r → Fin m} {b : Fin r → Fin n} (h : LinOrderMatch k m n a b) :
    IsPartialIso (finLinearOrder m) (finLinearOrder n) a b := by
  constructor
  · intro i j
    have hle1 := h.le_iff (.inl i) (.inl j)
    have hle2 := h.le_iff (.inl j) (.inl i)
    simp only [extCoord, Nat.add_le_add_iff_right] at hle1 hle2
    constructor
    · intro hij
      exact Fin.ext (le_antisymm (hle1.mp (le_of_eq (congrArg Fin.val hij)))
        (hle2.mp (le_of_eq (congrArg Fin.val hij.symm))))
    · intro hij
      exact Fin.ext (le_antisymm (hle1.mpr (le_of_eq (congrArg Fin.val hij)))
        (hle2.mpr (le_of_eq (congrArg Fin.val hij.symm))))
  · intro _ v
    have hlt := (h (.inl (v ⟨0, Nat.zero_lt_two⟩)) (.inl (v ⟨1, Nat.one_lt_two⟩))).1
    simp only [extCoord, Nat.add_lt_add_iff_right] at hlt
    exact hlt

private theorem min_eq_of_min_eq_of_le {a b T₁ T₂ : ℕ}
    (h : min a T₂ = min b T₂) (hT : T₁ ≤ T₂) : min a T₁ = min b T₁ := by
  omega

private theorem min_add_eq {a₁ a₂ b₁ b₂ T : ℕ}
    (h₁ : min a₁ T = min b₁ T) (h₂ : min a₂ T = min b₂ T) :
    min (a₁ + a₂) T = min (b₁ + b₂) T := by
  omega

/-- Auxiliary helper to split a `Fin (r + 1) ⊕ Bool` index into either an existing extended
point in `Fin r ⊕ Bool` or the newly added pebble `Fin.last r`. -/
private def splitExt {r : ℕ} : Fin (r + 1) ⊕ Bool → Option (Fin r ⊕ Bool)
  | .inl i => Fin.lastCases none (fun j => some (.inl j)) i
  | .inr b => some (.inr b)

private theorem extCoord_snoc_eq_old {m r : ℕ} (a : Fin r → Fin m) (x : Fin m)
    {p : Fin (r + 1) ⊕ Bool} {p₀ : Fin r ⊕ Bool} (hp : splitExt p = some p₀) :
    extCoord (Fin.snoc a x) p = extCoord a p₀ := by
  cases p with
  | inl i =>
    refine Fin.lastCases ?_ ?_ i hp
    · simp [splitExt]
    · intro j hj
      simp only [splitExt, Fin.lastCases_castSucc, Option.some.injEq] at hj
      subst hj
      simp [extCoord]
  | inr b =>
    simp only [splitExt, Option.some.injEq] at hp
    subst hp
    cases b <;> rfl

private theorem extCoord_snoc_eq_new {m r : ℕ} (a : Fin r → Fin m) (x : Fin m)
    {p : Fin (r + 1) ⊕ Bool} (hp : splitExt p = none) :
    extCoord (Fin.snoc a x) p = x.val + 1 := by
  cases p with
  | inl i =>
    refine Fin.lastCases ?_ ?_ i hp
    · intro _
      simp [extCoord]
    · intro j hj
      simp [splitExt] at hj
  | inr b =>
    simp [splitExt] at hp

private theorem LinOrderMatch.forth {k m n r : ℕ} {a : Fin r → Fin m} {b : Fin r → Fin n}
    (h : LinOrderMatch (k + 1) m n a b) (x : Fin m) :
    ∃ y : Fin n, LinOrderMatch k m n (Fin.snoc a x) (Fin.snoc b y) := by
  have hT_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hT_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  let w : ℕ := x.val + 1
  have hw_pos : 0 < w := Nat.succ_pos _
  have hw_lt : w < m + 1 := Nat.succ_lt_succ x.isLt
  by_cases hex : ∃ p : Fin r ⊕ Bool, extCoord a p = w
  · obtain ⟨p₀, hp₀⟩ := hex
    cases p₀ with
    | inr e =>
      cases e
      · simp only [extCoord] at hp₀
        omega
      · simp only [extCoord] at hp₀
        omega
    | inl i₀ =>
      refine ⟨b i₀, fun p q => ?_⟩
      have hcoord : ∀ s : Fin (r + 1) ⊕ Bool,
          ∃ s₀ : Fin r ⊕ Bool,
            extCoord (Fin.snoc a x) s = extCoord a s₀ ∧
            extCoord (Fin.snoc b (b i₀)) s = extCoord b s₀ := by
        intro s
        cases hs : splitExt s with
        | some s₀ =>
          exact ⟨s₀, extCoord_snoc_eq_old a x hs, extCoord_snoc_eq_old b (b i₀) hs⟩
        | none =>
          refine ⟨.inl i₀, ?_, ?_⟩
          · rw [extCoord_snoc_eq_new a x hs, hp₀]
          · rw [extCoord_snoc_eq_new b (b i₀) hs]; rfl
      obtain ⟨p', hp'a, hp'b⟩ := hcoord p
      obtain ⟨q', hq'a, hq'b⟩ := hcoord q
      rw [hp'a, hp'b, hq'a, hq'b]
      exact ⟨(h p' q').1, min_eq_of_min_eq_of_le (h p' q').2 hT_le⟩
  · push Not at hex
    let L : Finset (Fin r ⊕ Bool) := Finset.univ.filter fun p => extCoord a p < w
    let R : Finset (Fin r ⊕ Bool) := Finset.univ.filter fun p => w < extCoord a p
    have hL_ne : L.Nonempty := ⟨.inr false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_pos⟩⟩
    have hR_ne : R.Nonempty := ⟨.inr true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩⟩
    obtain ⟨pL, hpL_mem, hpL_max⟩ := Finset.exists_max_image L (extCoord a) hL_ne
    obtain ⟨pR, hpR_mem, hpR_min⟩ := Finset.exists_min_image R (extCoord a) hR_ne
    have hu_lt : extCoord a pL < w := (Finset.mem_filter.mp hpL_mem).2
    have hw_lt_v : w < extCoord a pR := (Finset.mem_filter.mp hpR_mem).2
    have huv_lt : extCoord a pL < extCoord a pR := lt_trans hu_lt hw_lt_v
    have hu'v'_lt : extCoord b pL < extCoord b pR := (h pL pR).1.mp huv_lt
    have hv'_le : extCoord b pR ≤ n + 1 := extCoord_le b pR
    have hgap : min (extCoord a pR - extCoord a pL) (2 * 2 ^ k) =
        min (extCoord b pR - extCoord b pL) (2 * 2 ^ k) := by
      simpa [hpow] using (h pL pR).2
    let u := extCoord a pL
    let v := extCoord a pR
    let u' := extCoord b pL
    let v' := extCoord b pR
    let T := 2 ^ k
    have hchoose : ∃ w' : ℕ, u' < w' ∧ w' < v' ∧
        min (w - u) T = min (w' - u') T ∧ min (v - w) T = min (v' - w') T := by
      by_cases h1 : w - u < T
      · exact ⟨u' + (w - u), by omega, by omega, by omega, by omega⟩
      · by_cases h2 : v - w < T
        · exact ⟨v' - (v - w), by omega, by omega, by omega, by omega⟩
        · exact ⟨u' + T, by omega, by omega, by omega, by omega⟩
    obtain ⟨w', hu'_lt_w', hw'_lt_v', hmatchL, hmatchR⟩ := hchoose
    have hy_lt : w' - 1 < n := by omega
    let y : Fin n := ⟨w' - 1, hy_lt⟩
    have hy_val : y.val + 1 = w' := by
      change w' - 1 + 1 = w'
      omega
    refine ⟨y, fun p q => ?_⟩
    cases hp : splitExt p with
    | some p₀ =>
      cases hq : splitExt q with
      | some q₀ =>
        rw [extCoord_snoc_eq_old a x hp, extCoord_snoc_eq_old a x hq,
          extCoord_snoc_eq_old b y hp, extCoord_snoc_eq_old b y hq]
        exact ⟨(h p₀ q₀).1, min_eq_of_min_eq_of_le (h p₀ q₀).2 hT_le⟩
      | none =>
        rw [extCoord_snoc_eq_old a x hp, extCoord_snoc_eq_new a x hq,
          extCoord_snoc_eq_old b y hp, extCoord_snoc_eq_new b y hq, hy_val]
        rcases lt_or_gt_of_ne (hex p₀) with hlt | hgt
        · have hp₀_le_u : extCoord a p₀ ≤ u :=
            hpL_max p₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hp₀_le_u' : extCoord b p₀ ≤ u' := (h.le_iff p₀ pL).mp hp₀_le_u
          have hdist_p₀_u : min (u - extCoord a p₀) T = min (u' - extCoord b p₀) T :=
            min_eq_of_min_eq_of_le (h p₀ pL).2 hT_le
          refine ⟨⟨fun _ => lt_of_le_of_lt hp₀_le_u' hu'_lt_w', fun _ => hlt⟩, ?_⟩
          have ha_split : w - extCoord a p₀ = (w - u) + (u - extCoord a p₀) := by omega
          have hb_split : w' - extCoord b p₀ = (w' - u') + (u' - extCoord b p₀) := by omega
          rw [ha_split, hb_split]
          exact min_add_eq hmatchL hdist_p₀_u
        · have hv_le_p₀ : v ≤ extCoord a p₀ :=
            hpR_min p₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          have hv'_le_p₀ : v' ≤ extCoord b p₀ := (h.le_iff pR p₀).mp hv_le_p₀
          refine ⟨⟨fun h1 => absurd h1 (not_lt.mpr (le_of_lt hgt)),
            fun h1 => absurd h1 (not_lt.mpr (le_of_lt (lt_of_lt_of_le hw'_lt_v' hv'_le_p₀)))⟩, ?_⟩
          have ha_zero : w - extCoord a p₀ = 0 := Nat.sub_eq_zero_of_le (le_of_lt hgt)
          have hb_zero : w' - extCoord b p₀ = 0 :=
            Nat.sub_eq_zero_of_le (le_of_lt (lt_of_lt_of_le hw'_lt_v' hv'_le_p₀))
          rw [ha_zero, hb_zero]
    | none =>
      cases hq : splitExt q with
      | some q₀ =>
        rw [extCoord_snoc_eq_new a x hp, extCoord_snoc_eq_old a x hq,
          extCoord_snoc_eq_new b y hp, extCoord_snoc_eq_old b y hq, hy_val]
        rcases lt_or_gt_of_ne (hex q₀) with hlt | hgt
        · have hq₀_le_u : extCoord a q₀ ≤ u :=
            hpL_max q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hq₀_le_u' : extCoord b q₀ ≤ u' := (h.le_iff q₀ pL).mp hq₀_le_u
          refine ⟨⟨fun h1 => absurd h1 (not_lt.mpr (le_of_lt hlt)),
            fun h1 => absurd h1 (not_lt.mpr (le_of_lt (lt_of_le_of_lt hq₀_le_u' hu'_lt_w')))⟩, ?_⟩
          have ha_zero : extCoord a q₀ - w = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
          have hb_zero : extCoord b q₀ - w' = 0 :=
            Nat.sub_eq_zero_of_le (le_of_lt (lt_of_le_of_lt hq₀_le_u' hu'_lt_w'))
          rw [ha_zero, hb_zero]
        · have hv_le_q₀ : v ≤ extCoord a q₀ :=
            hpR_min q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          have hv'_le_q₀ : v' ≤ extCoord b q₀ := (h.le_iff pR q₀).mp hv_le_q₀
          have hdist_v_q₀ : min (extCoord a q₀ - v) T = min (extCoord b q₀ - v') T :=
            min_eq_of_min_eq_of_le (h pR q₀).2 hT_le
          refine ⟨⟨fun _ => lt_of_lt_of_le hw'_lt_v' hv'_le_q₀, fun _ => hgt⟩, ?_⟩
          have ha_split : extCoord a q₀ - w = (extCoord a q₀ - v) + (v - w) := by omega
          have hb_split : extCoord b q₀ - w' = (extCoord b q₀ - v') + (v' - w') := by omega
          rw [ha_split, hb_split]
          exact min_add_eq hdist_v_q₀ hmatchR
      | none =>
        rw [extCoord_snoc_eq_new a x hp, extCoord_snoc_eq_new a x hq,
          extCoord_snoc_eq_new b y hp, extCoord_snoc_eq_new b y hq]
        simp

private theorem LinOrderMatch.duplicatorWins :
    ∀ {k m n r : ℕ} {a : Fin r → Fin m} {b : Fin r → Fin n},
      LinOrderMatch k m n a b →
      DuplicatorWins k (finLinearOrder m) (finLinearOrder n) a b
  | 0, _, _, _, _, _, h => h.isPartialIso
  | k + 1, _, _, _, _, _, h => by
    refine ⟨h.isPartialIso, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := h.forth x
      exact ⟨y, hy.duplicatorWins⟩
    · intro y
      obtain ⟨x, hx⟩ := h.symm.forth y
      exact ⟨x, hx.symm.duplicatorWins⟩

/-- Sharp Linear Order EF Indistinguishability: if `2 ^ k ≤ m + 1` and `2 ^ k ≤ n + 1` (i.e.,
`m, n ≥ 2 ^ k - 1`), then Duplicator wins the `k`-round EF game between the finite linear
orders of sizes `m` and `n`. -/
theorem finLinearOrder_duplicatorWins_of_le_succ {k m n : ℕ}
    (hm : 2 ^ k ≤ m + 1) (hn : 2 ^ k ≤ n + 1) :
    DuplicatorWins k (finLinearOrder m) (finLinearOrder n) Fin.elim0 Fin.elim0 := by
  apply LinOrderMatch.duplicatorWins
  intro p q
  cases p with
  | inl i => exact Fin.elim0 i
  | inr b₁ =>
    cases q with
    | inl j => exact Fin.elim0 j
    | inr b₂ =>
      cases b₁ <;> cases b₂
      · simp [extCoord]
      · simp only [extCoord, Nat.zero_lt_succ, true_and]
        omega
      · simp [extCoord]
      · simp [extCoord]

/-- **Linear Order EF Indistinguishability**: Any two finite linear orders of sizes `m, n ≥ 2 ^ k`
are indistinguishable in the `k`-round Ehrenfeucht–Fraïssé game. -/
theorem finLinearOrder_duplicatorWins {k m n : ℕ} (hm : 2 ^ k ≤ m) (hn : 2 ^ k ≤ n) :
    DuplicatorWins k (finLinearOrder m) (finLinearOrder n) Fin.elim0 Fin.elim0 :=
  finLinearOrder_duplicatorWins_of_le_succ (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hn)

end LinearOrderEF

/-- **Inexpressibility of EVEN over Finite Linear Orders**: There is no first-order sentence `φ`
in the language of linear orders that holds in `finLinearOrder n` if and only if `n` is even. -/
theorem even_not_fo_definable_linearOrder :
    ¬ ∃ φ : FOFormula linOrderSig 0,
      ∀ n : ℕ, φ.eval (finLinearOrder n) Fin.elim0 ↔ Even n := by
  rintro ⟨φ, hφ⟩
  let k := φ.quantifierRank
  have hwin :
      DuplicatorWins k (finLinearOrder (2 ^ k)) (finLinearOrder (2 ^ k + 1))
        Fin.elim0 Fin.elim0 :=
    finLinearOrder_duplicatorWins le_rfl (Nat.le_succ _)
  have hequiv :
      φ.eval (finLinearOrder (2 ^ k)) Fin.elim0 ↔
        φ.eval (finLinearOrder (2 ^ k + 1)) Fin.elim0 :=
    duplicatorWins_implies_fo_equiv hwin φ le_rfl
  rw [hφ (2 ^ k), hφ (2 ^ k + 1), Nat.even_add_one] at hequiv
  exact iff_not_self hequiv

end ComplexityTheory
