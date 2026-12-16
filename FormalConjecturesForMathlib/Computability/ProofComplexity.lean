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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution Proof Complexity and the Ben-Sasson–Wigderson (2001) Size–Width Trade-offs

This file formalizes propositional Resolution proof complexity, the landmark size–width
trade-offs of Ben-Sasson and Wigderson (JACM 2001), the subadditive complexity measure
method, unconditional exponential lower bounds for Tseitin formulas on expanding graphs
and the Pigeonhole Principle (`PHP_n^{n+1}` / 3-CNF `EPHP_n`), and the abstract
Cook–Reckhow (1979) equivalence for `NP = coNP`.

## Main Definitions and Results

1. **CNF Formulas and Resolution Proofs**:
   - `ResLiteral n`, `Clause n`, `CNF n`, `Clause.width`, `CNF.width`, `Clause.eval`,
     `CNF.eval`, `CNF.IsUnsat`.
   - `ResProof F C` (line-based DAG Resolution derivation), `TreeResProof F C`
     (inductive tree-like Resolution derivation), `minResWidth F`.
   - `resolution_sound` and `resolution_refutation_complete`.

2. **Ben-Sasson–Wigderson (2001) Size–Width Trade-offs**:
   - `restrictCNF`, `restrictProof`, `restrictTreeProof`.
   - `width_lift_restriction` (BSW Lemma 3.1) and `width_combine_restrictions` (BSW Lemma 3.2).
   - `treeRes_size_ge_two_pow_width_gap` (BSW Theorem 3.3 / Corollary 3.4):
     `2 ^ (minResWidth F - F.width) ≤ π.treeSize`.
   - `dagRes_size_width_tradeoff` (BSW Theorem 3.5) and `dagRes_size_ge_exp` (BSW Corollary 3.6):
     `Real.exp (((minResWidth F - F.width - 1 : ℕ) : ℝ) ^ 2 / (8 * n)) ≤ (π.size : ℝ)`.

3. **Subadditive Measure, Tseitin Formulas, and Pigeonhole Principle**:
   - `bsw_subadditive_measure_exists_mid`: existence of a mid-measure clause in any refutation.
   - `TseitinCNF G χ`, `tseitin_unsat`, `tseitin_width_le_maxDeg`,
     `tseitin_minResWidth_ge_expansion`, and `tseitin_dagRes_size_ge_exp`.
   - `phpCNF n`, `ephpCNF n`, `php_unsat`, `ephp_unsat`, `ephp_width_le_three`,
     `php_minResWidth_ge`, `ephp_minResWidth_ge`, and `ephp_treeRes_size_ge_exp`.

4. **Abstract Cook–Reckhow Proof-System Bridge**:
   - `AbstractProofSystem` and `exists_polyBounded_iff_coNP_eq_NP`.

## References

- Eli Ben-Sasson and Avi Wigderson. *Short Proofs are Narrow — Resolution Made Simple*.
  Journal of the ACM, 48(2):149–169, 2001.
- Stephen A. Cook and Robert A. Reckhow. *The Relative Efficiency of Propositional Proof
  Systems*. Journal of Symbolic Logic, 44(1):36–50, 1979.
- Armin Haken. *The Intractability of Resolution*. Theoretical Computer Science, 39:297–308, 1985.
- Alasdair Urquhart. *Hard Examples for Resolution*. Journal of the ACM, 34(1):209–219, 1987.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Literals, Clauses, CNFs, and Resolution Proofs -/

/-- A propositional literal over `n` Boolean variables: `(v, true)` is `x_v` and
`(v, false)` is `¬x_v`. -/
abbrev ResLiteral (n : ℕ) := Fin n × Bool

/-- Negation of a literal. -/
def ResLiteral.neg {n : ℕ} (ℓ : ResLiteral n) : ResLiteral n := (ℓ.1, !ℓ.2)

@[simp] theorem ResLiteral.neg_neg {n : ℕ} (ℓ : ResLiteral n) : ℓ.neg.neg = ℓ := by
  cases ℓ with
  | mk v b => simp [ResLiteral.neg]

@[simp] theorem ResLiteral.neg_ne_self {n : ℕ} (ℓ : ResLiteral n) : ℓ.neg ≠ ℓ := by
  cases ℓ with
  | mk v b => simp [ResLiteral.neg]

@[simp] theorem ResLiteral.self_ne_neg {n : ℕ} (ℓ : ResLiteral n) : ℓ ≠ ℓ.neg :=
  ℓ.neg_ne_self.symm

theorem ResLiteral.neg_inj {n : ℕ} {ℓ₁ ℓ₂ : ResLiteral n} (h : ℓ₁.neg = ℓ₂.neg) :
    ℓ₁ = ℓ₂ := by
  have := congrArg ResLiteral.neg h
  simpa using this

/-- A clause over `n` variables is a finite disjunction of literals. -/
abbrev Clause (n : ℕ) := Finset (ResLiteral n)

/-- A CNF formula over `n` variables is a finite conjunction of clauses. -/
abbrev CNF (n : ℕ) := Finset (Clause n)

/-- The width of a clause is its number of literals. -/
def Clause.width {n : ℕ} (C : Clause n) : ℕ := C.card

/-- The width of a CNF formula is the maximum width of its clauses. -/
def CNF.width {n : ℕ} (F : CNF n) : ℕ := F.sup Clause.width

theorem Clause.width_le_cnf_width {n : ℕ} {F : CNF n} {C : Clause n} (hC : C ∈ F) :
    C.width ≤ F.width :=
  Finset.le_sup (f := Clause.width) hC

theorem CNF.width_le_iff {n : ℕ} {F : CNF n} {w : ℕ} :
    F.width ≤ w ↔ ∀ C ∈ F, C.width ≤ w :=
  Finset.sup_le_iff

/-- A truth assignment `α : Fin n → Bool` satisfies a clause `C` if it satisfies at least one
literal in `C`. -/
def Clause.eval {n : ℕ} (α : Fin n → Bool) (C : Clause n) : Prop :=
  ∃ ℓ ∈ C, α ℓ.1 = ℓ.2

/-- A truth assignment satisfies a CNF formula if it satisfies every clause in it. -/
def CNF.eval {n : ℕ} (α : Fin n → Bool) (F : CNF n) : Prop :=
  ∀ C ∈ F, C.eval α

/-- A CNF formula is unsatisfiable if no truth assignment satisfies it. -/
def CNF.IsUnsat {n : ℕ} (F : CNF n) : Prop :=
  ∀ α : Fin n → Bool, ¬ F.eval α

@[simp] theorem Clause.eval_empty {n : ℕ} (α : Fin n → Bool) :
    ¬ (∅ : Clause n).eval α := by
  rintro ⟨ℓ, hℓ, _⟩
  exact Finset.notMem_empty ℓ hℓ

theorem Clause.eval_mono {n : ℕ} {α : Fin n → Bool} {C₁ C₂ : Clause n}
    (hsub : C₁ ⊆ C₂) (h : C₁.eval α) : C₂.eval α := by
  rcases h with ⟨ℓ, hℓ, hval⟩
  exact ⟨ℓ, hsub hℓ, hval⟩

/-- The resolvent of clauses `C₁` and `C₂` on variable `v`: removes `(v, true)` from `C₁`
and `(v, false)` from `C₂` and takes their union. -/
def resolvent {n : ℕ} (C₁ C₂ : Clause n) (v : Fin n) : Clause n :=
  C₁.erase (v, true) ∪ C₂.erase (v, false)

theorem resolvent_sound {n : ℕ} {α : Fin n → Bool} {C₁ C₂ : Clause n} {v : Fin n}
    (h₁ : C₁.eval α) (h₂ : C₂.eval α) : (resolvent C₁ C₂ v).eval α := by
  cases hv : α v with
  | false =>
    rcases h₁ with ⟨ℓ, hℓ, hval⟩
    refine ⟨ℓ, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hℓ⟩), hval⟩
    intro heq
    rw [heq] at hval
    simp [hv] at hval
  | true =>
    rcases h₂ with ⟨ℓ, hℓ, hval⟩
    refine ⟨ℓ, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hℓ⟩), hval⟩
    intro heq
    rw [heq] at hval
    simp [hv] at hval

theorem resolvent_insert {n : ℕ} (C₁ C₂ : Clause n) (v : Fin n) (ℓ : ResLiteral n) :
    resolvent (insert ℓ C₁) (insert ℓ C₂) v = insert ℓ (resolvent C₁ C₂ v) := by
  ext m
  simp only [resolvent, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
  rcases ℓ with ⟨u, b⟩
  by_cases huv : u = v
  · subst huv
    cases b <;>
    · constructor
      · rintro (⟨h1, rfl | h2⟩ | ⟨h1, rfl | h2⟩) <;> simp_all
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
  · have h1 : (u, b) ≠ (v, true) := by intro h; exact huv (congrArg Prod.fst h)
    have h2 : (u, b) ≠ (v, false) := by intro h; exact huv (congrArg Prod.fst h)
    constructor
    · rintro (⟨hm, rfl | hC⟩ | ⟨hm, rfl | hC⟩) <;> simp_all
    · rintro (rfl | ⟨hm, hC⟩ | ⟨hm, hC⟩) <;> simp_all

/-- A single valid Resolution derivation step from previous clauses `prev` and CNF `F`. -/
def ValidStep {n : ℕ} (F : CNF n) (prev : List (Clause n)) (C : Clause n) : Prop :=
  C ∈ F ∨
  (∃ D ∈ prev, D ⊆ C) ∨
  (∃ D₁ ∈ prev, ∃ D₂ ∈ prev, ∃ v : Fin n, C = resolvent D₁ D₂ v)

theorem ValidStep.mono_prev {n : ℕ} {F : CNF n} {prev₁ prev₂ : List (Clause n)} {C : Clause n}
    (hsub : ∀ D ∈ prev₁, D ∈ prev₂) (h : ValidStep F prev₁ C) : ValidStep F prev₂ C := by
  rcases h with hAx | ⟨D, hD, hDC⟩ | ⟨D₁, hD₁, D₂, hD₂, v, rfl⟩
  · exact Or.inl hAx
  · exact Or.inr (Or.inl ⟨D, hsub D hD, hDC⟩)
  · exact Or.inr (Or.inr ⟨D₁, hsub D₁ hD₁, D₂, hsub D₂ hD₂, v, rfl⟩)

/-- Validity of a sequence of Resolution derivation lines from CNF `F`. -/
def ValidLines {n : ℕ} (F : CNF n) (L : List (Clause n)) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), ValidStep F (L.take i) L[i]

theorem ValidLines.nil {n : ℕ} (F : CNF n) : ValidLines F [] := by
  intro i hi
  simp at hi

theorem ValidLines.snoc {n : ℕ} {F : CNF n} {L : List (Clause n)} {C : Clause n}
    (hL : ValidLines F L) (hC : ValidStep F L C) : ValidLines F (L ++ [C]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < L.length
  · have htake : (L ++ [C]).take i = L.take i := by
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    rw [htake, List.getElem_append_left hlt]
    exact hL i hlt
  · have heq : i = L.length := by omega
    subst heq
    have htake : (L ++ [C]).take L.length = L := by
      simp
    rw [htake, List.getElem_append_right (le_refl _)]
    simpa using hC

theorem ValidLines.snoc_iff {n : ℕ} {F : CNF n} {L : List (Clause n)} {C : Clause n} :
    ValidLines F (L ++ [C]) ↔ ValidLines F L ∧ ValidStep F L C := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : i < (L ++ [C]).length := by simp; omega
      have hstep := h i hi'
      rw [List.take_append_of_le_length (Nat.le_of_lt hi), List.getElem_append_left hi] at hstep
      exact hstep
    · have hi' : L.length < (L ++ [C]).length := by simp
      have hstep := h L.length hi'
      simpa using hstep
  · rintro ⟨hL, hC⟩
    exact hL.snoc hC

theorem ValidLines.append {n : ℕ} {F : CNF n} {L₁ L₂ : List (Clause n)}
    (h₁ : ValidLines F L₁) (h₂ : ValidLines F L₂) : ValidLines F (L₁ ++ L₂) := by
  induction L₂ using List.reverseRecOn with
  | nil => simpa using h₁
  | append_singleton L C ih =>
    rw [ValidLines.snoc_iff] at h₂
    rw [← List.append_assoc]
    exact (ih h₂.1).snoc (h₂.2.mono_prev (fun D hD => List.mem_append_right L₁ hD))

/-- A DAG Resolution proof deriving clause `C` from CNF `F`. -/
structure ResProof {n : ℕ} (F : CNF n) (C : Clause n) where
  lines : List (Clause n)
  nonempty : lines ≠ []
  last_eq : lines.getLast nonempty = C
  valid : ValidLines F lines

/-- The size (number of lines) of a DAG Resolution proof. -/
def ResProof.size {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C) : ℕ :=
  π.lines.length

theorem ResProof.size_pos {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C) :
    0 < π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- The width of a list of clauses is the maximum width of its clauses. -/
def listWidth {n : ℕ} (L : List (Clause n)) : ℕ :=
  L.foldr (fun C acc => max C.width acc) 0

theorem le_listWidth_of_mem {n : ℕ} {L : List (Clause n)} {C : Clause n} (hC : C ∈ L) :
    C.width ≤ listWidth L := by
  induction L with
  | nil => simp at hC
  | cons D L ih =>
    simp only [listWidth, List.foldr_cons]
    rcases List.mem_cons.mp hC with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem listWidth_le_iff {n : ℕ} {L : List (Clause n)} {w : ℕ} :
    listWidth L ≤ w ↔ ∀ C ∈ L, C.width ≤ w := by
  induction L with
  | nil => simp [listWidth]
  | cons D L ih =>
    simp only [listWidth, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

theorem listWidth_append {n : ℕ} (L₁ L₂ : List (Clause n)) :
    listWidth (L₁ ++ L₂) = max (listWidth L₁) (listWidth L₂) := by
  apply le_antisymm
  · rw [listWidth_le_iff]
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact le_trans (le_listWidth_of_mem h) (le_max_left _ _)
    · exact le_trans (le_listWidth_of_mem h) (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [listWidth_le_iff]
      intro C hC
      exact le_listWidth_of_mem (List.mem_append_left _ hC)
    · rw [listWidth_le_iff]
      intro C hC
      exact le_listWidth_of_mem (List.mem_append_right _ hC)

/-- The width of a DAG Resolution proof is the maximum width of any clause in the proof. -/
def ResProof.proofWidth {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C) : ℕ :=
  listWidth π.lines

theorem ResProof.mem_last {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C) :
    C ∈ π.lines := by
  have h := List.getLast_mem π.nonempty
  rw [π.last_eq] at h
  exact h

/-- Cast the conclusion clause of a DAG Resolution proof along an equality without changing lines. -/
def ResProof.castClause {n : ℕ} {F : CNF n} {C₁ C₂ : Clause n} (h : C₁ = C₂)
    (π : ResProof F C₁) : ResProof F C₂ where
  lines := π.lines
  nonempty := π.nonempty
  last_eq := π.last_eq.trans h
  valid := π.valid

/-- Construct a 1-line Resolution proof from an axiom clause in `F`. -/
def ResProof.ofAxiom {n : ℕ} {F : CNF n} (C : Clause n) (hC : C ∈ F) : ResProof F C where
  lines := [C]
  nonempty := List.cons_ne_nil _ _
  last_eq := rfl
  valid := (ValidLines.nil F).snoc (Or.inl hC)

/-- A tree-like Resolution proof deriving clause `C` from CNF `F`. -/
inductive TreeResProof {n : ℕ} (F : CNF n) : Clause n → Type where
  | ax (C : Clause n) (hC : C ∈ F) : TreeResProof F C
  | weaken {C₁ C₂ : Clause n} (hsub : C₁ ⊆ C₂) (π : TreeResProof F C₁) : TreeResProof F C₂
  | resolve {C₁ C₂ : Clause n} (v : Fin n) (π₁ : TreeResProof F C₁) (π₂ : TreeResProof F C₂) :
      TreeResProof F (resolvent C₁ C₂ v)

/-- The leaf-size of a tree-like Resolution proof. -/
def TreeResProof.treeSize {n : ℕ} {F : CNF n} : {C : Clause n} → TreeResProof F C → ℕ
  | _, .ax _ _ => 1
  | _, .weaken _ π => π.treeSize
  | _, .resolve _ π₁ π₂ => π₁.treeSize + π₂.treeSize

theorem TreeResProof.treeSize_pos {n : ℕ} {F : CNF n} {C : Clause n} (π : TreeResProof F C) :
    0 < π.treeSize := by
  induction π with
  | ax _ _ => exact Nat.one_pos
  | weaken _ _ ih => exact ih
  | resolve _ _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _

/-- The width of a tree-like Resolution proof. -/
def TreeResProof.treeWidth {n : ℕ} {F : CNF n} : {C : Clause n} → TreeResProof F C → ℕ
  | C, .ax _ _ => C.width
  | C, .weaken _ π => max C.width π.treeWidth
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v π₁ π₂ =>
      max (resolvent C₁ C₂ v).width (max π₁.treeWidth π₂.treeWidth)

/-- Convert a tree-like Resolution proof into a DAG Resolution proof. -/
def TreeResProof.toResProof {n : ℕ} {F : CNF n} : {C : Clause n} → TreeResProof F C → ResProof F C
  | C, .ax _ hC => ResProof.ofAxiom C hC
  | C₂, .weaken hsub π =>
    let σ := π.toResProof
    { lines := σ.lines ++ [C₂]
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_eq := List.getLast_concat
      valid := σ.valid.snoc (Or.inr (Or.inl ⟨_, σ.mem_last, hsub⟩)) }
  | _, .resolve v π₁ π₂ =>
    let σ₁ := π₁.toResProof
    let σ₂ := π₂.toResProof
    { lines := (σ₁.lines ++ σ₂.lines) ++ [resolvent _ _ v]
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_eq := List.getLast_concat
      valid := (σ₁.valid.append σ₂.valid).snoc
        (Or.inr (Or.inr ⟨_, List.mem_append_left _ σ₁.mem_last,
          _, List.mem_append_right _ σ₂.mem_last, v, rfl⟩)) }

/-- The minimum Resolution refutation width of a CNF formula `F`. -/
noncomputable def minResWidth {n : ℕ} (F : CNF n) : ℕ :=
  sInf { w : ℕ | ∃ π : ResProof F ∅, π.proofWidth ≤ w }

theorem minResWidth_le_of_proof {n : ℕ} {F : CNF n} (π : ResProof F ∅) :
    minResWidth F ≤ π.proofWidth :=
  Nat.sInf_le ⟨π, le_refl _⟩

theorem exists_resProof_of_minResWidth {n : ℕ} {F : CNF n} (h : Nonempty (ResProof F ∅)) :
    ∃ π : ResProof F ∅, π.proofWidth ≤ minResWidth F := by
  rcases h with ⟨π₀⟩
  have hne : { w : ℕ | ∃ π : ResProof F ∅, π.proofWidth ≤ w }.Nonempty :=
    ⟨π₀.proofWidth, π₀, le_refl _⟩
  exact Nat.sInf_mem hne

theorem le_minResWidth_of_forall {n : ℕ} {F : CNF n} {k : ℕ}
    (h : Nonempty (ResProof F ∅))
    (hbound : ∀ π : ResProof F ∅, k ≤ π.proofWidth) :
    k ≤ minResWidth F := by
  rcases exists_resProof_of_minResWidth h with ⟨π, hπ⟩
  exact le_trans (hbound π) hπ

/-! ### Soundness of Resolution -/

theorem validLines_sound {n : ℕ} {F : CNF n} {L : List (Clause n)} (hL : ValidLines F L)
    {α : Fin n → Bool} (hα : F.eval α) : ∀ C ∈ L, C.eval α := by
  induction L using List.reverseRecOn with
  | nil => intro C hC; simp at hC
  | append_singleton L D ih =>
    rw [ValidLines.snoc_iff] at hL
    have hprev := ih hL.1
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hprev C h
    · simp only [List.mem_singleton] at h
      subst h
      rcases hL.2 with hAx | ⟨E, hE, hED⟩ | ⟨E₁, hE₁, E₂, hE₂, v, rfl⟩
      · exact hα C hAx
      · exact Clause.eval_mono hED (hprev E hE)
      · exact resolvent_sound (hprev E₁ hE₁) (hprev E₂ hE₂)

/-- **Soundness of Resolution**: If `F` has a Resolution derivation of the empty clause `∅`,
then `F` is unsatisfiable. -/
theorem resolution_sound {n : ℕ} {F : CNF n} (π : ResProof F ∅) : F.IsUnsat := by
  intro α hα
  exact Clause.eval_empty α (validLines_sound π.valid hα ∅ π.mem_last)

/-! ## Section 2: Restrictions and Ben-Sasson–Wigderson (2001) Size–Width Trade-offs -/

/-- Restrict a CNF formula `F` by setting variable `x` to truth value `b`:
drop all clauses satisfied by `(x, b)` and remove the falsified literal `(x, !b)` from the rest. -/
def restrictCNF {n : ℕ} (F : CNF n) (x : Fin n) (b : Bool) : CNF n :=
  (F.filter (fun C => (x, b) ∉ C)).image (fun C => C.erase (x, !b))

theorem mem_restrictCNF {n : ℕ} {F : CNF n} {x : Fin n} {b : Bool} {D : Clause n} :
    D ∈ restrictCNF F x b ↔ ∃ C ∈ F, (x, b) ∉ C ∧ C.erase (x, !b) = D := by
  simp [restrictCNF, and_assoc]

theorem restrictCNF_width_le {n : ℕ} (F : CNF n) (x : Fin n) (b : Bool) :
    (restrictCNF F x b).width ≤ F.width := by
  rw [CNF.width_le_iff]
  intro D hD
  rcases mem_restrictCNF.mp hD with ⟨C, hC, _, rfl⟩
  exact le_trans (Finset.card_erase_le) (Clause.width_le_cnf_width hC)

theorem restrictCNF_unsat {n : ℕ} {F : CNF n} (hF : F.IsUnsat) (x : Fin n) (b : Bool) :
    (restrictCNF F x b).IsUnsat := by
  intro α hα
  let α' : Fin n → Bool := fun v => if v = x then b else α v
  apply hF α'
  intro C hC
  by_cases hxb : (x, b) ∈ C
  · exact ⟨(x, b), hxb, by simp [α']⟩
  · have hD : C.erase (x, !b) ∈ restrictCNF F x b :=
      mem_restrictCNF.mpr ⟨C, hC, hxb, rfl⟩
    rcases hα _ hD with ⟨ℓ, hℓ, hval⟩
    rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓC⟩
    refine ⟨ℓ, hℓC, ?_⟩
    by_cases h1 : ℓ.1 = x
    · rcases ℓ with ⟨v, c⟩
      simp only at h1 hne
      subst h1
      cases b <;> cases c <;> simp_all
    · simp [α', h1, hval]

/-- Helper for restricting a resolution step when `(x, b)` does not occur in the resolvent. -/
theorem restrict_resolvent_cases {n : ℕ} {C₁ C₂ : Clause n} {v x : Fin n} {b : Bool}
    (hnot : (x, b) ∉ resolvent C₁ C₂ v) :
    (x = v ∧ b = true ∧ (x, b) ∉ C₂ ∧ C₂.erase (x, !b) ⊆ (resolvent C₁ C₂ v).erase (x, !b)) ∨
    (x = v ∧ b = false ∧ (x, b) ∉ C₁ ∧ C₁.erase (x, !b) ⊆ (resolvent C₁ C₂ v).erase (x, !b)) ∨
    (x ≠ v ∧ (x, b) ∉ C₁ ∧ (x, b) ∉ C₂ ∧
      (resolvent C₁ C₂ v).erase (x, !b) =
        resolvent (C₁.erase (x, !b)) (C₂.erase (x, !b)) v) := by
  by_cases hxv : x = v
  · subst hxv
    cases b with
    | true =>
      left
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro hmem
        apply hnot
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp, hmem⟩)
      · intro ℓ hℓ
        rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓC₂⟩
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hℓC₂⟩)⟩
    | false =>
      right; left
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro hmem
        apply hnot
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hmem⟩)
      · intro ℓ hℓ
        rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓC₁⟩
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hℓC₁⟩)⟩
  · right; right
    have hne1 : (x, b) ≠ (v, true) := fun h => hxv (congrArg Prod.fst h)
    have hne2 : (x, b) ≠ (v, false) := fun h => hxv (congrArg Prod.fst h)
    refine ⟨hxv, ?_, ?_, ?_⟩
    · intro hmem
      exact hnot (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hmem⟩))
    · intro hmem
      exact hnot (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hmem⟩))
    · ext ℓ
      simp only [resolvent, Finset.mem_erase, Finset.mem_union]
      tauto

/-- Restrict a clause optionally: returns `none` if `(x, b) ∈ C`, otherwise `some (C.erase (x, !b))`. -/
def restrictOpt {n : ℕ} (x : Fin n) (b : Bool) (C : Clause n) : Option (Clause n) :=
  if (x, b) ∈ C then none else some (C.erase (x, !b))

theorem mem_filterMap_restrictOpt {n : ℕ} {L : List (Clause n)} {x : Fin n} {b : Bool}
    {C : Clause n} (hC : C ∈ L) (hnot : (x, b) ∉ C) :
    C.erase (x, !b) ∈ L.filterMap (restrictOpt x b) := by
  rw [List.mem_filterMap]
  exact ⟨C, hC, by simp [restrictOpt, hnot]⟩

theorem validLines_restrict {n : ℕ} {F : CNF n} {L : List (Clause n)} (hL : ValidLines F L)
    (x : Fin n) (b : Bool) :
    ValidLines (restrictCNF F x b) (L.filterMap (restrictOpt x b)) := by
  induction L using List.reverseRecOn with
  | nil => exact ValidLines.nil _
  | append_singleton L C ih =>
    rw [ValidLines.snoc_iff] at hL
    have hprev := ih hL.1
    rw [List.filterMap_append]
    by_cases hxb : (x, b) ∈ C
    · simp [restrictOpt, hxb, hprev]
    · simp only [List.filterMap_cons, restrictOpt, hxb, ↓reduceIte, List.filterMap_nil]
      apply hprev.snoc
      rcases hL.2 with hAx | ⟨D, hD, hDC⟩ | ⟨D₁, hD₁, D₂, hD₂, v, rfl⟩
      · exact Or.inl (mem_restrictCNF.mpr ⟨C, hAx, hxb, rfl⟩)
      · have hxbD : (x, b) ∉ D := fun h => hxb (hDC h)
        exact Or.inr (Or.inl ⟨D.erase (x, !b), mem_filterMap_restrictOpt hD hxbD,
          Finset.erase_subset_erase _ hDC⟩)
      · rcases restrict_resolvent_cases hxb with
          ⟨_, _, hxb₂, hsub⟩ | ⟨_, _, hxb₁, hsub⟩ | ⟨_, hxb₁, hxb₂, heq⟩
        · exact Or.inr (Or.inl ⟨D₂.erase (x, !b), mem_filterMap_restrictOpt hD₂ hxb₂, hsub⟩)
        · exact Or.inr (Or.inl ⟨D₁.erase (x, !b), mem_filterMap_restrictOpt hD₁ hxb₁, hsub⟩)
        · exact Or.inr (Or.inr ⟨D₁.erase (x, !b), mem_filterMap_restrictOpt hD₁ hxb₁,
            D₂.erase (x, !b), mem_filterMap_restrictOpt hD₂ hxb₂, v, heq⟩)

/-- Restrict a DAG Resolution proof by setting `x := b` (assuming `(x, b) ∉ C`). -/
def restrictProof {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C)
    (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    ResProof (restrictCNF F x b) (C.erase (x, !b)) := by
  have hlines : π.lines = π.lines.dropLast ++ [C] := by
    have h := (List.dropLast_append_getLast π.nonempty).symm
    rw [π.last_eq] at h
    exact h
  have hfm : π.lines.filterMap (restrictOpt x b) =
      π.lines.dropLast.filterMap (restrictOpt x b) ++ [C.erase (x, !b)] := by
    conv_lhs => rw [hlines]
    simp [List.filterMap_append, restrictOpt, hnot]
  exact
    { lines := π.lines.filterMap (restrictOpt x b)
      nonempty := by rw [hfm]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_eq := by
        simp [hfm]
      valid := validLines_restrict π.valid x b }

theorem restrictProof_size_le {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C)
    (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    (restrictProof π x b hnot).size ≤ π.size :=
  List.length_filterMap_le _ _

/-- Restrict a tree-like Resolution proof by setting `x := b` (assuming `(x, b) ∉ C`). -/
def restrictTreeProof {n : ℕ} {F : CNF n} {C : Clause n} (π : TreeResProof F C)
    (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    TreeResProof (restrictCNF F x b) (C.erase (x, !b)) :=
  match π with
  | .ax C hC =>
    TreeResProof.ax (C.erase (x, !b)) (mem_restrictCNF.mpr ⟨C, hC, hnot, rfl⟩)
  | .weaken (C₁ := C₁) hsub π₁ =>
    have hnot₁ : (x, b) ∉ C₁ := fun h => hnot (hsub h)
    TreeResProof.weaken (Finset.erase_subset_erase _ hsub) (restrictTreeProof π₁ x b hnot₁)
  | .resolve (C₁ := C₁) (C₂ := C₂) v π₁ π₂ =>
    if hxv : x = v then
      match b, hnot with
      | true, hnot =>
        have hnot₂ : (x, true) ∉ C₂ := by
          intro hmem
          apply hnot
          subst hxv
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp, hmem⟩)
        have hsub : C₂.erase (x, !true) ⊆ (resolvent C₁ C₂ v).erase (x, !true) := by
          subst hxv
          intro ℓ hℓ
          rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓ₂⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hℓ₂⟩)⟩
        TreeResProof.weaken hsub (restrictTreeProof π₂ x true hnot₂)
      | false, hnot =>
        have hnot₁ : (x, false) ∉ C₁ := by
          intro hmem
          apply hnot
          subst hxv
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hmem⟩)
        have hsub : C₁.erase (x, !false) ⊆ (resolvent C₁ C₂ v).erase (x, !false) := by
          subst hxv
          intro ℓ hℓ
          rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓ₁⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hℓ₁⟩)⟩
        TreeResProof.weaken hsub (restrictTreeProof π₁ x false hnot₁)
    else
      have hcases := restrict_resolvent_cases hnot
      have hnot₁ : (x, b) ∉ C₁ := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h₁, _, _⟩
        · exact absurd h hxv
        · exact absurd h hxv
        · exact h₁
      have hnot₂ : (x, b) ∉ C₂ := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h₂, _⟩
        · exact absurd h hxv
        · exact absurd h hxv
        · exact h₂
      have heq : (resolvent C₁ C₂ v).erase (x, !b) =
          resolvent (C₁.erase (x, !b)) (C₂.erase (x, !b)) v := by
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, heq⟩
        · exact absurd h hxv
        · exact absurd h hxv
        · exact heq
      heq ▸ TreeResProof.resolve v (restrictTreeProof π₁ x b hnot₁) (restrictTreeProof π₂ x b hnot₂)

theorem restrictTreeProof_size_le {n : ℕ} {F : CNF n} {C : Clause n} (π : TreeResProof F C)
    (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    (restrictTreeProof π x b hnot).treeSize ≤ π.treeSize := by
  induction π with
  | ax C hC => simp [restrictTreeProof, TreeResProof.treeSize]
  | weaken hsub π₁ ih =>
    simp only [restrictTreeProof, TreeResProof.treeSize]
    exact ih _
  | resolve v π₁ π₂ ih₁ ih₂ =>
    unfold restrictTreeProof
    split_ifs with hxv
    · cases b with
      | true =>
        simp only [TreeResProof.treeSize]
        exact le_trans (ih₂ _) (Nat.le_add_left _ _)
      | false =>
        simp only [TreeResProof.treeSize]
        exact le_trans (ih₁ _) (Nat.le_add_right _ _)
    · have hrec : ∀ {D₁ D₂ : Clause n} (h : D₁ = D₂) (τ : TreeResProof (restrictCNF F x b) D₁),
          (h ▸ τ).treeSize = τ.treeSize := by
        rintro D₁ _ rfl τ; rfl
      rw [hrec]
      simp only [TreeResProof.treeSize]
      exact Nat.add_le_add (ih₁ _) (ih₂ _)

/-! ### Completeness of Resolution (Tree-like and DAG) -/

/-- Lift a tree-like Resolution derivation from `restrictCNF F x b` to a derivation of
`insert (x, !b) C` from `F`. -/
noncomputable def TreeResProof.liftRestriction {n : ℕ} {F : CNF n} {x : Fin n} {b : Bool} :
    {C : Clause n} → TreeResProof (restrictCNF F x b) C → TreeResProof F (insert (x, !b) C)
  | C, .ax _ hC =>
    let A := Classical.choose (mem_restrictCNF.mp hC)
    have hA := Classical.choose_spec (mem_restrictCNF.mp hC)
    have hsub : A ⊆ insert (x, !b) C := by
      rw [← hA.2.2]
      intro ℓ hℓ
      by_cases heq : ℓ = (x, !b)
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨heq, hℓ⟩))
    TreeResProof.weaken hsub (TreeResProof.ax A hA.1)
  | _, .weaken hsub π =>
    TreeResProof.weaken (Finset.insert_subset_insert _ hsub) π.liftRestriction
  | _, .resolve v π₁ π₂ =>
    (resolvent_insert _ _ v (x, !b)) ▸ TreeResProof.resolve v π₁.liftRestriction π₂.liftRestriction

/-- The set of variables appearing in a CNF formula `F`. -/
def CNF.usedVars {n : ℕ} (F : CNF n) : Finset (Fin n) :=
  F.biUnion (fun C => C.image Prod.fst)

theorem restrictCNF_usedVars_subset {n : ℕ} (F : CNF n) (x : Fin n) (b : Bool) :
    (restrictCNF F x b).usedVars ⊆ F.usedVars.erase x := by
  intro v hv
  simp only [CNF.usedVars, Finset.mem_biUnion, Finset.mem_image] at hv
  rcases hv with ⟨D, hD, ℓ, hℓD, rfl⟩
  rcases mem_restrictCNF.mp hD with ⟨C, hC, hxb, rfl⟩
  rcases Finset.mem_erase.mp hℓD with ⟨hne, hℓC⟩
  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
  · intro hvx
    rcases ℓ with ⟨u, c⟩
    simp only at hvx hne
    subst hvx
    cases b <;> cases c <;> simp_all
  · simp only [CNF.usedVars, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨C, hC, ℓ, hℓC, rfl⟩

/-- **Completeness of Tree-like Resolution**: every unsatisfiable CNF formula has a tree-like
Resolution refutation. -/
theorem treeRes_refutation_complete {n : ℕ} (F : CNF n) (hF : F.IsUnsat) :
    Nonempty (TreeResProof F ∅) := by
  suffices ∀ k : ℕ, ∀ F : CNF n, F.usedVars.card ≤ k → F.IsUnsat →
      Nonempty (TreeResProof F ∅) from
    this F.usedVars.card F (le_refl _) hF
  intro k
  induction k with
  | zero =>
    intro F hcard hunsat
    have hempty_vars : F.usedVars = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hFne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      exact hunsat (fun _ => false) (fun C hC => absurd hC (Finset.notMem_empty C))
    rcases hFne with ⟨C, hC⟩
    have hCempty : C = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨ℓ, hℓ⟩
      have hmem : ℓ.1 ∈ F.usedVars := by
        simp only [CNF.usedVars, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨C, hC, ℓ, hℓ, rfl⟩
      rw [hempty_vars] at hmem
      exact Finset.notMem_empty _ hmem
    subst hCempty
    exact ⟨TreeResProof.ax ∅ hC⟩
  | succ k ih =>
    intro F hcard hunsat
    by_cases hv : F.usedVars.Nonempty
    · rcases hv with ⟨x, hx⟩
      have hcard_erase : (F.usedVars.erase x).card ≤ k := by
        have := Finset.card_erase_of_mem hx
        omega
      have h1 : (restrictCNF F x true).usedVars.card ≤ k :=
        le_trans (Finset.card_le_card (restrictCNF_usedVars_subset F x true)) hcard_erase
      have h2 : (restrictCNF F x false).usedVars.card ≤ k :=
        le_trans (Finset.card_le_card (restrictCNF_usedVars_subset F x false)) hcard_erase
      rcases ih (restrictCNF F x true) h1 (restrictCNF_unsat hunsat x true) with ⟨π₁⟩
      rcases ih (restrictCNF F x false) h2 (restrictCNF_unsat hunsat x false) with ⟨π₂⟩
      have hres : resolvent (insert (x, true) ∅) (insert (x, false) ∅) x = ∅ := by
        ext ℓ; simp [resolvent]
      exact ⟨hres ▸ TreeResProof.resolve x π₂.liftRestriction π₁.liftRestriction⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hv
      exact ih F (by rw [hv]; simp) hunsat

/-- **Completeness of DAG Resolution**: every unsatisfiable CNF formula has a Resolution
refutation. -/
theorem resolution_refutation_complete {n : ℕ} (F : CNF n) (hF : F.IsUnsat) :
    Nonempty (ResProof F ∅) := by
  rcases treeRes_refutation_complete F hF with ⟨π⟩
  exact ⟨π.toResProof⟩

/-! ### BSW Lemma 3.1 (`width_lift_restriction`) and Lemma 3.2 (`width_combine_restrictions`) -/

/-- **BSW Lemma 3.1**: A width-`≤ w` derivation of `C` from `restrictCNF F x b` lifts to a
width-`≤ w + 1` derivation of `insert (x, !b) C` from `F`. -/
theorem width_lift_restriction {n : ℕ} {F : CNF n} {C : Clause n} {x : Fin n} {b : Bool} {w : ℕ}
    (π : ResProof (restrictCNF F x b) C) (hw : π.proofWidth ≤ w) :
    ∃ σ : ResProof F (insert (x, !b) C), σ.proofWidth ≤ w + 1 := by
  suffices ∀ L : List (Clause n), ValidLines (restrictCNF F x b) L → listWidth L ≤ w →
      ∃ L' : List (Clause n), ValidLines F L' ∧ listWidth L' ≤ w + 1 ∧
        (∀ D ∈ L, insert (x, !b) D ∈ L') ∧
        (∀ hne : L ≠ [], ∃ hne' : L' ≠ [], L'.getLast hne' = insert (x, !b) (L.getLast hne)) by
    rcases this π.lines π.valid hw with ⟨L', hvalid, hwidth, _, hlast⟩
    rcases hlast π.nonempty with ⟨hne', hget⟩
    rw [π.last_eq] at hget
    exact ⟨⟨L', hne', hget, hvalid⟩, hwidth⟩
  intro L hL hLw
  induction L using List.reverseRecOn with
  | nil =>
    exact ⟨[], ValidLines.nil F, by simp [listWidth], by simp, fun h => absurd rfl h⟩
  | append_singleton L D ih =>
    rw [ValidLines.snoc_iff] at hL
    rw [listWidth_le_iff] at hLw
    have hLw_prev : listWidth L ≤ w := by
      rw [listWidth_le_iff]
      intro E hE
      exact hLw E (List.mem_append_left _ hE)
    have hDw : D.width ≤ w := hLw D (by simp)
    have hInsW : (insert (x, !b) D).width ≤ w + 1 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hDw 1)
    rcases ih hL.1 hLw_prev with ⟨L', hvalid', hwidth', hmem', _⟩
    rcases hL.2 with hAx | ⟨E, hE, hED⟩ | ⟨E₁, hE₁, E₂, hE₂, v, rfl⟩
    · rcases mem_restrictCNF.mp hAx with ⟨A, hAF, _, hAeq⟩
      have hAsub : A ⊆ insert (x, !b) D := by
        rw [← hAeq]
        intro ℓ hℓ
        by_cases heq : ℓ = (x, !b)
        · exact Finset.mem_insert.mpr (Or.inl heq)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨heq, hℓ⟩))
      have hAw : A.width ≤ w + 1 := le_trans (Finset.card_le_card hAsub) hInsW
      refine ⟨(L' ++ [A]) ++ [insert (x, !b) D], ?_, ?_, ?_, ?_⟩
      · exact (hvalid'.snoc (Or.inl hAF)).snoc (Or.inr (Or.inl ⟨A, by simp, hAsub⟩))
      · rw [listWidth_le_iff]
        intro E hE
        simp only [List.mem_append, List.mem_singleton] at hE
        rcases hE with (hE | rfl) | rfl
        · exact le_trans (le_listWidth_of_mem hE) hwidth'
        · exact hAw
        · exact hInsW
      · intro E hE
        rcases List.mem_append.mp hE with hE | hE
        · simp [hmem' E hE]
        · simp only [List.mem_singleton] at hE; subst hE; simp
      · intro _
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simp
    · refine ⟨L' ++ [insert (x, !b) D], ?_, ?_, ?_, ?_⟩
      · exact hvalid'.snoc (Or.inr (Or.inl ⟨insert (x, !b) E, hmem' E hE,
          Finset.insert_subset_insert _ hED⟩))
      · rw [listWidth_le_iff]
        intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact le_trans (le_listWidth_of_mem hG) hwidth'
        · simp only [List.mem_singleton] at hG; subst hG; exact hInsW
      · intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact List.mem_append_left _ (hmem' G hG)
        · simp only [List.mem_singleton] at hG; subst hG; simp
      · intro _
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simp
    · refine ⟨L' ++ [insert (x, !b) (resolvent E₁ E₂ v)], ?_, ?_, ?_, ?_⟩
      · exact hvalid'.snoc (Or.inr (Or.inr ⟨insert (x, !b) E₁, hmem' E₁ hE₁,
          insert (x, !b) E₂, hmem' E₂ hE₂, v, (resolvent_insert E₁ E₂ v (x, !b)).symm⟩))
      · rw [listWidth_le_iff]
        intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact le_trans (le_listWidth_of_mem hG) hwidth'
        · simp only [List.mem_singleton] at hG; subst hG; exact hInsW
      · intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact List.mem_append_left _ (hmem' G hG)
        · simp only [List.mem_singleton] at hG; subst hG; simp
      · intro _
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simp

/-- **BSW Lemma 3.2**: Combining a width-`≤ w` refutation of `restrictCNF F x b` and a
width-`≤ w + 1` refutation of `restrictCNF F x (!b)` yields a width-`≤ max (w + 1) F.width`
refutation of `F`. -/
theorem width_combine_restrictions {n : ℕ} {F : CNF n} {x : Fin n} {b : Bool} {w : ℕ}
    (σ₁ : ResProof (restrictCNF F x b) ∅) (h₁ : σ₁.proofWidth ≤ w)
    (σ₂ : ResProof (restrictCNF F x (!b)) ∅) (h₂ : σ₂.proofWidth ≤ w + 1) :
    ∃ σ : ResProof F ∅, σ.proofWidth ≤ max (w + 1) F.width := by
  rcases width_lift_restriction σ₁ h₁ with ⟨τ₁, hτ₁⟩
  have hunit_mem : ({(x, !b)} : Clause n) ∈ τ₁.lines := by
    simpa using τ₁.mem_last
  suffices ∀ L : List (Clause n), ValidLines (restrictCNF F x (!b)) L → listWidth L ≤ w + 1 →
      ∃ L' : List (Clause n), ValidLines F (τ₁.lines ++ L') ∧
        listWidth (τ₁.lines ++ L') ≤ max (w + 1) F.width ∧
        (∀ D ∈ L, D ∈ τ₁.lines ++ L') ∧
        (∀ hne : L ≠ [], ∃ hne' : τ₁.lines ++ L' ≠ [],
          (τ₁.lines ++ L').getLast hne' = L.getLast hne) by
    rcases this σ₂.lines σ₂.valid h₂ with ⟨L', hvalid, hwidth, _, hlast⟩
    rcases hlast σ₂.nonempty with ⟨hne', hget⟩
    rw [σ₂.last_eq] at hget
    exact ⟨⟨τ₁.lines ++ L', hne', hget, hvalid⟩, hwidth⟩
  intro L hL hLw
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simpa using τ₁.valid, ?_, by simp, fun h => absurd rfl h⟩
    rw [List.append_nil]
    exact le_trans hτ₁ (le_max_left _ _)
  | append_singleton L D ih =>
    rw [ValidLines.snoc_iff] at hL
    rw [listWidth_le_iff] at hLw
    have hLw_prev : listWidth L ≤ w + 1 := by
      rw [listWidth_le_iff]
      intro E hE
      exact hLw E (List.mem_append_left _ hE)
    have hDw : D.width ≤ max (w + 1) F.width :=
      le_trans (hLw D (by simp)) (le_max_left _ _)
    rcases ih hL.1 hLw_prev with ⟨L', hvalid', hwidth', hmem', _⟩
    rcases hL.2 with hAx | ⟨E, hE, hED⟩ | ⟨E₁, hE₁, E₂, hE₂, v, rfl⟩
    · rcases mem_restrictCNF.mp hAx with ⟨A, hAF, _, hAeq⟩
      simp only [Bool.not_not] at hAeq
      have hAw : A.width ≤ max (w + 1) F.width :=
        le_trans (Clause.width_le_cnf_width hAF) (le_max_right _ _)
      have hres_step : ValidStep F (τ₁.lines ++ L' ++ [A]) D := by
        cases b with
        | true =>
          refine Or.inr (Or.inr ⟨A, by simp, {(x, false)},
            List.mem_append_left _ (List.mem_append_left _ hunit_mem), x, ?_⟩)
          rw [← hAeq]
          ext ℓ
          simp [resolvent]
        | false =>
          refine Or.inr (Or.inr ⟨{(x, true)},
            List.mem_append_left _ (List.mem_append_left _ hunit_mem), A, by simp, x, ?_⟩)
          rw [← hAeq]
          ext ℓ
          simp [resolvent]
      refine ⟨(L' ++ [A]) ++ [D], ?_, ?_, ?_, ?_⟩
      · have heq : τ₁.lines ++ ((L' ++ [A]) ++ [D]) = ((τ₁.lines ++ L') ++ [A]) ++ [D] := by
          simp [List.append_assoc]
        rw [heq]
        exact (hvalid'.snoc (Or.inl hAF)).snoc hres_step
      · rw [listWidth_le_iff]
        intro G hG
        simp only [List.mem_append, List.mem_singleton] at hG
        rcases hG with hG | ((hG | rfl) | rfl)
        · exact le_trans (le_listWidth_of_mem (List.mem_append_left _ hG)) hwidth'
        · exact le_trans (le_listWidth_of_mem (List.mem_append_right _ hG)) hwidth'
        · exact hAw
        · exact hDw
      · intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · have hm := hmem' G hG
          simp only [List.mem_append] at hm ⊢
          tauto
        · simp only [List.mem_singleton] at hG; subst hG; simp
      · intro _
        refine ⟨by simp, ?_⟩
        simp
    · refine ⟨L' ++ [D], ?_, ?_, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact hvalid'.snoc (Or.inr (Or.inl ⟨E, hmem' E hE, hED⟩))
      · rw [← List.append_assoc, listWidth_le_iff]
        intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact le_trans (le_listWidth_of_mem hG) hwidth'
        · simp only [List.mem_singleton] at hG; subst hG; exact hDw
      · intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · rw [← List.append_assoc]; exact List.mem_append_left _ (hmem' G hG)
        · simp only [List.mem_singleton] at hG; subst hG; simp
      · intro _
        refine ⟨by simp, ?_⟩
        simp
    · refine ⟨L' ++ [resolvent E₁ E₂ v], ?_, ?_, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact hvalid'.snoc (Or.inr (Or.inr ⟨E₁, hmem' E₁ hE₁, E₂, hmem' E₂ hE₂, v, rfl⟩))
      · rw [← List.append_assoc, listWidth_le_iff]
        intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact le_trans (le_listWidth_of_mem hG) hwidth'
        · simp only [List.mem_singleton] at hG; subst hG; exact hDw
      · intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · rw [← List.append_assoc]; exact List.mem_append_left _ (hmem' G hG)
        · simp only [List.mem_singleton] at hG; subst hG; simp
      · intro _
        refine ⟨by simp, ?_⟩
        simp

/-! ### BSW Theorem 3.3 / Corollary 3.4: Tree-Like Resolution Size–Width Trade-off -/

private theorem treeRes_width_le_of_size_lt_two_pow {n : ℕ} :
    ∀ k : ℕ, ∀ s : ℕ, ∀ (F : CNF n) (π : TreeResProof F ∅),
      π.treeSize ≤ s → π.treeSize < 2 ^ (k + 1) →
      ∃ σ : ResProof F ∅, σ.proofWidth ≤ F.width + k := by
  intro k
  induction k with
  | zero =>
    intro s F π _ hlt
    have hs1 : π.treeSize = 1 := by
      have hpos := π.treeSize_pos
      omega
    have hax : ∅ ∈ F := by
      have aux : ∀ {C : Clause n} (τ : TreeResProof F C), C = ∅ → τ.treeSize = 1 → ∅ ∈ F := by
        intro C τ hC hsz
        induction τ with
        | ax D hD => subst hC; exact hD
        | weaken hsub τ₁ ih =>
          subst hC
          exact ih (Finset.subset_empty.mp hsub) hsz
        | resolve v τ₁ τ₂ _ _ =>
          have h1 := τ₁.treeSize_pos
          have h2 := τ₂.treeSize_pos
          simp only [TreeResProof.treeSize] at hsz
          omega
      exact aux π rfl hs1
    refine ⟨ResProof.ofAxiom ∅ hax, ?_⟩
    simp [ResProof.ofAxiom, ResProof.proofWidth, listWidth, Clause.width]
  | succ k ihk =>
    intro s
    induction s with
    | zero =>
      intro F π hle _
      have hpos := π.treeSize_pos
      omega
    | succ s ihs =>
      intro F π hle hlt
      have aux : ∀ {C : Clause n} (τ : TreeResProof F C),
          C = ∅ → τ.treeSize ≤ s + 1 → τ.treeSize < 2 ^ (k + 2) →
          ∃ σ : ResProof F ∅, σ.proofWidth ≤ F.width + (k + 1) := by
        intro C τ hC hτle hτlt
        induction τ with
        | ax D hD =>
          subst hC
          refine ⟨ResProof.ofAxiom ∅ hD, ?_⟩
          simp [ResProof.ofAxiom, ResProof.proofWidth, listWidth, Clause.width]
        | weaken hsub τ₁ ih =>
          subst hC
          exact ih (Finset.subset_empty.mp hsub) hτle hτlt
        | @resolve C₁ C₂ v τ₁ τ₂ _ _ =>
          have hC₁_sub : C₁.erase (v, true) = ∅ := by
            have : C₁.erase (v, true) ∪ C₂.erase (v, false) = ∅ := hC
            exact (Finset.union_eq_empty.mp this).1
          have hC₂_sub : C₂.erase (v, false) = ∅ := by
            have : C₁.erase (v, true) ∪ C₂.erase (v, false) = ∅ := hC
            exact (Finset.union_eq_empty.mp this).2
          have hnot₁ : (v, false) ∉ C₁ := by
            intro hmem
            have : (v, false) ∈ C₁.erase (v, true) := Finset.mem_erase.mpr ⟨by simp, hmem⟩
            rw [hC₁_sub] at this
            exact Finset.notMem_empty _ this
          have hnot₂ : (v, true) ∉ C₂ := by
            intro hmem
            have : (v, true) ∈ C₂.erase (v, false) := Finset.mem_erase.mpr ⟨by simp, hmem⟩
            rw [hC₂_sub] at this
            exact Finset.notMem_empty _ this
          let τ₁' : TreeResProof (restrictCNF F v false) ∅ :=
            hC₁_sub ▸ restrictTreeProof τ₁ v false hnot₁
          let τ₂' : TreeResProof (restrictCNF F v true) ∅ :=
            hC₂_sub ▸ restrictTreeProof τ₂ v true hnot₂
          have hrec_sz : ∀ {G : CNF n} {D₁ D₂ : Clause n} (h : D₁ = D₂)
              (ρ : TreeResProof G D₁), (h ▸ ρ).treeSize = ρ.treeSize := by
            rintro G D₁ _ rfl ρ; rfl
          have hsz₁ : τ₁'.treeSize ≤ τ₁.treeSize := by
            dsimp [τ₁']; rw [hrec_sz]; exact restrictTreeProof_size_le τ₁ v false hnot₁
          have hsz₂ : τ₂'.treeSize ≤ τ₂.treeSize := by
            dsimp [τ₂']; rw [hrec_sz]; exact restrictTreeProof_size_le τ₂ v true hnot₂
          have hpos₁ := τ₁.treeSize_pos
          have hpos₂ := τ₂.treeSize_pos
          simp only [TreeResProof.treeSize] at hτle hτlt
          have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          by_cases hbranch : τ₁.treeSize < 2 ^ (k + 1)
          · rcases ihk τ₁'.treeSize (restrictCNF F v false) τ₁' (le_refl _)
              (lt_of_le_of_lt hsz₁ hbranch) with ⟨σ₁, hσ₁⟩
            rcases ihs (restrictCNF F v true) τ₂' (by omega) (by omega) with ⟨σ₂, hσ₂⟩
            have hσ₁' : σ₁.proofWidth ≤ F.width + k :=
              le_trans hσ₁ (Nat.add_le_add_right (restrictCNF_width_le F v false) k)
            have hσ₂' : σ₂.proofWidth ≤ F.width + k + 1 :=
              le_trans hσ₂ (Nat.add_le_add_right (restrictCNF_width_le F v true) (k + 1))
            rcases width_combine_restrictions σ₁ hσ₁' σ₂ hσ₂' with ⟨σ, hσ⟩
            refine ⟨σ, le_trans hσ ?_⟩
            exact max_le (le_refl _) (by omega)
          · have hbranch₂ : τ₂.treeSize < 2 ^ (k + 1) := by omega
            rcases ihk τ₂'.treeSize (restrictCNF F v true) τ₂' (le_refl _)
              (lt_of_le_of_lt hsz₂ hbranch₂) with ⟨σ₂, hσ₂⟩
            rcases ihs (restrictCNF F v false) τ₁' (by omega) (by omega) with ⟨σ₁, hσ₁⟩
            have hσ₂' : σ₂.proofWidth ≤ F.width + k :=
              le_trans hσ₂ (Nat.add_le_add_right (restrictCNF_width_le F v true) k)
            have hσ₁' : σ₁.proofWidth ≤ F.width + k + 1 :=
              le_trans hσ₁ (Nat.add_le_add_right (restrictCNF_width_le F v false) (k + 1))
            rcases width_combine_restrictions σ₂ hσ₂' σ₁ hσ₁' with ⟨σ, hσ⟩
            refine ⟨σ, le_trans hσ ?_⟩
            exact max_le (le_refl _) (by omega)
      exact aux π rfl hle hlt

/-- **Ben-Sasson–Wigderson (2001) Theorem 3.3 / Corollary 3.4 (Tree-Like Size–Width Trade-off)**:
Every tree-like Resolution refutation `π` of `F` has size at least `2 ^ (minResWidth F - F.width)`. -/
theorem treeRes_size_ge_two_pow_width_gap {n : ℕ} {F : CNF n} (π : TreeResProof F ∅) :
    2 ^ (minResWidth F - F.width) ≤ π.treeSize := by
  by_contra hlt
  push Not at hlt
  cases hgap : minResWidth F - F.width with
  | zero =>
    rw [hgap] at hlt
    have hpos := π.treeSize_pos
    simp at hlt
    omega
  | succ k =>
    rw [hgap] at hlt
    rcases treeRes_width_le_of_size_lt_two_pow k π.treeSize F π (le_refl _) hlt with ⟨σ, hσ⟩
    have hmin : minResWidth F ≤ F.width + k := le_trans (minResWidth_le_of_proof σ) hσ
    omega

/-! ### BSW Theorem 3.5 / Corollary 3.6: General DAG Resolution Size–Width Trade-off -/

/-- The number of "fat" lines (lines of width strictly greater than `d`) in a Resolution proof. -/
def fatCount {n : ℕ} {F : CNF n} {C : Clause n} (d : ℕ) (π : ResProof F C) : ℕ :=
  (π.lines.filter (fun D => d < D.width)).length

theorem fatCount_le_size {n : ℕ} {F : CNF n} {C : Clause n} (d : ℕ) (π : ResProof F C) :
    fatCount d π ≤ π.size :=
  List.length_filter_le _ _

theorem proofWidth_le_of_fatCount_eq_zero {n : ℕ} {F : CNF n} {C : Clause n} {d : ℕ}
    {π : ResProof F C} (h : fatCount d π = 0) : π.proofWidth ≤ d := by
  rw [ResProof.proofWidth, listWidth_le_iff]
  intro D hD
  by_contra hgt
  push Not at hgt
  have hmem : D ∈ π.lines.filter (fun E => d < E.width) := by
    rw [List.mem_filter]
    exact ⟨hD, decide_eq_true hgt⟩
  have hpos : 0 < fatCount d π := List.length_pos_of_mem hmem
  omega

/-- The set of variables occurring in any line of a DAG Resolution proof. -/
def ResProof.activeVars {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C) : Finset (Fin n) :=
  π.lines.foldr (fun D s => D.image Prod.fst ∪ s) ∅

theorem mem_activeVars_iff {n : ℕ} {F : CNF n} {C : Clause n} {π : ResProof F C} {v : Fin n} :
    v ∈ π.activeVars ↔ ∃ D ∈ π.lines, ∃ b : Bool, (v, b) ∈ D := by
  suffices ∀ L : List (Clause n),
      v ∈ L.foldr (fun D s => D.image Prod.fst ∪ s) ∅ ↔ ∃ D ∈ L, ∃ b : Bool, (v, b) ∈ D from
    this π.lines
  intro L
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [List.foldr_cons, Finset.mem_union, Finset.mem_image, ih, List.mem_cons]
    constructor
    · rintro (⟨⟨u, b⟩, hmem, rfl⟩ | ⟨E, hE, b, hmem⟩)
      · exact ⟨D, Or.inl rfl, b, hmem⟩
      · exact ⟨E, Or.inr hE, b, hmem⟩
    · rintro ⟨E, rfl | hE, b, hmem⟩
      · exact Or.inl ⟨(v, b), hmem, rfl⟩
      · exact Or.inr ⟨E, hE, b, hmem⟩

theorem restrictProof_activeVars_subset {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C)
    (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    (restrictProof π x b hnot).activeVars ⊆ π.activeVars.erase x := by
  intro v hv
  rw [mem_activeVars_iff] at hv
  rcases hv with ⟨D, hD, c, hvc⟩
  simp only [restrictProof, List.mem_filterMap] at hD
  rcases hD with ⟨E, hE, hopt⟩
  simp only [restrictOpt] at hopt
  by_cases hxb : (x, b) ∈ E
  · simp [hxb] at hopt
  · simp only [hxb, ↓reduceIte, Option.some.injEq] at hopt
    subst hopt
    rcases Finset.mem_erase.mp hvc with ⟨hne, hvE⟩
    refine Finset.mem_erase.mpr ⟨?_, mem_activeVars_iff.mpr ⟨E, hE, c, hvE⟩⟩
    intro hvx
    subst hvx
    cases b <;> cases c <;> simp_all

/-- Number of clauses in a list `L` containing literal `ℓ`. -/
def litOccCount {n : ℕ} (L : List (Clause n)) (ℓ : ResLiteral n) : ℕ :=
  (L.filter (fun C => decide (ℓ ∈ C))).length

theorem sum_litOccCount {n : ℕ} (L : List (Clause n)) :
    ∑ ℓ : ResLiteral n, litOccCount L ℓ = (L.map Clause.width).sum := by
  induction L with
  | nil => simp [litOccCount]
  | cons C L ih =>
    simp only [litOccCount, List.filter_cons, List.map_cons, List.sum_cons]
    have hsplit : ∀ ℓ : ResLiteral n,
        (if decide (ℓ ∈ C) = true then C :: L.filter (fun D => decide (ℓ ∈ D))
         else L.filter (fun D => decide (ℓ ∈ D))).length =
        (if ℓ ∈ C then 1 else 0) + litOccCount L ℓ := by
      intro ℓ
      by_cases h : ℓ ∈ C
      · simp [litOccCount, h]; omega
      · simp [litOccCount, h]
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    congr 1
    simp [Clause.width]

theorem exists_popular_literal_in_fat {n : ℕ} {F : CNF n} {C : Clause n}
    (π : ResProof F C) (d : ℕ) (hn : 0 < n) (hfat : 0 < fatCount d π) :
    ∃ ℓ : ResLiteral n,
      (d + 1) * fatCount d π ≤ 2 * n * litOccCount (π.lines.filter (fun D => d < D.width)) ℓ ∧
      0 < litOccCount (π.lines.filter (fun D => d < D.width)) ℓ := by
  let fatLines := π.lines.filter (fun D => d < D.width)
  have hsum_ge : (d + 1) * fatLines.length ≤ ∑ ℓ : ResLiteral n, litOccCount fatLines ℓ := by
    rw [sum_litOccCount]
    have aux : ∀ L : List (Clause n), (∀ D ∈ L, d + 1 ≤ D.width) →
        (d + 1) * L.length ≤ (L.map Clause.width).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons D L ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hL D (by simp)
        have h2 := ih (fun E hE => hL E (by simp [hE]))
        linarith
    apply aux
    intro D hD
    rw [List.mem_filter] at hD
    have hgt : d < D.width := of_decide_eq_true hD.2
    omega
  have hcard : (Finset.univ : Finset (ResLiteral n)).card = 2 * n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hne : (Finset.univ : Finset (ResLiteral n)).Nonempty :=
    ⟨(⟨0, hn⟩, true), Finset.mem_univ _⟩
  by_contra hall
  push Not at hall
  have hlt_all : ∀ ℓ ∈ (Finset.univ : Finset (ResLiteral n)),
      2 * n * litOccCount fatLines ℓ < (d + 1) * fatLines.length := by
    intro ℓ _
    by_cases hpos : 0 < litOccCount fatLines ℓ
    · by_contra hge
      push Not at hge
      have hz : litOccCount fatLines ℓ ≤ 0 := hall ℓ hge
      omega
    · have hz : litOccCount fatLines ℓ = 0 := by omega
      rw [hz, mul_zero]
      exact Nat.mul_pos (Nat.succ_pos d) hfat
  have hsum_lt : ∑ ℓ ∈ (Finset.univ : Finset (ResLiteral n)),
      2 * n * litOccCount fatLines ℓ <
      ∑ _ℓ ∈ (Finset.univ : Finset (ResLiteral n)), (d + 1) * fatLines.length :=
    Finset.sum_lt_sum_of_nonempty hne hlt_all
  rw [← Finset.mul_sum, Finset.sum_const, hcard, smul_eq_mul] at hsum_lt
  have : 2 * n * ((d + 1) * fatLines.length) ≤ 2 * n * ∑ ℓ : ResLiteral n, litOccCount fatLines ℓ :=
    Nat.mul_le_mul_left _ hsum_ge
  omega

theorem fatCount_restrict_add_occ_le {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C)
    (d : ℕ) (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    fatCount d (restrictProof π x b hnot) +
      litOccCount (π.lines.filter (fun D => d < D.width)) (x, b) ≤ fatCount d π := by
  suffices ∀ L : List (Clause n),
      ((L.filterMap (restrictOpt x b)).filter (fun D => d < D.width)).length +
      ((L.filter (fun D => d < D.width)).filter (fun D => decide ((x, b) ∈ D))).length ≤
      (L.filter (fun D => d < D.width)).length from
    this π.lines
  intro L
  induction L with
  | nil => simp
  | cons D L ih =>
    simp only [List.filterMap_cons, List.filter_cons, restrictOpt]
    by_cases hxb : (x, b) ∈ D
    · by_cases hfat : d < D.width
      · simp only [hxb, hfat, ↓reduceIte, decide_true, List.filter_cons, List.length_cons]
        omega
      · simp only [hxb, hfat, ↓reduceIte, decide_false, Bool.false_eq_true]
        exact ih
    · have hcard_le : Clause.width (D.erase (x, !b)) ≤ D.width := Finset.card_erase_le
      by_cases hfat : d < D.width
      · by_cases hfat' : d < Clause.width (D.erase (x, !b))
        · simp only [hxb, hfat, hfat', ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true, List.filter_cons, List.length_cons]
          omega
        · simp only [hxb, hfat, hfat', ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true, List.filter_cons, List.length_cons]
          omega
      · have hfat' : ¬ (d < Clause.width (D.erase (x, !b))) := by omega
        simp only [hxb, hfat, hfat', ↓reduceIte, decide_false, Bool.false_eq_true,
          List.filter_cons]
        exact ih

theorem fatCount_restrict_le {n : ℕ} {F : CNF n} {C : Clause n} (π : ResProof F C)
    (d : ℕ) (x : Fin n) (b : Bool) (hnot : (x, b) ∉ C) :
    fatCount d (restrictProof π x b hnot) ≤ fatCount d π :=
  le_trans (Nat.le_add_right _ _) (fatCount_restrict_add_occ_le π d x b hnot)

/-- **Ben-Sasson–Wigderson (2001) Theorem 3.5 (Exact Integer Form)**:
If `(2 * n - (d + 1)) ^ b * fatCount d π < (2 * n) ^ b` with `0 < n` and `d + 1 ≤ 2 * n`,
then `F` has a Resolution refutation of width at most `F.width + d + b`. -/
theorem dagRes_size_width_tradeoff_nat {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : d + 1 ≤ 2 * n) :
    ∀ b : ℕ, ∀ v : ℕ, ∀ (F : CNF n) (π : ResProof F ∅),
      π.activeVars.card ≤ v →
      (2 * n - (d + 1)) ^ b * fatCount d π < (2 * n) ^ b →
      ∃ σ : ResProof F ∅, σ.proofWidth ≤ F.width + d + b := by
  intro b
  induction b with
  | zero =>
    intro v F π _ hlt
    simp only [pow_zero, one_mul] at hlt
    have hz : fatCount d π = 0 := by omega
    refine ⟨π, le_trans (proofWidth_le_of_fatCount_eq_zero hz) (by omega)⟩
  | succ b ihb =>
    intro v
    induction v with
    | zero =>
      intro F π hv _
      have hfat0 : fatCount d π = 0 := by
        by_contra hne
        have hpos : 0 < fatCount d π := Nat.pos_of_ne_zero hne
        rcases exists_popular_literal_in_fat π d hn hpos with ⟨⟨x, c⟩, _, hocc⟩
        have hmem_fat : ∃ D ∈ π.lines.filter (fun E => d < E.width), (x, c) ∈ D := by
          have hne' : ((π.lines.filter (fun E => d < E.width)).filter
              (fun D => decide ((x, c) ∈ D))).length > 0 := hocc
          rcases List.exists_mem_of_length_pos hne' with ⟨D, hD⟩
          rw [List.mem_filter] at hD
          exact ⟨D, hD.1, of_decide_eq_true hD.2⟩
        rcases hmem_fat with ⟨D, hD, hxc⟩
        rw [List.mem_filter] at hD
        have hx : x ∈ π.activeVars := mem_activeVars_iff.mpr ⟨D, hD.1, c, hxc⟩
        have : 0 < π.activeVars.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      exact ⟨π, le_trans (proofWidth_le_of_fatCount_eq_zero hfat0) (by omega)⟩
    | succ v ihv =>
      intro F π hv hlt
      by_cases hfat : fatCount d π = 0
      · exact ⟨π, le_trans (proofWidth_le_of_fatCount_eq_zero hfat) (by omega)⟩
      · have hpos : 0 < fatCount d π := Nat.pos_of_ne_zero hfat
        rcases exists_popular_literal_in_fat π d hn hpos with ⟨⟨x, c⟩, hpop, hocc⟩
        have hnot1 : (x, c) ∉ (∅ : Clause n) := Finset.notMem_empty _
        have hnot2 : (x, !c) ∉ (∅ : Clause n) := Finset.notMem_empty _
        let π₁ : ResProof (restrictCNF F x c) ∅ :=
          (restrictProof π x c hnot1).castClause (Finset.erase_empty _)
        let π₂ : ResProof (restrictCNF F x (!c)) ∅ :=
          (restrictProof π x (!c) hnot2).castClause (Finset.erase_empty _)
        have hfat₁ : (2 * n) * fatCount d π₁ ≤ (2 * n - (d + 1)) * fatCount d π := by
          have hadd := fatCount_restrict_add_occ_le π d x c hnot1
          have hmul : (2 * n) * fatCount d (restrictProof π x c hnot1) +
              (2 * n) * litOccCount (π.lines.filter (fun D => d < D.width)) (x, c) ≤
              (2 * n) * fatCount d π := by
            rw [← Nat.mul_add]
            exact Nat.mul_le_mul_left _ hadd
          have hsub : (2 * n - (d + 1)) * fatCount d π + (d + 1) * fatCount d π =
              (2 * n) * fatCount d π := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hd]
          have hfat_eq : fatCount d π₁ = fatCount d (restrictProof π x c hnot1) := rfl
          rw [hfat_eq]
          omega
        have hlt₁ : (2 * n - (d + 1)) ^ b * fatCount d π₁ < (2 * n) ^ b := by
          have h1 : (2 * n) * ((2 * n - (d + 1)) ^ b * fatCount d π₁) ≤
              (2 * n - (d + 1)) ^ (b + 1) * fatCount d π := by
            calc
              (2 * n) * ((2 * n - (d + 1)) ^ b * fatCount d π₁)
                  = (2 * n - (d + 1)) ^ b * ((2 * n) * fatCount d π₁) := by ring
              _ ≤ (2 * n - (d + 1)) ^ b * ((2 * n - (d + 1)) * fatCount d π) :=
                Nat.mul_le_mul_left _ hfat₁
              _ = (2 * n - (d + 1)) ^ (b + 1) * fatCount d π := by ring
          have h2 : (2 * n - (d + 1)) ^ (b + 1) * fatCount d π < (2 * n) * (2 * n) ^ b := by
            simpa [pow_succ, mul_comm] using hlt
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
        have hx_active : x ∈ π.activeVars := by
          rcases List.exists_mem_of_length_pos hocc with ⟨D, hD⟩
          rw [List.mem_filter] at hD
          have hDlines : D ∈ π.lines := (List.mem_filter.mp hD.1).1
          exact mem_activeVars_iff.mpr ⟨D, hDlines, c, of_decide_eq_true hD.2⟩
        have hv₂ : π₂.activeVars.card ≤ v := by
          have hsub := restrictProof_activeVars_subset π x (!c) hnot2
          have hvars_eq : π₂.activeVars = (restrictProof π x (!c) hnot2).activeVars := rfl
          rw [hvars_eq]
          have hle := Finset.card_le_card hsub
          have herase := Finset.card_erase_of_mem hx_active
          omega
        have hlt₂ : (2 * n - (d + 1)) ^ (b + 1) * fatCount d π₂ < (2 * n) ^ (b + 1) := by
          have hfat₂ : fatCount d π₂ ≤ fatCount d π := fatCount_restrict_le π d x (!c) hnot2
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hfat₂) hlt
        rcases ihb π₁.activeVars.card (restrictCNF F x c) π₁ (le_refl _) hlt₁ with ⟨σ₁, hσ₁⟩
        rcases ihv (restrictCNF F x (!c)) π₂ hv₂ hlt₂ with ⟨σ₂, hσ₂⟩
        have hσ₁' : σ₁.proofWidth ≤ F.width + d + b :=
          le_trans hσ₁ (by have := restrictCNF_width_le F x c; omega)
        have hσ₂' : σ₂.proofWidth ≤ F.width + d + b + 1 :=
          le_trans hσ₂ (by have := restrictCNF_width_le F x (!c); omega)
        rcases width_combine_restrictions σ₁ hσ₁' σ₂ hσ₂' with ⟨σ, hσ⟩
        refine ⟨σ, le_trans hσ ?_⟩
        exact max_le (le_refl _) (by omega)

/-- **Ben-Sasson–Wigderson (2001) Theorem 3.5 (Real Form)**:
If `(π.size : ℝ) * (1 - (d + 1 : ℝ) / (2 * n)) ^ b < 1`, then `minResWidth F ≤ F.width + d + b`. -/
theorem dagRes_size_width_tradeoff {n : ℕ} (hn : 0 < n) {F : CNF n} (π : ResProof F ∅)
    (d b : ℕ) (hd : d + 1 ≤ 2 * n)
    (h : (π.size : ℝ) * (1 - ((d + 1 : ℝ) / (2 * n))) ^ b < 1) :
    minResWidth F ≤ F.width + d + b := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnat : (2 * n - (d + 1)) ^ b * fatCount d π < (2 * n) ^ b := by
    have hreal : ((2 * n - (d + 1) : ℕ) : ℝ) ^ b * (fatCount d π : ℝ) < ((2 * n : ℕ) : ℝ) ^ b := by
      have hfrac : 1 - ((d + 1 : ℝ) / (2 * n)) = ((2 * n - (d + 1) : ℕ) : ℝ) / (2 * (n : ℝ)) := by
        rw [Nat.cast_sub hd]
        push_cast
        field_simp
      rw [hfrac, div_pow, ← mul_div_assoc] at h
      have hpow_pos : (0 : ℝ) < (2 * (n : ℝ)) ^ b := by positivity
      have hmul : (π.size : ℝ) * ((2 * n - (d + 1) : ℕ) : ℝ) ^ b < (2 * (n : ℝ)) ^ b :=
        (div_lt_one hpow_pos).mp h
      have hfat_le : (fatCount d π : ℝ) ≤ (π.size : ℝ) := Nat.cast_le.mpr (fatCount_le_size d π)
      have h1 : ((2 * n - (d + 1) : ℕ) : ℝ) ^ b * (fatCount d π : ℝ) ≤
          (π.size : ℝ) * ((2 * n - (d + 1) : ℕ) : ℝ) ^ b := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hfat_le (by positivity)
      have hcast : ((2 * n : ℕ) : ℝ) ^ b = (2 * (n : ℝ)) ^ b := by push_cast; rfl
      rw [hcast]
      exact lt_of_le_of_lt h1 hmul
    exact_mod_cast hreal
  rcases dagRes_size_width_tradeoff_nat hn d hd b π.activeVars.card F π (le_refl _) hnat with
    ⟨σ, hσ⟩
  exact le_trans (minResWidth_le_of_proof σ) hσ

/-- **Ben-Sasson–Wigderson (2001) Corollary 3.6 (Exponential Size–Width Lower Bound)**:
For any Resolution refutation `π` of `F` over `n > 0` variables,
`Real.exp (((minResWidth F - F.width - 1 : ℕ) : ℝ) ^ 2 / (8 * n)) ≤ (π.size : ℝ)`. -/
theorem dagRes_size_ge_exp {n : ℕ} (hn : 0 < n) {F : CNF n} (π : ResProof F ∅) :
    Real.exp (((minResWidth F - F.width - 1 : ℕ) : ℝ) ^ 2 / (8 * n)) ≤ (π.size : ℝ) := by
  set m := minResWidth F - F.width - 1
  by_cases hm0 : m = 0
  · rw [hm0]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero]
    exact_mod_cast π.size_pos
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmin_le : minResWidth F ≤ 2 * n := by
      have hπ : π.proofWidth ≤ 2 * n := by
        rw [ResProof.proofWidth, listWidth_le_iff]
        intro D _
        calc
          D.width = D.card := rfl
          _ ≤ (Finset.univ : Finset (ResLiteral n)).card := Finset.card_le_univ D
          _ = 2 * n := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      exact le_trans (minResWidth_le_of_proof π) hπ
    set d := m / 2
    set b := m - d
    have hdb : d + b = m := Nat.add_sub_cancel' (Nat.div_le_self m 2)
    have hd : d + 1 ≤ 2 * n := by omega
    have hlt_min : F.width + d + b < minResWidth F := by omega
    have hge_one : 1 ≤ (π.size : ℝ) * (1 - ((d + 1 : ℝ) / (2 * n))) ^ b := by
      by_contra hlt
      push Not at hlt
      have := dagRes_size_width_tradeoff hn π d b hd hlt
      omega
    have hnonneg : (0 : ℝ) ≤ 1 - ((d + 1 : ℝ) / (2 * n)) := by
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hle : ((d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd
      have hdiv : ((d + 1 : ℝ) / (2 * n)) ≤ 1 := by
        rw [div_le_one h2n_pos]
        simpa using hle
      linarith
    have hexp_step : 1 - ((d + 1 : ℝ) / (2 * n)) ≤ Real.exp (-((d + 1 : ℝ) / (2 * n))) := by
      have := Real.add_one_le_exp (-((d + 1 : ℝ) / (2 * n)))
      linarith
    have hpow_le : (1 - ((d + 1 : ℝ) / (2 * n))) ^ b ≤
        Real.exp (-(((d + 1 : ℝ) * (b : ℝ)) / (2 * n))) := by
      calc
        (1 - ((d + 1 : ℝ) / (2 * n))) ^ b
            ≤ (Real.exp (-((d + 1 : ℝ) / (2 * n)))) ^ b :=
          pow_le_pow_left₀ hnonneg hexp_step b
        _ = Real.exp ((b : ℝ) * -((d + 1 : ℝ) / (2 * n))) := (Real.exp_nat_mul _ b).symm
        _ = Real.exp (-(((d + 1 : ℝ) * (b : ℝ)) / (2 * n))) := by ring_nf
    have h1 : 1 ≤ (π.size : ℝ) * Real.exp (-(((d + 1 : ℝ) * (b : ℝ)) / (2 * n))) :=
      le_trans hge_one (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
    have h2 : Real.exp (((d + 1 : ℝ) * (b : ℝ)) / (2 * n)) ≤ (π.size : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1
        (le_of_lt (Real.exp_pos (((d + 1 : ℝ) * (b : ℝ)) / (2 * n))))
      rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
      simpa using hmul
    have hquad_nat : m ^ 2 ≤ 4 * (d + 1) * b := by
      have hmod : m = 2 * d + m % 2 := (Nat.div_add_mod m 2).symm
      have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · have hm' : m = 2 * d := by omega
        have hb' : b = d := by omega
        rw [hm', hb']; nlinarith
      · have hm' : m = 2 * d + 1 := by omega
        have hb' : b = d + 1 := by omega
        rw [hm', hb']; nlinarith
    have hquad : ((m : ℝ) ^ 2) / (8 * (n : ℝ)) ≤ ((d + 1 : ℝ) * (b : ℝ)) / (2 * (n : ℝ)) := by
      have hq : (m : ℝ) ^ 2 ≤ 4 * ((d : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hquad_nat
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have h8n_pos : (0 : ℝ) < 8 * (n : ℝ) := by positivity
      rw [div_le_div_iff₀ h8n_pos h2n_pos]
      nlinarith
    exact le_trans (Real.exp_le_exp.mpr hquad) h2

/-! ## Section 3: The Ben-Sasson–Wigderson Subadditive Measure Theorem -/

/-- **BSW Subadditive Measure Theorem**:
Suppose `μ : Clause n → ℕ` is a complexity measure on clauses satisfying:
- `μ C ≤ 1` for every axiom `C ∈ F`,
- antitone under weakening: `C₁ ⊆ C₂ → μ C₂ ≤ μ C₁`,
- subadditive under resolution: `μ (resolvent C₁ C₂ v) ≤ μ C₁ + μ C₂`,
- high complexity at the empty clause: `t ≤ μ ∅` with `1 ≤ t`.
Then every Resolution refutation `π` of `F` contains a clause `C` with
`t / 2 < μ C ∧ μ C ≤ t`. -/
theorem bsw_subadditive_measure_exists_mid {n : ℕ} {F : CNF n}
    (μ : Clause n → ℕ) (t : ℕ) (ht : 1 ≤ t)
    (h_axiom : ∀ C ∈ F, μ C ≤ 1)
    (h_weaken : ∀ C₁ C₂ : Clause n, C₁ ⊆ C₂ → μ C₂ ≤ μ C₁)
    (h_res : ∀ (C₁ C₂ : Clause n) (v : Fin n), μ (resolvent C₁ C₂ v) ≤ μ C₁ + μ C₂)
    (h_empty : t ≤ μ ∅)
    (π : ResProof F ∅) :
    ∃ C ∈ π.lines, t / 2 < μ C ∧ μ C ≤ t := by
  suffices ∀ L : List (Clause n), ValidLines F L → (∃ C ∈ L, t / 2 < μ C) →
      ∃ C ∈ L, t / 2 < μ C ∧ μ C ≤ t by
    apply this π.lines π.valid
    exact ⟨∅, π.mem_last, by omega⟩
  intro L hL hex
  induction L using List.reverseRecOn with
  | nil =>
    rcases hex with ⟨C, hC, _⟩
    simp at hC
  | append_singleton L D ih =>
    rw [ValidLines.snoc_iff] at hL
    by_cases hprev : ∃ C ∈ L, t / 2 < μ C
    · rcases ih hL.1 hprev with ⟨C, hCL, hlt, hle⟩
      exact ⟨C, List.mem_append_left _ hCL, hlt, hle⟩
    · push Not at hprev
      have hD_gt : t / 2 < μ D := by
        rcases hex with ⟨C, hC, hgt⟩
        rcases List.mem_append.mp hC with hCL | hCD
        · exact absurd hgt (not_lt.mpr (hprev C hCL))
        · simp only [List.mem_singleton] at hCD
          subst hCD
          exact hgt
      refine ⟨D, by simp, hD_gt, ?_⟩
      rcases hL.2 with hAx | ⟨E, hEL, hED⟩ | ⟨E₁, hE₁, E₂, hE₂, v, rfl⟩
      · exact le_trans (h_axiom D hAx) ht
      · have h1 := h_weaken E D hED
        have h2 := hprev E hEL
        omega
      · have h1 := h_res E₁ E₂ v
        have h2 := hprev E₁ hE₁
        have h3 := hprev E₂ hE₂
        omega

/-! ## Section 4: Tseitin Formulas on Graphs and Exponential DAG Lower Bounds -/

/-- A finite loopless undirected multigraph with `V` vertices and `m` edges. -/
structure TseitinGraph (V m : ℕ) where
  ends : Fin m → Fin V × Fin V
  loopless : ∀ e : Fin m, (ends e).1 ≠ (ends e).2

/-- Conversion from `Bool` to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem zmod2_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x + 1 = y := by
  revert x y h; decide

theorem boolToZMod2_not (b : Bool) : boolToZMod2 (!b) = boolToZMod2 b + 1 := by
  cases b <;> decide

theorem sum_boolToZMod2_eq_card_filter {α : Type*} (s : Finset α) (f : α → Bool) :
    ∑ a ∈ s, boolToZMod2 (f a) = ((s.filter (fun a => f a = true)).card : ZMod 2) := by
  simp [boolToZMod2]

theorem natCast_zmod2_eq_one_iff (k : ℕ) : (k : ZMod 2) = 1 ↔ k % 2 = 1 := by
  have hmod : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    rw [← ZMod.natCast_mod]
  rw [hmod]
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
  rcases hcases with h | h <;> simp [h]

/-- The set of edges incident to vertex `v` in `G`. -/
def TseitinGraph.incEdges {V m : ℕ} (G : TseitinGraph V m) (v : Fin V) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (G.ends e).1 = v ∨ (G.ends e).2 = v)

/-- The maximum vertex degree of `G`. -/
def TseitinGraph.maxDeg {V m : ℕ} (G : TseitinGraph V m) : ℕ :=
  (Finset.univ : Finset (Fin V)).sup (fun v => (G.incEdges v).card)

/-- The edge boundary `∂U` of a vertex subset `U`: edges with exactly one endpoint in `U`. -/
def TseitinGraph.edgeBoundary {V m : ℕ} (G : TseitinGraph V m) (U : Finset (Fin V)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => ((G.ends e).1 ∈ U) ≠ ((G.ends e).2 ∈ U))

/-- Adjacency of two vertices in `G`. -/
def TseitinGraph.Adj {V m : ℕ} (G : TseitinGraph V m) (u w : Fin V) : Prop :=
  ∃ e : Fin m, G.ends e = (u, w) ∨ G.ends e = (w, u)

theorem TseitinGraph.adj_symm {V m : ℕ} {G : TseitinGraph V m} {u w : Fin V}
    (h : G.Adj u w) : G.Adj w u := by
  rcases h with ⟨e, h1 | h2⟩
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

/-- A graph is connected if every pair of vertices is linked by a walk. -/
def TseitinGraph.IsConnected {V m : ℕ} (G : TseitinGraph V m) : Prop :=
  ∀ u w : Fin V, Relation.ReflTransGen G.Adj u w

/-- The parity (in `ZMod 2`) of edges incident to vertex `v` under edge assignment `α`. -/
def TseitinGraph.vertexParity {V m : ℕ} (G : TseitinGraph V m) (α : Fin m → Bool) (v : Fin V) :
    ZMod 2 :=
  ∑ e ∈ G.incEdges v, boolToZMod2 (α e)

/-- **Handshaking Lemma over `ZMod 2`**: The sum of vertex parities over `U` equals the sum
of edge values on the edge boundary `∂U`. -/
theorem TseitinGraph.sum_vertexParity_eq_boundary {V m : ℕ} (G : TseitinGraph V m)
    (α : Fin m → Bool) (U : Finset (Fin V)) :
    ∑ v ∈ U, G.vertexParity α v = ∑ e ∈ G.edgeBoundary U, boolToZMod2 (α e) := by
  have h1 : ∀ v : Fin V, G.vertexParity α v =
      ∑ e : Fin m, if (G.ends e).1 = v ∨ (G.ends e).2 = v then boolToZMod2 (α e) else 0 := by
    intro v
    simp [TseitinGraph.vertexParity, TseitinGraph.incEdges, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : Fin m,
      (∑ v ∈ U, if (G.ends e).1 = v ∨ (G.ends e).2 = v then boolToZMod2 (α e) else 0) =
      if ((G.ends e).1 ∈ U) ≠ ((G.ends e).2 ∈ U) then boolToZMod2 (α e) else 0 := by
    intro e
    have hne : (G.ends e).1 ≠ (G.ends e).2 := G.loopless e
    have hsplit : ∀ v : Fin V,
        (if (G.ends e).1 = v ∨ (G.ends e).2 = v then boolToZMod2 (α e) else 0) =
        (if (G.ends e).1 = v then boolToZMod2 (α e) else 0) +
        (if (G.ends e).2 = v then boolToZMod2 (α e) else 0) := by
      intro v
      by_cases h1 : (G.ends e).1 = v
      · have h2 : (G.ends e).2 ≠ v := fun h => hne (h1.trans h.symm)
        simp [h1, h2]
      · by_cases h2 : (G.ends e).2 = v <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have ha : (∑ v ∈ U, if (G.ends e).1 = v then boolToZMod2 (α e) else 0) =
        if (G.ends e).1 ∈ U then boolToZMod2 (α e) else 0 := by
      simp [Finset.sum_ite_eq]
    have hb : (∑ v ∈ U, if (G.ends e).2 = v then boolToZMod2 (α e) else 0) =
        if (G.ends e).2 ∈ U then boolToZMod2 (α e) else 0 := by
      simp [Finset.sum_ite_eq]
    rw [ha, hb]
    by_cases h1U : (G.ends e).1 ∈ U <;> by_cases h2U : (G.ends e).2 ∈ U <;>
      simp [h1U, h2U, zmod2_add_self]
  simp_rw [h2]
  simp [TseitinGraph.edgeBoundary, Finset.sum_filter]

/-- Clause forbidding assignment `α` from agreeing with subset `S ⊆ E` on edges `E`. -/
def parityForbidClause {m : ℕ} (E S : Finset (Fin m)) : Clause m :=
  E.image (fun e => (e, !(decide (e ∈ S))))

theorem parityForbidClause_width {m : ℕ} (E S : Finset (Fin m)) :
    (parityForbidClause E S).width = E.card := by
  unfold parityForbidClause Clause.width
  apply Finset.card_image_of_injective
  intro e₁ e₂ h
  exact congrArg Prod.fst h

theorem not_eval_parityForbidClause_iff {m : ℕ} (α : Fin m → Bool) (E S : Finset (Fin m)) :
    ¬ (parityForbidClause E S).eval α ↔ ∀ e ∈ E, α e = decide (e ∈ S) := by
  simp only [Clause.eval, parityForbidClause, Finset.mem_image, not_exists, not_and]
  constructor
  · intro h e he
    have hne : α e ≠ !(decide (e ∈ S)) := h (e, !(decide (e ∈ S))) ⟨e, he, rfl⟩
    cases hα : α e <;> cases hd : decide (e ∈ S) <;> simp_all
  · intro h ℓ ⟨e, he, hEq⟩
    subst hEq
    have := h e he
    simp [this]

/-- The CNF encoding of the parity constraint `vertexParity G α v = boolToZMod2 (χ v)`. -/
def tseitinVertexCNF {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool) (v : Fin V) : CNF m :=
  ((G.incEdges v).powerset.filter (fun S => (S.card : ZMod 2) ≠ boolToZMod2 (χ v))).image
    (parityForbidClause (G.incEdges v))

theorem eval_tseitinVertexCNF_iff {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool) (v : Fin V)
    (α : Fin m → Bool) :
    (tseitinVertexCNF G χ v).eval α ↔ G.vertexParity α v = boolToZMod2 (χ v) := by
  constructor
  · intro heval
    let S := (G.incEdges v).filter (fun e => α e = true)
    have hSsub : S ⊆ G.incEdges v := Finset.filter_subset _ _
    have hpar : G.vertexParity α v = (S.card : ZMod 2) :=
      sum_boolToZMod2_eq_card_filter (G.incEdges v) α
    rw [hpar]
    by_contra hne
    have hCmem : parityForbidClause (G.incEdges v) S ∈ tseitinVertexCNF G χ v := by
      simp only [tseitinVertexCNF, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨S, ⟨hSsub, hne⟩, rfl⟩
    have hsat := heval _ hCmem
    have hnot : ¬ (parityForbidClause (G.incEdges v) S).eval α := by
      rw [not_eval_parityForbidClause_iff]
      intro e he
      simp [S, he]
    exact hnot hsat
  · intro hpar C hC
    simp only [tseitinVertexCNF, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hC
    rcases hC with ⟨S, ⟨hSsub, hSne⟩, rfl⟩
    by_contra hnot
    rw [not_eval_parityForbidClause_iff] at hnot
    have hSeq : (G.incEdges v).filter (fun e => α e = true) = S := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he, hα⟩
        have := hnot e he
        rw [hα] at this
        exact of_decide_eq_true this.symm
      · intro heS
        exact ⟨hSsub heS, by rw [hnot e (hSsub heS)]; simp [heS]⟩
    have hpar' : G.vertexParity α v = (S.card : ZMod 2) := by
      unfold TseitinGraph.vertexParity
      rw [sum_boolToZMod2_eq_card_filter, hSeq]
    exact hSne (hpar'.symm.trans hpar)

/-- The **Tseitin CNF formula** `TseitinCNF G χ` encoding vertex parity constraints for all
vertices of `G`. -/
def TseitinCNF {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool) : CNF m :=
  Finset.univ.biUnion (tseitinVertexCNF G χ)

theorem eval_tseitinCNF_iff {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (α : Fin m → Bool) :
    (TseitinCNF G χ).eval α ↔ ∀ v : Fin V, G.vertexParity α v = boolToZMod2 (χ v) := by
  simp only [CNF.eval, TseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro h v
    rw [← eval_tseitinVertexCNF_iff]
    intro C hC
    exact h C ⟨v, hC⟩
  · intro h C ⟨v, hC⟩
    exact (eval_tseitinVertexCNF_iff G χ v α).mpr (h v) C hC

/-- **Unsatisfiability of Tseitin Formulas**: if the total charge `χ` is odd, `TseitinCNF G χ`
is unsatisfiable. -/
theorem tseitin_unsat {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1) :
    (TseitinCNF G χ).IsUnsat := by
  intro α hα
  rw [eval_tseitinCNF_iff] at hα
  have hsum : ∑ v : Fin V, G.vertexParity α v = ∑ v : Fin V, boolToZMod2 (χ v) :=
    Finset.sum_congr rfl fun v _ => hα v
  have hlhs : ∑ v : Fin V, G.vertexParity α v = 0 := by
    rw [G.sum_vertexParity_eq_boundary α Finset.univ]
    have hbd : G.edgeBoundary Finset.univ = ∅ := by
      ext e; simp [TseitinGraph.edgeBoundary]
    rw [hbd, Finset.sum_empty]
  have hrhs : ∑ v : Fin V, boolToZMod2 (χ v) = 1 := by
    rw [sum_boolToZMod2_eq_card_filter, natCast_zmod2_eq_one_iff]
    exact hodd
  rw [hlhs, hrhs] at hsum
  exact absurd hsum (by decide)

/-- Every clause of `TseitinCNF G χ` has width at most the maximum degree of `G`. -/
theorem tseitin_width_le_maxDeg {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool) :
    (TseitinCNF G χ).width ≤ G.maxDeg := by
  rw [CNF.width_le_iff]
  intro C hC
  simp only [TseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and,
    tseitinVertexCNF, Finset.mem_image] at hC
  rcases hC with ⟨v, S, _, rfl⟩
  rw [parityForbidClause_width]
  exact Finset.le_sup (f := fun u => (G.incEdges u).card) (Finset.mem_univ v)

/-- Flip the Boolean value assigned to a single edge `e₀`. -/
def toggleEdge {m : ℕ} (α : Fin m → Bool) (e₀ : Fin m) : Fin m → Bool :=
  fun e => if e = e₀ then !α e else α e

theorem vertexParity_toggleEdge {V m : ℕ} (G : TseitinGraph V m) (α : Fin m → Bool)
    (e₀ : Fin m) (v : Fin V) :
    G.vertexParity (toggleEdge α e₀) v =
      G.vertexParity α v +
        (if (G.ends e₀).1 = v then 1 else 0) +
        (if (G.ends e₀).2 = v then 1 else 0) := by
  have hne : (G.ends e₀).1 ≠ (G.ends e₀).2 := G.loopless e₀
  unfold TseitinGraph.vertexParity
  by_cases hinc : e₀ ∈ G.incEdges v
  · rw [← Finset.add_sum_erase _ _ hinc, ← Finset.add_sum_erase _ _ hinc]
    have hrest : ∑ e ∈ (G.incEdges v).erase e₀, boolToZMod2 (toggleEdge α e₀ e) =
        ∑ e ∈ (G.incEdges v).erase e₀, boolToZMod2 (α e) := by
      apply Finset.sum_congr rfl
      intro e he
      have hne' : e ≠ e₀ := (Finset.mem_erase.mp he).1
      simp [toggleEdge, hne']
    rw [hrest]
    simp only [toggleEdge, ↓reduceIte, boolToZMod2_not]
    simp only [TseitinGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
    rcases hinc with h1 | h2
    · have h2 : (G.ends e₀).2 ≠ v := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
      ring
    · have h1 : (G.ends e₀).1 ≠ v := fun h => hne (h.trans h2.symm)
      simp [h1, h2]
      ring
  · have hsame : ∑ e ∈ G.incEdges v, boolToZMod2 (toggleEdge α e₀ e) =
        ∑ e ∈ G.incEdges v, boolToZMod2 (α e) := by
      apply Finset.sum_congr rfl
      intro e he
      have hne' : e ≠ e₀ := fun h => hinc (h ▸ he)
      simp [toggleEdge, hne']
    rw [hsame]
    simp only [TseitinGraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hinc
    simp [hinc.1, hinc.2]

theorem exists_toggle_walk {V m : ℕ} (G : TseitinGraph V m) {u w : Fin V}
    (hreach : Relation.ReflTransGen G.Adj u w) (α : Fin m → Bool) :
    ∃ α' : Fin m → Bool, ∀ v : Fin V,
      G.vertexParity α' v = G.vertexParity α v +
        (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  induction hreach with
  | refl =>
    refine ⟨α, fun v => ?_⟩
    by_cases hv : v = u
    · simp [hv, add_assoc, zmod2_add_self]
    · simp [hv]
  | @tail b c _ hbc ih =>
    rcases ih with ⟨α₁, hα₁⟩
    rcases hbc with ⟨e, he | he⟩
    · refine ⟨toggleEdge α₁ e, fun v => ?_⟩
      rw [vertexParity_toggleEdge, hα₁ v, he]
      by_cases hvb : v = b
      · subst hvb
        simp only [↓reduceIte, eq_comm (a := c)]
        have : ∀ x y z : ZMod 2, x + y + 1 + 1 + z = x + y + z := by
          intro x y z; revert x y z; decide
        exact this _ _ _
      · have hbv : b ≠ v := fun h => hvb h.symm
        simp only [hvb, hbv, ↓reduceIte, add_zero, eq_comm (a := c)]
    · refine ⟨toggleEdge α₁ e, fun v => ?_⟩
      rw [vertexParity_toggleEdge, hα₁ v, he]
      by_cases hvb : v = b
      · subst hvb
        have : ∀ x y z : ZMod 2, x + y + 1 + z + 1 = x + y + z := by
          intro x y z; revert x y z; decide
        simpa [eq_comm (a := c)] using this (G.vertexParity α v)
          (if v = u then 1 else 0) (if v = c then 1 else 0)
      · have hbv : b ≠ v := fun h => hvb h.symm
        simp only [hvb, hbv, ↓reduceIte, add_zero, eq_comm (a := c)]

/-- In a connected graph `G`, any proper vertex subset `U` has an assignment satisfying all
parity constraints in `U`. -/
theorem tseitin_proper_subset_sat {V m : ℕ} (G : TseitinGraph V m) (hconn : G.IsConnected)
    (χ : Fin V → Bool) (U : Finset (Fin V)) (hproper : U.card < V) :
    ∃ α : Fin m → Bool, ∀ v ∈ U, G.vertexParity α v = boolToZMod2 (χ v) := by
  have hr : ∃ r : Fin V, r ∉ U := by
    by_contra hall
    push Not at hall
    have hU : U = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hU, Finset.card_univ, Fintype.card_fin] at hproper
    omega
  rcases hr with ⟨r, hrU⟩
  suffices ∀ S : Finset (Fin V), S ⊆ U →
      ∃ α : Fin m → Bool,
        (∀ v ∈ S, G.vertexParity α v = boolToZMod2 (χ v)) ∧
        (∀ v ∈ U \ S, G.vertexParity α v = 0) by
    rcases this U (Finset.Subset.refl U) with ⟨α, hα, _⟩
    exact ⟨α, hα⟩
  intro S
  classical
  induction S using Finset.induction with
  | empty =>
    intro _
    refine ⟨fun _ => false, by simp, fun v _ => ?_⟩
    simp [TseitinGraph.vertexParity, boolToZMod2]
  | insert u S huS ih =>
    intro hsub
    have huU : u ∈ U := hsub (Finset.mem_insert_self u S)
    have hSsub : S ⊆ U := Finset.Subset.trans (Finset.subset_insert u S) hsub
    rcases ih hSsub with ⟨α, hS, hrest⟩
    have hu_zero : G.vertexParity α u = 0 := hrest u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
    cases hχu : χ u with
    | false =>
      refine ⟨α, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · simpa [boolToZMod2, hχu] using hu_zero
        · exact hS v hvS
      · intro v hv
        exact hrest v (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
          fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)⟩)
    | true =>
      rcases exists_toggle_walk G (hconn u r) α with ⟨α', hα'⟩
      have hur : u ≠ r := fun h => hrU (h ▸ huU)
      refine ⟨α', ?_, ?_⟩
      · intro v hv
        have hvr : v ≠ r := fun h => hrU (h ▸ hsub hv)
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · rw [hα' v, hu_zero]
          simp [hvr, boolToZMod2, hχu]
        · have hvu : v ≠ u := fun h => huS (h ▸ hvS)
          rw [hα' v]
          simp [hvu, hvr, hS v hvS]
      · intro v hv
        have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ insert u S := (Finset.mem_sdiff.mp hv).2
        have hvu : v ≠ u := fun h => hvnot (h ▸ Finset.mem_insert_self u S)
        have hvr : v ≠ r := fun h => hrU (h ▸ hvU)
        have hvS : v ∉ S := fun h => hvnot (Finset.mem_insert_of_mem h)
        rw [hα' v]
        simp [hvu, hvr, hrest v (Finset.mem_sdiff.mpr ⟨hvU, hvS⟩)]

/-- Semantic entailment of a clause `C` from the parity constraints of vertex subset `U`. -/
def TseitinEntails {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (U : Finset (Fin V)) (C : Clause m) : Prop :=
  ∀ α : Fin m → Bool, (∀ v ∈ U, G.vertexParity α v = boolToZMod2 (χ v)) → C.eval α

/-- Subadditive measure `μ(C)` for Tseitin formulas: minimum number of vertices whose parity
constraints semantically imply `C`. -/
noncomputable def tseitinMeasure {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (C : Clause m) : ℕ :=
  sInf { k : ℕ | ∃ U : Finset (Fin V), U.card = k ∧ TseitinEntails G χ U C }

theorem tseitinMeasure_mem {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1) (C : Clause m) :
    ∃ U : Finset (Fin V), U.card = tseitinMeasure G χ C ∧ TseitinEntails G χ U C := by
  have hne : { k : ℕ | ∃ U : Finset (Fin V), U.card = k ∧ TseitinEntails G χ U C }.Nonempty := by
    refine ⟨V, Finset.univ, by simp, fun α hα => ?_⟩
    exact False.elim (tseitin_unsat G χ hodd α ((eval_tseitinCNF_iff G χ α).mpr fun v =>
      hα v (Finset.mem_univ v)))
  exact Nat.sInf_mem hne

theorem tseitinMeasure_le {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    {U : Finset (Fin V)} {C : Clause m} (h : TseitinEntails G χ U C) :
    tseitinMeasure G χ C ≤ U.card :=
  Nat.sInf_le ⟨U, rfl, h⟩

theorem tseitinMeasure_axiom {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    {C : Clause m} (hC : C ∈ TseitinCNF G χ) :
    tseitinMeasure G χ C ≤ 1 := by
  simp only [TseitinCNF, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
  rcases hC with ⟨v, hCv⟩
  have hent : TseitinEntails G χ {v} C := by
    intro α hα
    exact (eval_tseitinVertexCNF_iff G χ v α).mpr (hα v (Finset.mem_singleton_self v)) C hCv
  simpa using tseitinMeasure_le G χ hent

theorem tseitinMeasure_weaken {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (C₁ C₂ : Clause m) (hsub : C₁ ⊆ C₂) :
    tseitinMeasure G χ C₂ ≤ tseitinMeasure G χ C₁ := by
  rcases tseitinMeasure_mem G χ hodd C₁ with ⟨U, hUcard, hUent⟩
  rw [← hUcard]
  exact tseitinMeasure_le G χ (fun α hα => Clause.eval_mono hsub (hUent α hα))

theorem tseitinMeasure_resolve {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (C₁ C₂ : Clause m) (e : Fin m) :
    tseitinMeasure G χ (resolvent C₁ C₂ e) ≤
      tseitinMeasure G χ C₁ + tseitinMeasure G χ C₂ := by
  rcases tseitinMeasure_mem G χ hodd C₁ with ⟨U₁, h1card, h1ent⟩
  rcases tseitinMeasure_mem G χ hodd C₂ with ⟨U₂, h2card, h2ent⟩
  have hent : TseitinEntails G χ (U₁ ∪ U₂) (resolvent C₁ C₂ e) := by
    intro α hα
    exact resolvent_sound
      (h1ent α fun v hv => hα v (Finset.mem_union_left _ hv))
      (h2ent α fun v hv => hα v (Finset.mem_union_right _ hv))
  calc
    tseitinMeasure G χ (resolvent C₁ C₂ e) ≤ (U₁ ∪ U₂).card := tseitinMeasure_le G χ hent
    _ ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
    _ = tseitinMeasure G χ C₁ + tseitinMeasure G χ C₂ := by rw [h1card, h2card]

theorem tseitinMeasure_empty {V m : ℕ} (G : TseitinGraph V m) (hconn : G.IsConnected)
    (χ : Fin V → Bool) (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1) :
    V ≤ tseitinMeasure G χ ∅ := by
  rcases tseitinMeasure_mem G χ hodd ∅ with ⟨U, hUcard, hUent⟩
  rw [← hUcard]
  by_contra hlt
  push Not at hlt
  rcases tseitin_proper_subset_sat G hconn χ U hlt with ⟨α, hα⟩
  exact Clause.eval_empty α (hUent α hα)

/-- **Boundary-to-Width Lemma for Tseitin Formulas**:
If `U` is a minimum-cardinality vertex subset implying clause `C`, then every edge in `∂U`
must occur in `C`, so `(G.edgeBoundary U).card ≤ C.width`. -/
theorem tseitin_boundary_le_width_of_minimal {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    {C : Clause m} {U : Finset (Fin V)}
    (hmin : U.card = tseitinMeasure G χ C) (hent : TseitinEntails G χ U C) :
    (G.edgeBoundary U).card ≤ C.width := by
  have hsub : G.edgeBoundary U ⊆ C.image Prod.fst := by
    intro e he
    simp only [TseitinGraph.edgeBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hsplit : ∃ u w : Fin V, u ∈ U ∧ w ∉ U ∧
        ((G.ends e).1 = u ∧ (G.ends e).2 = w ∨ (G.ends e).1 = w ∧ (G.ends e).2 = u) := by
      by_cases h1 : (G.ends e).1 ∈ U
      · have h2 : (G.ends e).2 ∉ U := by intro h; exact he (propext ⟨fun _ => h, fun _ => h1⟩)
        exact ⟨(G.ends e).1, (G.ends e).2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
      · have h2 : (G.ends e).2 ∈ U := by
          by_contra h2
          exact he (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
        exact ⟨(G.ends e).2, (G.ends e).1, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
    rcases hsplit with ⟨u, w, huU, hwU, hends⟩
    by_contra hnot_mem
    have hlt_card : (U.erase u).card < tseitinMeasure G χ C := by
      rw [← hmin, Finset.card_erase_of_mem huU]
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
      omega
    have hnot_ent : ¬ TseitinEntails G χ (U.erase u) C := by
      intro hent'
      have := tseitinMeasure_le G χ hent'
      omega
    unfold TseitinEntails at hnot_ent
    push Not at hnot_ent
    rcases hnot_ent with ⟨α, hα_erase, hα_notC⟩
    by_cases hu_sat : G.vertexParity α u = boolToZMod2 (χ u)
    · apply hα_notC
      apply hent α
      intro v hv
      by_cases hvu : v = u
      · exact hvu ▸ hu_sat
      · exact hα_erase v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    · let α' := toggleEdge α e
      have hα'_sat : ∀ v ∈ U, G.vertexParity α' v = boolToZMod2 (χ v) := by
        intro v hv
        have hvw : v ≠ w := fun h => hwU (h ▸ hv)
        rw [vertexParity_toggleEdge]
        by_cases hvu : v = u
        · subst hvu
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            have hne : w ≠ v := hvw.symm
            simp only [↓reduceIte, hne, add_zero]
            exact zmod2_add_one_of_ne hu_sat
          · rw [h1, h2]
            have hne : w ≠ v := hvw.symm
            simp only [hne, ↓reduceIte, add_zero]
            exact zmod2_add_one_of_ne hu_sat
        · have hv_erase : v ∈ U.erase u := Finset.mem_erase.mpr ⟨hvu, hv⟩
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            have h1' : u ≠ v := fun h => hvu h.symm
            have h2' : w ≠ v := fun h => hvw h.symm
            simp [h1', h2', hα_erase v hv_erase]
          · rw [h1, h2]
            have h1' : w ≠ v := fun h => hvw h.symm
            have h2' : u ≠ v := fun h => hvu h.symm
            simp [h1', h2', hα_erase v hv_erase]
      have hC_eval' : C.eval α' := hent α' hα'_sat
      rcases hC_eval' with ⟨ℓ, hℓC, hval⟩
      have hne_e : ℓ.1 ≠ e := fun h => hnot_mem (Finset.mem_image.mpr ⟨ℓ, hℓC, h⟩)
      simp only [α', toggleEdge, hne_e, ↓reduceIte] at hval
      exact hα_notC ⟨ℓ, hℓC, hval⟩
  calc
    (G.edgeBoundary U).card ≤ (C.image Prod.fst).card := Finset.card_le_card hsub
    _ ≤ C.card := Finset.card_image_le

/-- **Tseitin Expansion-to-Width Lower Bound**:
If `G` is connected, `2 ≤ V`, `χ` has odd total charge, and every vertex subset `U` with
`(V / 2) / 2 < U.card ≤ V / 2` has edge boundary `≥ e`, then
`e ≤ minResWidth (TseitinCNF G χ)`. -/
theorem tseitin_minResWidth_ge_expansion {V m : ℕ} (G : TseitinGraph V m) (hconn : G.IsConnected)
    (χ : Fin V → Bool) (hV : 2 ≤ V)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (e : ℕ)
    (hexp : ∀ U : Finset (Fin V), (V / 2) / 2 < U.card → U.card ≤ V / 2 →
      e ≤ (G.edgeBoundary U).card) :
    e ≤ minResWidth (TseitinCNF G χ) := by
  apply le_minResWidth_of_forall (resolution_refutation_complete _ (tseitin_unsat G χ hodd))
  intro π
  have ht : 1 ≤ V / 2 := by omega
  have hempty : V / 2 ≤ tseitinMeasure G χ ∅ :=
    le_trans (Nat.div_le_self V 2) (tseitinMeasure_empty G hconn χ hodd)
  rcases bsw_subadditive_measure_exists_mid (tseitinMeasure G χ) (V / 2) ht
      (fun C hC => tseitinMeasure_axiom G χ hC)
      (fun C₁ C₂ hsub => tseitinMeasure_weaken G χ hodd C₁ C₂ hsub)
      (fun C₁ C₂ v => tseitinMeasure_resolve G χ hodd C₁ C₂ v)
      hempty π with ⟨C, hCmem, hgt, hle⟩
  rcases tseitinMeasure_mem G χ hodd C with ⟨U, hUcard, hUent⟩
  have hbd : e ≤ (G.edgeBoundary U).card := hexp U (by omega) (by omega)
  have hCw : (G.edgeBoundary U).card ≤ C.width :=
    tseitin_boundary_le_width_of_minimal G χ hUcard hUent
  exact le_trans (le_trans hbd hCw) (le_listWidth_of_mem hCmem)

/-- Any graph whose subsets of size `1 ≤ |U| ≤ V / 2` have nonempty edge boundary is connected. -/
theorem TseitinGraph.isConnected_of_boundary_pos {V m : ℕ} (G : TseitinGraph V m)
    (hexp : ∀ U : Finset (Fin V), 1 ≤ U.card → U.card ≤ V / 2 → 1 ≤ (G.edgeBoundary U).card) :
    G.IsConnected := by
  intro u w
  classical
  let U : Finset (Fin V) := Finset.univ.filter (fun x => Relation.ReflTransGen G.Adj u x)
  have huU : u ∈ U := by
    simp [U, Relation.ReflTransGen.refl]
  have hbd_empty : G.edgeBoundary U = ∅ := by
    ext e
    simp only [TseitinGraph.edgeBoundary, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, Classical.not_not]
    have hadj : G.Adj (G.ends e).1 (G.ends e).2 := ⟨e, Or.inl rfl⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact propext ⟨fun h => Relation.ReflTransGen.tail h hadj,
      fun h => Relation.ReflTransGen.tail h (G.adj_symm hadj)⟩
  by_contra hw
  have hw_notU : w ∉ U := by
    simp [U, hw]
  have hUc_pos : 1 ≤ Uᶜ.card := Finset.card_pos.mpr ⟨w, Finset.mem_compl.mpr hw_notU⟩
  have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, huU⟩
  have hsum : U.card + Uᶜ.card = V := by
    have := Finset.card_add_card_compl U
    simp only [Fintype.card_fin] at this
    exact this
  have hbd_compl : G.edgeBoundary Uᶜ = G.edgeBoundary U := by
    ext e
    simp only [TseitinGraph.edgeBoundary, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    tauto
  by_cases hle : U.card ≤ V / 2
  · have := hexp U hU_pos hle
    rw [hbd_empty] at this
    simp at this
  · have hcle : Uᶜ.card ≤ V / 2 := by omega
    have := hexp Uᶜ hUc_pos hcle
    rw [hbd_compl, hbd_empty] at this
    simp at this

/-- **Cheeger-Expansion Width Lower Bound for Tseitin Formulas**:
If every vertex subset `U` with `U.card ≤ V / 2` satisfies `h * U.card ≤ (G.edgeBoundary U).card`
with `1 ≤ h`, then `G` is automatically connected and
`h * ((V / 2) / 2 + 1) ≤ minResWidth (TseitinCNF G χ)`. -/
theorem tseitin_minResWidth_ge_of_cheeger {V m : ℕ} (G : TseitinGraph V m) (χ : Fin V → Bool)
    (hV : 2 ≤ V) (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (h : ℕ) (hh : 1 ≤ h)
    (hcheeger : ∀ U : Finset (Fin V), U.card ≤ V / 2 → h * U.card ≤ (G.edgeBoundary U).card) :
    h * ((V / 2) / 2 + 1) ≤ minResWidth (TseitinCNF G χ) := by
  have hconn : G.IsConnected := G.isConnected_of_boundary_pos fun U hpos hle => by
    have := hcheeger U hle
    have hmul : 1 ≤ h * U.card := Nat.mul_pos hh hpos
    omega
  refine tseitin_minResWidth_ge_expansion G hconn χ hV hodd (h * ((V / 2) / 2 + 1)) ?_
  intro U hgt hle
  exact le_trans (Nat.mul_le_mul_left h hgt) (hcheeger U hle)

/-- **Exponential DAG Resolution Size Lower Bound for Tseitin Formulas on Expanding Graphs**:
Combines `tseitin_minResWidth_ge_expansion`, `tseitin_width_le_maxDeg`, and
Ben-Sasson–Wigderson Corollary 3.6 (`dagRes_size_ge_exp`). -/
theorem tseitin_dagRes_size_ge_exp {V m : ℕ} (hm : 0 < m) (G : TseitinGraph V m)
    (hconn : G.IsConnected) (χ : Fin V → Bool) (hV : 2 ≤ V)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (e : ℕ)
    (hexp : ∀ U : Finset (Fin V), (V / 2) / 2 < U.card → U.card ≤ V / 2 →
      e ≤ (G.edgeBoundary U).card)
    (π : ResProof (TseitinCNF G χ) ∅) :
    Real.exp (((e - G.maxDeg - 1 : ℕ) : ℝ) ^ 2 / (8 * m)) ≤ (π.size : ℝ) := by
  have hmin : e ≤ minResWidth (TseitinCNF G χ) :=
    tseitin_minResWidth_ge_expansion G hconn χ hV hodd e hexp
  have hw : (TseitinCNF G χ).width ≤ G.maxDeg := tseitin_width_le_maxDeg G χ
  have hdiff : e - G.maxDeg - 1 ≤ minResWidth (TseitinCNF G χ) - (TseitinCNF G χ).width - 1 := by
    omega
  have hsq : (((e - G.maxDeg - 1 : ℕ) : ℝ) ^ 2) / (8 * (m : ℝ)) ≤
      (((minResWidth (TseitinCNF G χ) - (TseitinCNF G χ).width - 1 : ℕ) : ℝ) ^ 2) /
        (8 * (m : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcast : ((e - G.maxDeg - 1 : ℕ) : ℝ) ≤
        ((minResWidth (TseitinCNF G χ) - (TseitinCNF G χ).width - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdiff
    nlinarith
  exact le_trans (Real.exp_le_exp.mpr hsq) (dagRes_size_ge_exp hm π)

/-! ## Section 5: The Pigeonhole Principle (`PHP_n^{n+1}`) and 3-CNF `EPHP_n` -/

/-- Partial injective matching of `n + 1` pigeons into `n` holes. -/
structure Matching (n : ℕ) where
  toFun : Fin (n + 1) → Option (Fin n)
  inj : ∀ i₁ i₂ j, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

/-- The set of matched pigeons in `ρ`. -/
def Matching.dom {n : ℕ} (ρ : Matching n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => (ρ.toFun i).isSome)

/-- Restrict a matching `ρ` to pigeons in `S`. -/
def Matching.restrict {n : ℕ} (ρ : Matching n) (S : Finset (Fin (n + 1))) : Matching n where
  toFun i := if i ∈ S then ρ.toFun i else none
  inj i₁ i₂ j h1 h2 := by
    by_cases hi1 : i₁ ∈ S
    · by_cases hi2 : i₂ ∈ S
      · simp only [hi1, ↓reduceIte] at h1
        simp only [hi2, ↓reduceIte] at h2
        exact ρ.inj i₁ i₂ j h1 h2
      · simp [hi2] at h2
    · simp [hi1] at h1

theorem Matching.dom_restrict {n : ℕ} (ρ : Matching n) (S : Finset (Fin (n + 1))) :
    (ρ.restrict S).dom = ρ.dom ∩ S := by
  ext i
  simp only [Matching.dom, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ S <;> simp [Matching.restrict, hi]

/-- Extend a matching `ρ` by mapping an unmatched pigeon `i` to an unoccupied hole `j`. -/
def Matching.extend {n : ℕ} (ρ : Matching n) (i : Fin (n + 1)) (j : Fin n)
    (hfree : ∀ i', ρ.toFun i' ≠ some j) : Matching n where
  toFun i' := if i' = i then some j else ρ.toFun i'
  inj i₁ i₂ j' h1 h2 := by
    by_cases hi1 : i₁ = i
    · by_cases hi2 : i₂ = i
      · exact hi1.trans hi2.symm
      · simp only [hi1, ↓reduceIte, Option.some.injEq] at h1
        simp only [hi2, ↓reduceIte] at h2
        subst h1
        exact absurd h2 (hfree i₂)
    · by_cases hi2 : i₂ = i
      · simp only [hi1, ↓reduceIte] at h1
        simp only [hi2, ↓reduceIte, Option.some.injEq] at h2
        subst h2
        exact absurd h1 (hfree i₁)
      · simp only [hi1, ↓reduceIte] at h1
        simp only [hi2, ↓reduceIte] at h2
        exact ρ.inj i₁ i₂ j' h1 h2

theorem Matching.dom_extend {n : ℕ} (ρ : Matching n) (i : Fin (n + 1)) (j : Fin n)
    (hfree : ∀ i', ρ.toFun i' ≠ some j) :
    (ρ.extend i j hfree).dom = insert i ρ.dom := by
  ext i'
  simp only [Matching.dom, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i' = i <;> simp [Matching.extend, h]

theorem Matching.exists_free_hole {n : ℕ} (ρ : Matching n) (hcard : ρ.dom.card < n) :
    ∃ j : Fin n, ∀ i' : Fin (n + 1), ρ.toFun i' ≠ some j := by
  let used : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i, ρ.toFun i = some j)
  have hused_le : used.card ≤ ρ.dom.card := by
    have hmap : used ⊆ ρ.dom.biUnion (fun i =>
        match ρ.toFun i with | none => ∅ | some j => {j}) := by
      intro j hj
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨i, hi⟩
      rw [Finset.mem_biUnion]
      refine ⟨i, ?_, ?_⟩
      · simp [Matching.dom, hi]
      · simp [hi]
    calc
      used.card ≤ (ρ.dom.biUnion (fun i =>
          match ρ.toFun i with | none => ∅ | some j => {j})).card := Finset.card_le_card hmap
      _ ≤ ∑ i ∈ ρ.dom, (match ρ.toFun i with | none => (∅ : Finset (Fin n)) | some j => {j}).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ ρ.dom, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases ρ.toFun i <;> simp
      _ = ρ.dom.card := by simp
  have hlt : used.card < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨j, hj⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, used, Finset.mem_filter, not_exists] at hj
  exact ⟨j, hj⟩

theorem Matching.exists_of_card_le {n : ℕ} (U : Finset (Fin (n + 1))) (hU : U.card ≤ n) :
    ∃ ρ : Matching n, U ⊆ ρ.dom := by
  have hequiv : U ≃ Fin U.card := U.equivFin
  let f : U → Fin n := fun x => Fin.castLE hU (hequiv x)
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : (f a).val = (f b).val := congrArg Fin.val hab
    exact hequiv.injective (Fin.ext hval)
  let ρ : Matching n :=
    { toFun := fun i => if h : i ∈ U then some (f ⟨i, h⟩) else none
      inj := fun i₁ i₂ j h1 h2 => by
        by_cases hi1 : i₁ ∈ U
        · by_cases hi2 : i₂ ∈ U
          · simp only [hi1, ↓reduceDIte, Option.some.injEq] at h1
            simp only [hi2, ↓reduceDIte, Option.some.injEq] at h2
            have heq := hfinj (h1.trans h2.symm)
            exact congrArg Subtype.val heq
          · simp [hi2] at h2
        · simp [hi1] at h1 }
  refine ⟨ρ, fun i hi => ?_⟩
  simp [Matching.dom, ρ, hi]

/-! ### Standard Pigeonhole Principle `phpCNF n` -/

/-- Variable encoding `x_{i, j}` ("pigeon `i` is in hole `j`") in `Fin ((n + 1) * n)`. -/
def phpVar (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : Fin ((n + 1) * n) :=
  finProdFinEquiv (i, j)

/-- Pigeon axiom for pigeon `i`: pigeon `i` must occupy at least one hole `j`. -/
def pigeonClause (n : ℕ) (i : Fin (n + 1)) : Clause ((n + 1) * n) :=
  Finset.univ.image (fun j : Fin n => (phpVar n i j, true))

/-- Hole axiom forbidding distinct pigeons `i₁, i₂` from both occupying hole `j`. -/
def holeClause (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) : Clause ((n + 1) * n) :=
  {(phpVar n i₁ j, false), (phpVar n i₂ j, false)}

/-- The set of all pigeon axioms of `PHP_n^{n+1}`. -/
def phpPigeonClauses (n : ℕ) : CNF ((n + 1) * n) :=
  Finset.univ.image (pigeonClause n)

/-- The set of all hole axioms of `PHP_n^{n+1}`. -/
def phpHoleClauses (n : ℕ) : CNF ((n + 1) * n) :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Fin n)).filter
    (fun t => t.1 ≠ t.2.1)).image (fun t => holeClause n t.1 t.2.1 t.2.2)

/-- The Pigeonhole Principle CNF formula `PHP_n^{n+1}`. -/
def phpCNF (n : ℕ) : CNF ((n + 1) * n) :=
  phpPigeonClauses n ∪ phpHoleClauses n

theorem pigeonClause_width (n : ℕ) (i : Fin (n + 1)) :
    (pigeonClause n i).width = n := by
  unfold pigeonClause Clause.width
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have h1 : finProdFinEquiv (i, j₁) = finProdFinEquiv (i, j₂) := congrArg Prod.fst h
    exact congrArg Prod.snd (finProdFinEquiv.injective h1)

/-- **Unsatisfiability of `PHP_n^{n+1}`**. -/
theorem php_unsat (n : ℕ) : (phpCNF n).IsUnsat := by
  intro α hα
  have hpig : ∀ i : Fin (n + 1), ∃ j : Fin n, α (phpVar n i j) = true := by
    intro i
    have hmem : pigeonClause n i ∈ phpCNF n :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rcases hα _ hmem with ⟨ℓ, hℓ, hval⟩
    simp only [pigeonClause, Finset.mem_image, Finset.mem_univ, true_and] at hℓ
    rcases hℓ with ⟨j, rfl⟩
    exact ⟨j, hval⟩
  let f : Fin (n + 1) → Fin n := fun i => Classical.choose (hpig i)
  have hf : ∀ i, α (phpVar n i (f i)) = true := fun i => Classical.choose_spec (hpig i)
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have hmem : holeClause n i₁ i₂ (f i₁) ∈ phpCNF n := by
      apply Finset.mem_union_right
      simp only [phpHoleClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(i₁, i₂, f i₁), hne, rfl⟩
    rcases hα _ hmem with ⟨ℓ, hℓ, hval⟩
    simp only [holeClause, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl
    · have := hf i₁; simp_all
    · have := hf i₂; rw [← heq] at this; simp_all
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **Exact Width Lower Bound for `PHP_n^{n+1}`**: every Resolution refutation of `phpCNF n`
must use at least one pigeon axiom of width `n`, hence `n ≤ minResWidth (phpCNF n)` (and in
particular `n / 2 ≤ minResWidth (phpCNF n)`). -/
theorem php_minResWidth_ge (n : ℕ) : n ≤ minResWidth (phpCNF n) := by
  apply le_minResWidth_of_forall (resolution_refutation_complete _ (php_unsat n))
  intro π
  by_contra hlt
  push Not at hlt
  have hno_pigeon : ∀ C ∈ π.lines, C ∉ phpPigeonClauses n := by
    intro C hC hCp
    simp only [phpPigeonClauses, Finset.mem_image, Finset.mem_univ, true_and] at hCp
    rcases hCp with ⟨i, rfl⟩
    have hw : (pigeonClause n i).width ≤ π.proofWidth := le_listWidth_of_mem hC
    rw [pigeonClause_width] at hw
    omega
  have hvalid_holes : ValidLines (phpHoleClauses n) π.lines := by
    intro i hi
    have hstep := π.valid i hi
    rcases hstep with hAx | hW | hR
    · rcases Finset.mem_union.mp hAx with hp | hh
      · exact absurd hp (hno_pigeon _ (List.getElem_mem hi))
      · exact Or.inl hh
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hR)
  have hholes_sat : (phpHoleClauses n).eval (fun _ => false) := by
    intro C hC
    simp only [phpHoleClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨⟨i₁, i₂, j⟩, _, rfl⟩
    exact ⟨(phpVar n i₁ j, false), by simp [holeClause], rfl⟩
  exact Clause.eval_empty (fun _ => false)
    (validLines_sound hvalid_holes hholes_sat ∅ π.mem_last)

theorem php_minResWidth_ge_half (n : ℕ) : n / 2 ≤ minResWidth (phpCNF n) :=
  le_trans (Nat.div_le_self n 2) (php_minResWidth_ge n)

/-! ### Bounded-Width 3-CNF Pigeonhole Principle `ephpCNF n` & Exponential Tree-Like Lower Bound -/

/-- Primary variable `x_{i, j}` in `ephpCNF n` over `Fin ((n + 1) * (2 * n))`. -/
def ephpX (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : Fin ((n + 1) * (2 * n)) :=
  finProdFinEquiv (i, ⟨j.val, by omega⟩)

/-- Auxiliary prefix-OR variable `y_{i, j}` ("pigeon `i` went to some hole `≤ j`") in `ephpCNF n`. -/
def ephpY (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : Fin ((n + 1) * (2 * n)) :=
  finProdFinEquiv (i, ⟨n + j.val, by omega⟩)

/-- The 3-CNF clauses encoding pigeon `i`'s axiom in `ephpCNF n` (for `n ≥ 1`). -/
def ephpPigeonClausesFor (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) : CNF ((n + 1) * (2 * n)) :=
  let c0 : Clause ((n + 1) * (2 * n)) :=
    {(ephpY n i ⟨0, hn⟩, false), (ephpX n i ⟨0, hn⟩, true)}
  let cLast : Clause ((n + 1) * (2 * n)) :=
    {(ephpY n i ⟨n - 1, by omega⟩, true)}
  let cSteps : CNF ((n + 1) * (2 * n)) :=
    ((Finset.univ : Finset (Fin n)).filter (fun j => j.val + 1 < n)).image (fun j =>
      if h : j.val + 1 < n then
        {(ephpY n i ⟨j.val + 1, h⟩, false), (ephpY n i j, true), (ephpX n i ⟨j.val + 1, h⟩, true)}
      else ∅)
  insert c0 (insert cLast cSteps)

/-- The hole axioms of `ephpCNF n`. -/
def ephpHoleClauses (n : ℕ) : CNF ((n + 1) * (2 * n)) :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Fin n)).filter
    (fun t => t.1 ≠ t.2.1)).image (fun t =>
      {(ephpX n t.1 t.2.2, false), (ephpX n t.2.1 t.2.2, false)})

/-- The 3-CNF Extended Pigeonhole Principle `ephpCNF n` (width `≤ 3` for all `n`). -/
def ephpCNF (n : ℕ) : CNF ((n + 1) * (2 * n)) :=
  if hn : 0 < n then
    (Finset.univ.biUnion (ephpPigeonClausesFor n hn)) ∪ ephpHoleClauses n
  else
    {∅}

/-- Every clause of `ephpCNF n` has width at most `3`. -/
theorem ephp_width_le_three (n : ℕ) : (ephpCNF n).width ≤ 3 := by
  unfold ephpCNF
  split_ifs with hn
  · rw [CNF.width_le_iff]
    intro C hC
    rcases Finset.mem_union.mp hC with hp | hh
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ephpPigeonClausesFor,
        Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
      rcases hp with ⟨i, rfl | rfl | ⟨j, hj, rfl⟩⟩
      · calc Clause.width {(ephpY n i ⟨0, hn⟩, false), (ephpX n i ⟨0, hn⟩, true)}
            ≤ 2 := by
              unfold Clause.width
              exact le_trans (Finset.card_insert_le _ _) (by simp)
          _ ≤ 3 := by omega
      · simp [Clause.width]
      · simp only [hj, ↓reduceDIte]
        unfold Clause.width
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    · simp only [ephpHoleClauses, Finset.mem_image] at hh
      rcases hh with ⟨t, _, rfl⟩
      unfold Clause.width
      exact le_trans (Finset.card_insert_le _ _) (by simp)
  · rw [CNF.width_le_iff]
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    simp [Clause.width]

/-- **Unsatisfiability of 3-CNF `ephpCNF n`**. -/
theorem ephp_unsat (n : ℕ) : (ephpCNF n).IsUnsat := by
  unfold ephpCNF
  split_ifs with hn
  · intro α hα
    have hpig : ∀ i : Fin (n + 1), ∃ j : Fin n, α (ephpX n i j) = true := by
      intro i
      by_contra hno
      push Not at hno
      have hfalse_x : ∀ j : Fin n, α (ephpX n i j) = false := fun j =>
        Bool.eq_false_iff.mpr (hno j)
      have hfalse_y : ∀ k : ℕ, (hk : k < n) → α (ephpY n i ⟨k, hk⟩) = false := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hmem : ({(ephpY n i ⟨0, hn⟩, false), (ephpX n i ⟨0, hn⟩, true)} :
              Clause ((n + 1) * (2 * n))) ∈
              (Finset.univ.biUnion (ephpPigeonClausesFor n hn)) ∪ ephpHoleClauses n := by
            apply Finset.mem_union_left
            rw [Finset.mem_biUnion]
            exact ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩
          rcases hα _ hmem with ⟨ℓ, hℓ, hval⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
          rcases hℓ with rfl | rfl
          · exact hval
          · rw [hfalse_x] at hval; simp at hval
        | succ k ih =>
          intro hk
          have hk' : k < n := by omega
          have hprev := ih hk'
          have hmem : ({(ephpY n i ⟨k + 1, hk⟩, false), (ephpY n i ⟨k, hk'⟩, true),
              (ephpX n i ⟨k + 1, hk⟩, true)} : Clause ((n + 1) * (2 * n))) ∈
              (Finset.univ.biUnion (ephpPigeonClausesFor n hn)) ∪ ephpHoleClauses n := by
            apply Finset.mem_union_left
            rw [Finset.mem_biUnion]
            refine ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)⟩
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨k, hk'⟩, hk, by simp [hk]⟩
          rcases hα _ hmem with ⟨ℓ, hℓ, hval⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
          rcases hℓ with rfl | rfl | rfl
          · exact hval
          · rw [hprev] at hval; simp at hval
          · rw [hfalse_x] at hval; simp at hval
      have hlast_mem : ({(ephpY n i ⟨n - 1, by omega⟩, true)} : Clause ((n + 1) * (2 * n))) ∈
          (Finset.univ.biUnion (ephpPigeonClausesFor n hn)) ∪ ephpHoleClauses n := by
        apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      rcases hα _ hlast_mem with ⟨ℓ, hℓ, hval⟩
      simp only [Finset.mem_singleton] at hℓ
      subst hℓ
      have := hfalse_y (n - 1) (by omega)
      simp_all
    let f : Fin (n + 1) → Fin n := fun i => Classical.choose (hpig i)
    have hf : ∀ i, α (ephpX n i (f i)) = true := fun i => Classical.choose_spec (hpig i)
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have hmem : ({(ephpX n i₁ (f i₁), false), (ephpX n i₂ (f i₁), false)} :
          Clause ((n + 1) * (2 * n))) ∈
          (Finset.univ.biUnion (ephpPigeonClausesFor n hn)) ∪ ephpHoleClauses n := by
        apply Finset.mem_union_right
        simp only [ephpHoleClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(i₁, i₂, f i₁), hne, rfl⟩
      rcases hα _ hmem with ⟨ℓ, hℓ, hval⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl
      · have := hf i₁; simp_all
      · have := hf i₂; rw [← heq] at this; simp_all
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  · intro α hα
    exact Clause.eval_empty α (hα ∅ (Finset.mem_singleton_self ∅))

/-- The total Boolean assignment induced by a partial matching `ρ` for `ephpCNF n`. -/
def ephpAssign (n : ℕ) (ρ : Matching n) : Fin ((n + 1) * (2 * n)) → Bool := fun v =>
  let p := finProdFinEquiv.symm v
  if hk : p.2.val < n then
    decide (ρ.toFun p.1 = some ⟨p.2.val, hk⟩)
  else
    decide (∃ j : Fin n, j.val ≤ p.2.val - n ∧ ρ.toFun p.1 = some j)

theorem ephpAssign_X (n : ℕ) (ρ : Matching n) (i : Fin (n + 1)) (j : Fin n) :
    ephpAssign n ρ (ephpX n i j) = decide (ρ.toFun i = some j) := by
  simp only [ephpAssign, ephpX, Equiv.symm_apply_apply]
  simp [j.isLt]

theorem ephpAssign_Y (n : ℕ) (ρ : Matching n) (i : Fin (n + 1)) (j : Fin n) :
    ephpAssign n ρ (ephpY n i j) =
      decide (∃ j' : Fin n, j'.val ≤ j.val ∧ ρ.toFun i = some j') := by
  simp only [ephpAssign, ephpY, Equiv.symm_apply_apply]
  have hnot : ¬ (n + j.val < n) := by omega
  simp [hnot]

/-- The set of pigeons mentioned by any literal in clause `C` of `ephpCNF n`. -/
def ephpClausePigeons {n : ℕ} (C : Clause ((n + 1) * (2 * n))) : Finset (Fin (n + 1)) :=
  C.image (fun ℓ => (finProdFinEquiv.symm ℓ.1).1)

theorem ephpClausePigeons_card_le {n : ℕ} (C : Clause ((n + 1) * (2 * n))) :
    (ephpClausePigeons C).card ≤ C.width :=
  Finset.card_image_le

theorem ephpAssign_eval_congr {n : ℕ} {ρ₁ ρ₂ : Matching n} {C : Clause ((n + 1) * (2 * n))}
    (hagree : ∀ i ∈ ephpClausePigeons C, ρ₁.toFun i = ρ₂.toFun i) :
    C.eval (ephpAssign n ρ₁) ↔ C.eval (ephpAssign n ρ₂) := by
  have hlit : ∀ ℓ ∈ C, ephpAssign n ρ₁ ℓ.1 = ephpAssign n ρ₂ ℓ.1 := by
    intro ℓ hℓ
    have hi : (finProdFinEquiv.symm ℓ.1).1 ∈ ephpClausePigeons C :=
      Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩
    simp only [ephpAssign, hagree _ hi]
  constructor
  · rintro ⟨ℓ, hℓ, hval⟩
    exact ⟨ℓ, hℓ, (hlit ℓ hℓ).symm.trans hval⟩
  · rintro ⟨ℓ, hℓ, hval⟩
    exact ⟨ℓ, hℓ, (hlit ℓ hℓ).trans hval⟩

/-- Matching-semantic entailment for `ephpCNF n`: every matching whose domain contains `U`
satisfies `C`. -/
def EphpMatchEntails (n : ℕ) (U : Finset (Fin (n + 1))) (C : Clause ((n + 1) * (2 * n))) : Prop :=
  ∀ ρ : Matching n, U ⊆ ρ.dom → C.eval (ephpAssign n ρ)

/-- Subadditive measure `μ(C)` for `ephpCNF n`: minimum number of matched pigeons needed to
force clause `C`. -/
noncomputable def ephpMeasure (n : ℕ) (C : Clause ((n + 1) * (2 * n))) : ℕ :=
  sInf { k : ℕ | ∃ U : Finset (Fin (n + 1)), U.card = k ∧ EphpMatchEntails n U C }

theorem ephpMeasure_mem (n : ℕ) (C : Clause ((n + 1) * (2 * n))) :
    ∃ U : Finset (Fin (n + 1)), U.card = ephpMeasure n C ∧ EphpMatchEntails n U C := by
  have hne : { k : ℕ | ∃ U : Finset (Fin (n + 1)), U.card = k ∧ EphpMatchEntails n U C }.Nonempty := by
    refine ⟨n + 1, Finset.univ, by simp, fun ρ hsub => ?_⟩
    have hcard : n + 1 ≤ ρ.dom.card := by
      have := Finset.card_le_card hsub
      simpa using this
    exfalso
    have hle : ρ.dom.card ≤ n := by
      let f : ρ.dom → Fin n := fun i =>
        Option.get (ρ.toFun i.1) (by
          have hi := i.2
          simp only [Matching.dom, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi)
      have hinj : Function.Injective f := by
        intro a b hab
        have ha : ρ.toFun a.1 = some (f a) := (Option.some_get _).symm
        have hb : ρ.toFun b.1 = some (f b) := (Option.some_get _).symm
        rw [hab] at ha
        exact Subtype.ext (ρ.inj a.1 b.1 (f b) ha hb)
      have := Fintype.card_le_of_injective f hinj
      simpa using this
    omega
  exact Nat.sInf_mem hne

theorem ephpMeasure_le (n : ℕ) {U : Finset (Fin (n + 1))} {C : Clause ((n + 1) * (2 * n))}
    (h : EphpMatchEntails n U C) : ephpMeasure n C ≤ U.card :=
  Nat.sInf_le ⟨U, rfl, h⟩

theorem ephpMeasure_axiom (n : ℕ) (hn : 0 < n) {C : Clause ((n + 1) * (2 * n))}
    (hC : C ∈ ephpCNF n) : ephpMeasure n C ≤ 1 := by
  simp only [ephpCNF, hn, ↓reduceDIte, Finset.mem_union] at hC
  rcases hC with hp | hh
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ephpPigeonClausesFor,
      Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with ⟨i, rfl | rfl | ⟨j, hj, rfl⟩⟩
    · have hent : EphpMatchEntails n {i} {(ephpY n i ⟨0, hn⟩, false), (ephpX n i ⟨0, hn⟩, true)} := by
        intro ρ _
        by_cases hx : ρ.toFun i = some ⟨0, hn⟩
        · refine ⟨(ephpX n i ⟨0, hn⟩, true), by simp, ?_⟩
          rw [ephpAssign_X]; simp [hx]
        · refine ⟨(ephpY n i ⟨0, hn⟩, false), by simp, ?_⟩
          rw [ephpAssign_Y]
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j' hj' hEq
          have hj0 : j' = ⟨0, hn⟩ := Fin.ext (Nat.le_zero.mp hj')
          exact hx (hj0 ▸ hEq)
      simpa using ephpMeasure_le n hent
    · have hent : EphpMatchEntails n {i} {(ephpY n i ⟨n - 1, by omega⟩, true)} := by
        intro ρ hsub
        have hi : i ∈ ρ.dom := hsub (Finset.mem_singleton_self i)
        simp only [Matching.dom, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_exists] at hi
        rcases hi with ⟨j, hj⟩
        refine ⟨(ephpY n i ⟨n - 1, by omega⟩, true), by simp, ?_⟩
        rw [ephpAssign_Y]
        exact decide_eq_true ⟨j, by show j.val ≤ n - 1; omega, hj⟩
      simpa using ephpMeasure_le n hent
    · simp only [hj, ↓reduceDIte]
      have hent : EphpMatchEntails n {i}
          {(ephpY n i ⟨j.val + 1, hj⟩, false), (ephpY n i j, true),
            (ephpX n i ⟨j.val + 1, hj⟩, true)} := by
        intro ρ _
        by_cases hy : ∃ j' : Fin n, j'.val ≤ j.val + 1 ∧ ρ.toFun i = some j'
        · rcases hy with ⟨j', hj'le, hEq⟩
          by_cases hcase : j'.val ≤ j.val
          · refine ⟨(ephpY n i j, true), by simp, ?_⟩
            rw [ephpAssign_Y]
            exact decide_eq_true ⟨j', hcase, hEq⟩
          · have hjeq : j' = ⟨j.val + 1, hj⟩ := Fin.ext (by show j'.val = j.val + 1; omega)
            refine ⟨(ephpX n i ⟨j.val + 1, hj⟩, true), by simp, ?_⟩
            rw [ephpAssign_X]
            exact decide_eq_true (hjeq ▸ hEq)
        · refine ⟨(ephpY n i ⟨j.val + 1, hj⟩, false), by simp, ?_⟩
          rw [ephpAssign_Y]
          exact decide_eq_false hy
      simpa using ephpMeasure_le n hent
  · simp only [ephpHoleClauses, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨⟨i₁, i₂, j⟩, hne, rfl⟩
    dsimp only
    have hent : EphpMatchEntails n ∅ {(ephpX n i₁ j, false), (ephpX n i₂ j, false)} := by
      intro ρ _
      by_cases h1 : ρ.toFun i₁ = some j
      · have h2 : ρ.toFun i₂ ≠ some j := fun h2 => hne (ρ.inj i₁ i₂ j h1 h2)
        refine ⟨(ephpX n i₂ j, false), by simp, ?_⟩
        rw [ephpAssign_X]
        exact decide_eq_false h2
      · refine ⟨(ephpX n i₁ j, false), by simp, ?_⟩
        rw [ephpAssign_X]
        exact decide_eq_false h1
    have h0 : ephpMeasure n {(ephpX n i₁ j, false), (ephpX n i₂ j, false)} ≤ 0 := by
      simpa using ephpMeasure_le n hent
    exact Nat.le_succ_of_le h0

theorem ephpMeasure_weaken (n : ℕ) (C₁ C₂ : Clause ((n + 1) * (2 * n))) (hsub : C₁ ⊆ C₂) :
    ephpMeasure n C₂ ≤ ephpMeasure n C₁ := by
  rcases ephpMeasure_mem n C₁ with ⟨U, hUcard, hUent⟩
  rw [← hUcard]
  exact ephpMeasure_le n (fun ρ hρ => Clause.eval_mono hsub (hUent ρ hρ))

theorem ephpMeasure_resolve (n : ℕ) (C₁ C₂ : Clause ((n + 1) * (2 * n)))
    (v : Fin ((n + 1) * (2 * n))) :
    ephpMeasure n (resolvent C₁ C₂ v) ≤ ephpMeasure n C₁ + ephpMeasure n C₂ := by
  rcases ephpMeasure_mem n C₁ with ⟨U₁, h1card, h1ent⟩
  rcases ephpMeasure_mem n C₂ with ⟨U₂, h2card, h2ent⟩
  have hent : EphpMatchEntails n (U₁ ∪ U₂) (resolvent C₁ C₂ v) := by
    intro ρ hsub
    exact resolvent_sound
      (h1ent ρ (Finset.Subset.trans Finset.subset_union_left hsub))
      (h2ent ρ (Finset.Subset.trans Finset.subset_union_right hsub))
  calc
    ephpMeasure n (resolvent C₁ C₂ v) ≤ (U₁ ∪ U₂).card := ephpMeasure_le n hent
    _ ≤ U₁.card + U₂.card := Finset.card_union_le U₁ U₂
    _ = ephpMeasure n C₁ + ephpMeasure n C₂ := by rw [h1card, h2card]

theorem ephpMeasure_empty (n : ℕ) : n + 1 ≤ ephpMeasure n ∅ := by
  rcases ephpMeasure_mem n ∅ with ⟨U, hUcard, hUent⟩
  rw [← hUcard]
  by_contra hlt
  push Not at hlt
  rcases Matching.exists_of_card_le U (by omega) with ⟨ρ, hρ⟩
  exact Clause.eval_empty (ephpAssign n ρ) (hUent ρ hρ)

/-- **Pigeon-Width Lemma for `ephpCNF n`**:
If `U` is a minimal-cardinality set of pigeons forcing clause `C`, then
`min U.card (n + 1 - U.card) ≤ C.width`. -/
theorem ephp_min_le_width_of_minimal (n : ℕ) {C : Clause ((n + 1) * (2 * n))}
    {U : Finset (Fin (n + 1))} (hmin : U.card = ephpMeasure n C) (hent : EphpMatchEntails n U C) :
    min U.card (n + 1 - U.card) ≤ C.width := by
  by_cases hall : ∀ i ∈ U, i ∈ ephpClausePigeons C
  · have hsub : U ⊆ ephpClausePigeons C := hall
    exact le_trans (min_le_left _ _)
      (le_trans (Finset.card_le_card hsub) (ephpClausePigeons_card_le C))
  · push Not at hall
    rcases hall with ⟨i, hiU, hi_notC⟩
    have hlt_card : (U.erase i).card < ephpMeasure n C := by
      rw [← hmin, Finset.card_erase_of_mem hiU]
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨i, hiU⟩
      omega
    have hnot_ent : ¬ EphpMatchEntails n (U.erase i) C := by
      intro hent'
      have := ephpMeasure_le n hent'
      omega
    unfold EphpMatchEntails at hnot_ent
    push Not at hnot_ent
    rcases hnot_ent with ⟨ρ, hρ_sub, hρ_notC⟩
    let S := U.erase i ∪ ephpClausePigeons C
    let ρ' := ρ.restrict S
    have hρ'_sub : U.erase i ⊆ ρ'.dom := by
      rw [Matching.dom_restrict]
      exact Finset.subset_inter hρ_sub Finset.subset_union_left
    have hρ'_notC : ¬ C.eval (ephpAssign n ρ') := by
      intro hsat
      apply hρ_notC
      refine (ephpAssign_eval_congr ?_).mp hsat
      intro i' hi'
      have hi'S : i' ∈ S := Finset.mem_union_right _ hi'
      simp [ρ', Matching.restrict, hi'S]
    have hScard_ge : n ≤ S.card := by
      by_contra hlt_n
      push Not at hlt_n
      have hdom_lt : ρ'.dom.card < n := by
        rw [Matching.dom_restrict]
        exact lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) hlt_n
      rcases ρ'.exists_free_hole hdom_lt with ⟨j, hjfree⟩
      let ρ'' := ρ'.extend i j hjfree
      have hU_sub'' : U ⊆ ρ''.dom := by
        rw [Matching.dom_extend]
        intro i' hi'
        by_cases heq : i' = i
        · subst heq; exact Finset.mem_insert_self i' _
        · exact Finset.mem_insert_of_mem (hρ'_sub (Finset.mem_erase.mpr ⟨heq, hi'⟩))
      have hsat'' : C.eval (ephpAssign n ρ'') := hent ρ'' hU_sub''
      apply hρ'_notC
      refine (ephpAssign_eval_congr ?_).mp hsat''
      intro i' hi'
      have hne : i' ≠ i := fun h => hi_notC (h ▸ hi')
      simp [ρ'', Matching.extend, hne]
    have hS_le : S.card ≤ (U.erase i).card + (ephpClausePigeons C).card :=
      Finset.card_union_le _ _
    have herase : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hiU
    have hpig_le : (ephpClausePigeons C).card ≤ C.width := ephpClausePigeons_card_le C
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i, hiU⟩
    have hbound : n + 1 - U.card ≤ C.width := by omega
    exact le_trans (min_le_right _ _) hbound

/-- **Non-Trivial Resolution Width Lower Bound for 3-CNF `ephpCNF n`**:
Even though every axiom of `ephpCNF n` has width `≤ 3`, every Resolution refutation requires
width at least `n / 3`. -/
theorem ephp_minResWidth_ge (n : ℕ) : n / 3 ≤ minResWidth (ephpCNF n) := by
  by_cases hn3 : n < 3
  · have : n / 3 = 0 := Nat.div_eq_of_lt hn3
    rw [this]
    exact Nat.zero_le _
  · have hn : 0 < n := by omega
    apply le_minResWidth_of_forall (resolution_refutation_complete _ (ephp_unsat n))
    intro π
    let t := 2 * (n / 3)
    have ht : 1 ≤ t := by omega
    have hempty : t ≤ ephpMeasure n ∅ := le_trans (by omega) (ephpMeasure_empty n)
    rcases bsw_subadditive_measure_exists_mid (ephpMeasure n) t ht
        (fun C hC => ephpMeasure_axiom n hn hC)
        (fun C₁ C₂ hsub => ephpMeasure_weaken n C₁ C₂ hsub)
        (fun C₁ C₂ v => ephpMeasure_resolve n C₁ C₂ v)
        hempty π with ⟨C, hCmem, hgt, hle⟩
    rcases ephpMeasure_mem n C with ⟨U, hUcard, hUent⟩
    have hmin_le : min U.card (n + 1 - U.card) ≤ C.width :=
      ephp_min_le_width_of_minimal n hUcard hUent
    have h1 : n / 3 ≤ U.card := by omega
    have h2 : n / 3 ≤ n + 1 - U.card := by omega
    exact le_trans (le_trans (le_min h1 h2) hmin_le) (le_listWidth_of_mem hCmem)

/-- **Unconditional Exponential Tree-Like Resolution Lower Bound for 3-CNF `EPHP_n`**:
Every tree-like Resolution refutation `π` of `ephpCNF n` has size at least `2 ^ (n / 3 - 3)`. -/
theorem ephp_treeRes_size_ge_exp (n : ℕ) (π : TreeResProof (ephpCNF n) ∅) :
    2 ^ (n / 3 - 3) ≤ π.treeSize := by
  have h1 : n / 3 ≤ minResWidth (ephpCNF n) := ephp_minResWidth_ge n
  have h2 : (ephpCNF n).width ≤ 3 := ephp_width_le_three n
  have hexp : n / 3 - 3 ≤ minResWidth (ephpCNF n) - (ephpCNF n).width := by omega
  exact le_trans (Nat.pow_le_pow_right (by omega) hexp) (treeRes_size_ge_two_pow_width_gap π)

/-! ## Section 6: Abstract Cook–Reckhow (1979) Proof-System Equivalence -/

/-- A decision language over bitstrings `List Bool`. -/
abbrev BitLanguage := List Bool → Prop

/-- A verifier class `PVerif` is closed under polynomial length guards if prefixing a verifier
with a polynomial bound check `w.length ≤ c * (x.length + 1) ^ k` remains in `PVerif`. -/
def ClosedUnderLengthGuard (PVerif : (List Bool → List Bool → Bool) → Prop) : Prop :=
  ∀ (V : List Bool → List Bool → Bool) (c k : ℕ), PVerif V →
    PVerif (fun x w => decide (w.length ≤ c * (x.length + 1) ^ k) && V x w)

/-- A language `L` is in `NP` relative to a class `PVerif` of polynomial-time verifiers if
membership is witnessed by polynomially bounded certificates accepted by some `V ∈ PVerif`. -/
def InNP (PVerif : (List Bool → List Bool → Bool) → Prop) (L : BitLanguage) : Prop :=
  ∃ (V : List Bool → List Bool → Bool) (c k : ℕ), PVerif V ∧
    ∀ x : List Bool, L x ↔ ∃ w : List Bool, w.length ≤ c * (x.length + 1) ^ k ∧ V x w = true

/-- A language `L` is in `coNP` relative to `PVerif` if its complement is in `NP`. -/
def InCoNP (PVerif : (List Bool → List Bool → Bool) → Prop) (L : BitLanguage) : Prop :=
  InNP PVerif (fun x => ¬ L x)

/-- An abstract Cook–Reckhow propositional proof system for language `L` over verifier class
`PVerif`: a sound and complete verifier `verif ∈ PVerif`. -/
structure AbstractProofSystem (PVerif : (List Bool → List Bool → Bool) → Prop)
    (L : BitLanguage) where
  verif : List Bool → List Bool → Bool
  verif_poly : PVerif verif
  sound : ∀ x w : List Bool, verif x w = true → L x
  complete : ∀ x : List Bool, L x → ∃ w : List Bool, verif x w = true

/-- A proof system is polynomially bounded if every `x ∈ L` has a proof of polynomial length. -/
def AbstractProofSystem.IsPolynomiallyBounded
    {PVerif : (List Bool → List Bool → Bool) → Prop} {L : BitLanguage}
    (S : AbstractProofSystem PVerif L) : Prop :=
  ∃ c k : ℕ, ∀ x : List Bool, L x →
    ∃ w : List Bool, w.length ≤ c * (x.length + 1) ^ k ∧ S.verif x w = true

/-- **Cook–Reckhow Characterization for a Single Language**:
Under polynomial length-guard closure of `PVerif`, a language `L` has a polynomially bounded
proof system iff `L ∈ NP`. -/
theorem exists_polyBounded_proofSystem_iff_inNP
    (PVerif : (List Bool → List Bool → Bool) → Prop)
    (hguard : ClosedUnderLengthGuard PVerif) (L : BitLanguage) :
    (∃ S : AbstractProofSystem PVerif L, S.IsPolynomiallyBounded) ↔ InNP PVerif L := by
  constructor
  · rintro ⟨S, c, k, hpoly⟩
    refine ⟨S.verif, c, k, S.verif_poly, fun x => ⟨hpoly x, ?_⟩⟩
    rintro ⟨w, _, hacc⟩
    exact S.sound x w hacc
  · rintro ⟨V, c, k, hVpoly, hspec⟩
    let V' : List Bool → List Bool → Bool :=
      fun x w => decide (w.length ≤ c * (x.length + 1) ^ k) && V x w
    have hV'poly : PVerif V' := hguard V c k hVpoly
    have hsound : ∀ x w : List Bool, V' x w = true → L x := by
      intro x w hacc
      simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact (hspec x).mpr ⟨w, hacc.1, hacc.2⟩
    have hpoly : ∀ x : List Bool, L x →
        ∃ w : List Bool, w.length ≤ c * (x.length + 1) ^ k ∧ V' x w = true := by
      intro x hx
      rcases (hspec x).mp hx with ⟨w, hlen, hacc⟩
      exact ⟨w, hlen, by simp [V', hlen, hacc]⟩
    have hcomplete : ∀ x : List Bool, L x → ∃ w : List Bool, V' x w = true := by
      intro x hx
      rcases hpoly x hx with ⟨w, _, hacc⟩
      exact ⟨w, hacc⟩
    exact ⟨⟨V', hV'poly, hsound, hcomplete⟩, c, k, hpoly⟩

/-- **Abstract Cook–Reckhow (1979) Equivalence Theorem**:
For any `coNP`-complete language `L_coNP` (such as `TAUT` or `UNSAT`), there exists a
polynomially bounded proof system for `L_coNP` if and only if `coNP = NP`. -/
theorem exists_polyBounded_iff_coNP_eq_NP
    (PVerif : (List Bool → List Bool → Bool) → Prop)
    (hguard : ClosedUnderLengthGuard PVerif)
    (L_coNP : BitLanguage)
    (h_in_coNP : InCoNP PVerif L_coNP)
    (h_coNP_hard : InNP PVerif L_coNP → ∀ L : BitLanguage, InCoNP PVerif L → InNP PVerif L) :
    (∃ S : AbstractProofSystem PVerif L_coNP, S.IsPolynomiallyBounded) ↔
      (∀ L : BitLanguage, InCoNP PVerif L ↔ InNP PVerif L) := by
  rw [exists_polyBounded_proofSystem_iff_inNP PVerif hguard L_coNP]
  constructor
  · intro hNP L
    have hco_sub_np : ∀ M : BitLanguage, InCoNP PVerif M → InNP PVerif M := h_coNP_hard hNP
    constructor
    · exact hco_sub_np L
    · intro hL
      have hco_not : InCoNP PVerif (fun x => ¬ L x) := by
        unfold InCoNP
        have heq : (fun x => ¬ ¬ L x) = L := funext fun x => propext Classical.not_not
        rw [heq]
        exact hL
      exact hco_sub_np (fun x => ¬ L x) hco_not
  · intro heq
    exact (heq L_coNP).mp h_in_coNP

end ComplexityTheory

