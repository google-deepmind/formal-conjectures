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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Query and Decision-Tree Complexity of Boolean Functions

This file formalizes the core complexity measures and polynomial-equivalence theorems for
Boolean functions `f : (Fin n → Bool) → Bool` in the deterministic query (decision-tree) model,
following Nisan (1989), Blum–Impagliazzo (1987), Tardos (1989), and Buhrman–de Wolf (2002).

## Main Definitions

* `ComplexityTheory.QueryTree`: binary decision trees querying coordinates of `Fin n → Bool`,
  together with `QueryTree.eval`, `QueryTree.depth`, `QueryTree.Computes`, and deterministic
  query complexity `ComplexityTheory.dtDepth` (`D(f)`).
* `ComplexityTheory.sensitivityAt`, `ComplexityTheory.sensitivity`: sensitivity `s(f)`.
* `ComplexityTheory.IsSensitiveBlock`, `ComplexityTheory.blockSensitivityAt`,
  `ComplexityTheory.blockSensitivity0`, `ComplexityTheory.blockSensitivity1`,
  `ComplexityTheory.blockSensitivity`: block sensitivity `bs(f)` and one-sided variants.
* `ComplexityTheory.IsCertificate`, `ComplexityTheory.certAt`, `ComplexityTheory.cert0`,
  `ComplexityTheory.cert1`, `ComplexityTheory.certComplexity`: certificate complexity `C(f)`
  and one-sided certificate complexities `C₀(f)` and `C₁(f)`.
* `ComplexityTheory.multilinearCoeff`, `ComplexityTheory.realDegree`: exact Möbius-inversion
  multilinear polynomial representation over `ℚ` and its degree `deg(f)`.

## Main Results

* `ComplexityTheory.dtDepth_le_n`: `D(f) ≤ n`.
* `ComplexityTheory.sensitivity_le_blockSensitivity`: `s(f) ≤ bs(f)`.
* `ComplexityTheory.blockSensitivity_le_certComplexity`: `bs(f) ≤ C(f)`.
* `ComplexityTheory.certComplexity_le_dtDepth`: `C(f) ≤ D(f)`.
* `ComplexityTheory.certComplexity_le_sensitivity_mul_blockSensitivity`:
  Nisan (1989), `C(f) ≤ s(f) * bs(f)`, and corollary `C(f) ≤ bs(f)^2`.
* `ComplexityTheory.dtDepth_le_cert0_mul_cert1`:
  Blum–Impagliazzo (1987) / Tardos (1989), `D(f) ≤ C₀(f) * C₁(f)`, and corollaries
  `D(f) ≤ C(f)^2` and `D(f) ≤ bs(f)^4`.
* `ComplexityTheory.dtDepth_le_cert1_mul_blockSensitivity0`:
  Buhrman–de Wolf (2002), `D(f) ≤ C₁(f) * bs₀(f)`, and corollaries
  `D(f) ≤ C(f) * bs(f)` and `D(f) ≤ bs(f)^3`.
* `ComplexityTheory.multilinear_eval_eq` and `ComplexityTheory.realDegree_le_dtDepth`:
  exact multilinear evaluation over `ℚ` and `deg(f) ≤ D(f)`.
* Exact values of `s`, `bs`, `C`, `D`, and `deg` for `orFunc n`, `andFunc n`, and `parityFunc n`.

## References

* M. Blum and R. Impagliazzo, *Generic oracles and oracle classes*, FOCS 1987.
* N. Nisan, *CREW PRAMs and decision trees*, STOC 1989 / SIAM J. Comput. 20(6), 1991.
* G. Tardos, *Query complexity, or why is it difficult to separate NP^A ∩ coNP^A from P^A
  by random oracles A?*, Combinatorica 9(4), 1989.
* H. Buhrman and R. de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theoretical Computer Science 288(1), 2002.
-/

namespace ComplexityTheory

/-! ### 1. Decision Trees and Deterministic Query Complexity -/

/-- A deterministic binary decision tree querying input bits in `Fin n`. -/
inductive QueryTree (n : ℕ) : Type
  | leaf (b : Bool) : QueryTree n
  | query (i : Fin n) (t0 t1 : QueryTree n) : QueryTree n
  deriving DecidableEq, Repr

namespace QueryTree

/-- Evaluate a decision tree on an input `x : Fin n → Bool`.
The branch `t0` is taken when `x i = false` and `t1` when `x i = true`. -/
def eval {n : ℕ} : QueryTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .query i t0 t1, x => if x i then t1.eval x else t0.eval x

/-- The depth (worst-case number of queries) of a decision tree. -/
def depth {n : ℕ} : QueryTree n → ℕ
  | .leaf _ => 0
  | .query _ t0 t1 => max t0.depth t1.depth + 1

/-- A decision tree `T` computes a Boolean function `f` if it agrees with `f` on all inputs. -/
def Computes {n : ℕ} (T : QueryTree n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, T.eval x = f x

/-- Query all coordinates in `L` sequentially, recording their values into an accumulator `a`
and attaching the subtree `g a` at each leaf of the query prefix. -/
def queryList {n : ℕ} :
    List (Fin n) → ((Fin n → Bool) → QueryTree n) → (Fin n → Bool) → QueryTree n
  | [], g, a => g a
  | i :: L, g, a =>
    .query i
      (queryList L g (Function.update a i false))
      (queryList L g (Function.update a i true))

lemma queryList_eval {n : ℕ} (L : List (Fin n)) (g : (Fin n → Bool) → QueryTree n)
    (a x : Fin n → Bool) :
    (queryList L g a).eval x = (g (fun j => if j ∈ L then x j else a j)).eval x := by
  induction L generalizing a with
  | nil => simp [queryList]
  | cons i L ih =>
    simp only [queryList, eval]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      congr 2
      funext j
      by_cases hjL : j ∈ L
      · simp [hjL]
      · by_cases hji : j = i
        · subst hji
          simp [hjL, hxi]
        · simp [hjL, hji]
    · simp only [↓reduceIte]
      rw [ih]
      congr 2
      funext j
      by_cases hjL : j ∈ L
      · simp [hjL]
      · by_cases hji : j = i
        · subst hji
          simp [hjL, hxi]
        · simp [hjL, hji]

lemma queryList_depth_le {n : ℕ} (L : List (Fin n)) (g : (Fin n → Bool) → QueryTree n)
    (a : Fin n → Bool) (d : ℕ) (hg : ∀ b, (g b).depth ≤ d) :
    (queryList L g a).depth ≤ L.length + d := by
  induction L generalizing a with
  | nil => simpa [queryList] using hg a
  | cons i L ih =>
    simp only [queryList, depth, List.length_cons]
    have h0 := ih (Function.update a i false)
    have h1 := ih (Function.update a i true)
    omega

/-- The set of coordinates queried by `T` along the computation path of `x`. -/
def queriedVars {n : ℕ} : QueryTree n → (Fin n → Bool) → Finset (Fin n)
  | .leaf _, _ => ∅
  | .query i t0 t1, x => insert i (if x i then t1.queriedVars x else t0.queriedVars x)

lemma queriedVars_card_le_depth {n : ℕ} (T : QueryTree n) (x : Fin n → Bool) :
    (T.queriedVars x).card ≤ T.depth := by
  induction T with
  | leaf b => simp [queriedVars, depth]
  | query i t0 t1 ih0 ih1 =>
    simp only [queriedVars, depth]
    have hcard := Finset.card_insert_le i (if x i then t1.queriedVars x else t0.queriedVars x)
    cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hcard ⊢ <;> omega

lemma eval_eq_of_eq_on_queriedVars {n : ℕ} (T : QueryTree n) {x y : Fin n → Bool}
    (h : ∀ i ∈ T.queriedVars x, y i = x i) :
    T.eval y = T.eval x := by
  induction T with
  | leaf b => rfl
  | query i t0 t1 ih0 ih1 =>
    simp only [queriedVars, Finset.mem_insert] at h
    have hyi : y i = x i := h i (Or.inl rfl)
    simp only [eval, hyi]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih0
      intro j hj
      exact h j (Or.inr (by simpa [hxi] using hj))
    · simp only [↓reduceIte]
      apply ih1
      intro j hj
      exact h j (Or.inr (by simpa [hxi] using hj))

end QueryTree

/-- Every `n`-bit Boolean function is computed by a decision tree of depth at most `n`. -/
lemma exists_queryTree_computes_depth_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ T : QueryTree n, T.Computes f ∧ T.depth ≤ n := by
  let L : List (Fin n) := (Finset.univ : Finset (Fin n)).toList
  refine ⟨QueryTree.queryList L (fun b => .leaf (f b)) (fun _ => false), ?_, ?_⟩
  · intro x
    rw [QueryTree.queryList_eval]
    simp only [QueryTree.eval]
    congr 1
    funext j
    have hj : j ∈ L := Finset.mem_toList.mpr (Finset.mem_univ j)
    simp [hj]
  · have hd := QueryTree.queryList_depth_le L (fun b => .leaf (f b)) (fun _ => false) 0
      (fun _ => le_rfl)
    have hlen : L.length = n := by
      simp [L]
    omega

/-- Deterministic query (decision-tree) complexity `D(f)`: the minimum depth of a
decision tree computing `f`. -/
noncomputable def dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ T : QueryTree n, T.Computes f ∧ T.depth ≤ d}

lemma dtDepth_le_of_computes {n : ℕ} {f : (Fin n → Bool) → Bool} {T : QueryTree n}
    (hT : T.Computes f) :
    dtDepth f ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

lemma exists_queryTree_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ T : QueryTree n, T.Computes f ∧ T.depth ≤ dtDepth f :=
  Nat.sInf_mem (⟨n, exists_queryTree_computes_depth_le f⟩ :
    {d : ℕ | ∃ T : QueryTree n, T.Computes f ∧ T.depth ≤ d}.Nonempty)

lemma le_dtDepth_of_forall {n : ℕ} {f : (Fin n → Bool) → Bool} {k : ℕ}
    (hk : ∀ T : QueryTree n, T.Computes f → k ≤ T.depth) :
    k ≤ dtDepth f := by
  obtain ⟨T, hT, hTd⟩ := exists_queryTree_dtDepth f
  exact le_trans (hk T hT) hTd

/-- The deterministic query complexity of an `n`-bit Boolean function is at most `n`. -/
theorem dtDepth_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : dtDepth f ≤ n := by
  obtain ⟨T, hT, hTd⟩ := exists_queryTree_computes_depth_le f
  exact le_trans (dtDepth_le_of_computes hT) hTd

lemma dtDepth_eq_zero_of_const {n : ℕ} {f : (Fin n → Bool) → Bool} (b : Bool)
    (hf : ∀ x, f x = b) :
    dtDepth f = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact dtDepth_le_of_computes (T := .leaf b) (fun x => (hf x).symm)

/-! ### 2. Sensitivity, Block Sensitivity, and Certificate Complexity -/

/-- Flip a single coordinate `i` of a Boolean input `x`. -/
def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i !(x i)

@[simp]
lemma flipBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !(x i) := by
  simp [flipBit]

lemma flipBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

@[simp]
lemma flipBit_involutive {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [flipBit, h]

/-- Flip all coordinates in a block `B : Finset (Fin n)` of a Boolean input `x`. -/
def flipBlock {n : ℕ} (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ B then !(x j) else x j

@[simp]
lemma flipBlock_empty {n : ℕ} (x : Fin n → Bool) : flipBlock x ∅ = x := by
  funext j; simp [flipBlock]

@[simp]
lemma flipBlock_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBlock x {i} = flipBit x i := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBlock, flipBit]
  · simp [flipBlock, flipBit, h]

@[simp]
lemma flipBlock_involutive {n : ℕ} (x : Fin n → Bool) (B : Finset (Fin n)) :
    flipBlock (flipBlock x B) B = x := by
  funext j
  by_cases h : j ∈ B <;> simp [flipBlock, h]

lemma flipBit_flipBlock_of_mem {n : ℕ} (x : Fin n → Bool) {B : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ B) :
    flipBit (flipBlock x B) i = flipBlock x (B.erase i) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [flipBit, flipBlock, hi]
  · simp [flipBit, flipBlock, hji]

/-- The set of coordinates to which `f` is sensitive at input `x`. -/
def sensitiveCoords {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f (flipBit x i) ≠ f x)

/-- The sensitivity of `f` at input `x`, denoted `s(f, x)`. -/
def sensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  (sensitiveCoords f x).card

/-- The sensitivity of `f`, denoted `s(f) = max_x s(f, x)`. -/
def sensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

lemma sensitivityAt_le_sensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sensitivityAt f x ≤ sensitivity f :=
  Finset.le_sup (Finset.mem_univ x)

/-- A block `B` is sensitive for `f` at `x` if it is nonempty and flipping `B` changes `f(x)`. -/
def IsSensitiveBlock {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ f (flipBlock x B) ≠ f x

instance instDecidableIsSensitiveBlock {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : Finset (Fin n)) : Decidable (IsSensitiveBlock f x B) := by
  unfold IsSensitiveBlock
  infer_instance

/-- A family `F` of pairwise-disjoint sensitive blocks of `f` at `x`. -/
def IsDisjointSensitiveFamily {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, IsSensitiveBlock f x B) ∧ ∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → Disjoint B₁ B₂

instance instDecidableIsDisjointSensitiveFamily {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (F : Finset (Finset (Fin n))) :
    Decidable (IsDisjointSensitiveFamily f x F) := by
  unfold IsDisjointSensitiveFamily
  infer_instance

lemma isDisjointSensitiveFamily_empty {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    IsDisjointSensitiveFamily f x ∅ :=
  ⟨by simp, by simp⟩

/-- The block sensitivity of `f` at input `x`, denoted `bs(f, x)`: the maximum number of
pairwise-disjoint sensitive blocks at `x`. -/
def blockSensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (IsDisjointSensitiveFamily f x)).sup Finset.card

lemma card_le_blockSensitivityAt {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {F : Finset (Finset (Fin n))} (hF : IsDisjointSensitiveFamily f x F) :
    F.card ≤ blockSensitivityAt f x :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩)

lemma exists_blockSensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∃ F : Finset (Finset (Fin n)),
      IsDisjointSensitiveFamily f x F ∧ F.card = blockSensitivityAt f x := by
  have hne : (Finset.univ.filter (IsDisjointSensitiveFamily f x)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isDisjointSensitiveFamily_empty f x⟩⟩
  obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (Finset.mem_filter.mp hFmem).2, hFcard.symm⟩

/-- The `0`-block sensitivity `bs₀(f) = max_{f(x) = false} bs(f, x)` (or `0` if none). -/
def blockSensitivity0 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => f x = false)).sup (blockSensitivityAt f)

/-- The `1`-block sensitivity `bs₁(f) = max_{f(x) = true} bs(f, x)` (or `0` if none). -/
def blockSensitivity1 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => f x = true)).sup (blockSensitivityAt f)

/-- The block sensitivity of `f`, denoted `bs(f) = max_x bs(f, x)`. -/
def blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

lemma blockSensitivityAt_le_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    blockSensitivityAt f x ≤ blockSensitivity f :=
  Finset.le_sup (Finset.mem_univ x)

lemma blockSensitivity0_le_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    blockSensitivity0 f ≤ blockSensitivity f :=
  Finset.sup_mono (Finset.filter_subset _ _)

lemma blockSensitivity1_le_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    blockSensitivity1 f ≤ blockSensitivity f :=
  Finset.sup_mono (Finset.filter_subset _ _)

/-- A set of coordinates `S` is a certificate for `f` at `x` if fixing `S` to match `x`
forces the value of `f` to equal `f(x)`. -/
def IsCertificate {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x

instance instDecidableIsCertificate {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Decidable (IsCertificate f x S) := by
  unfold IsCertificate
  infer_instance

lemma isCertificate_univ {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    IsCertificate f x Finset.univ := by
  intro y hy
  have : y = x := funext fun i => hy i (Finset.mem_univ i)
  rw [this]

/-- The certificate complexity of `f` at `x`, denoted `C(f, x)`: the minimum cardinality of
a certificate for `f` at `x`. -/
def certAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (IsCertificate f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificate_univ f x⟩⟩
    Finset.card

lemma certAt_le {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} {S : Finset (Fin n)}
    (hS : IsCertificate f x S) :
    certAt f x ≤ S.card :=
  Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

lemma exists_certAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∃ S : Finset (Fin n), IsCertificate f x S ∧ S.card = certAt f x := by
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificate_univ f x⟩⟩
    Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSmem).2, hScard.symm⟩

/-- The `0`-certificate complexity `C₀(f) = max_{f(x) = false} C(f, x)` (or `0` if none). -/
def cert0 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => f x = false)).sup (certAt f)

/-- The `1`-certificate complexity `C₁(f) = max_{f(x) = true} C(f, x)` (or `0` if none). -/
def cert1 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => f x = true)).sup (certAt f)

/-- The certificate complexity of `f`, denoted `C(f) = max_x C(f, x)`. -/
def certComplexity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (certAt f)

lemma certAt_le_cert0 {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (hx : f x = false) :
    certAt f x ≤ cert0 f :=
  Finset.le_sup (f := certAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

lemma certAt_le_cert1 {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (hx : f x = true) :
    certAt f x ≤ cert1 f :=
  Finset.le_sup (f := certAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

lemma cert0_le_certComplexity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    cert0 f ≤ certComplexity f :=
  Finset.sup_mono (Finset.filter_subset _ _)

lemma cert1_le_certComplexity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    cert1 f ≤ certComplexity f :=
  Finset.sup_mono (Finset.filter_subset _ _)

lemma certComplexity_eq_max {n : ℕ} (f : (Fin n → Bool) → Bool) :
    certComplexity f = max (cert0 f) (cert1 f) := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    cases hx : f x
    · exact le_trans (certAt_le_cert0 hx) (le_max_left _ _)
    · exact le_trans (certAt_le_cert1 hx) (le_max_right _ _)
  · exact max_le (cert0_le_certComplexity f) (cert1_le_certComplexity f)

/-! ### 3. Fundamental Inequality Chain and Polynomial Upper Bounds -/

/-- `s(f, x) ≤ bs(f, x)` for every input `x`. -/
lemma sensitivityAt_le_blockSensitivityAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sensitivityAt f x ≤ blockSensitivityAt f x := by
  let F : Finset (Finset (Fin n)) := (sensitiveCoords f x).image (fun i => ({i} : Finset (Fin n)))
  have hF : IsDisjointSensitiveFamily f x F := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      simpa [flipBlock_singleton] using (Finset.mem_filter.mp hi).2
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB₂
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr hij
  have hcard : F.card = sensitivityAt f x := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    rfl
  rw [← hcard]
  exact card_le_blockSensitivityAt hF

/-- Sensitivity is bounded above by block sensitivity: `s(f) ≤ bs(f)`. -/
theorem sensitivity_le_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    sensitivity f ≤ blockSensitivity f :=
  Finset.sup_le fun x _ =>
    le_trans (sensitivityAt_le_blockSensitivityAt f x)
      (blockSensitivityAt_le_blockSensitivity f x)

/-- Every certificate at `x` must intersect every sensitive block at `x`. -/
lemma block_inter_cert_nonempty {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {B S : Finset (Fin n)} (hB : IsSensitiveBlock f x B) (hS : IsCertificate f x S) :
    (B ∩ S).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hagree : ∀ i ∈ S, flipBlock x B i = x i := by
    intro i hi
    have hiB : i ∉ B := fun h => by
      have : i ∈ B ∩ S := Finset.mem_inter.mpr ⟨h, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    simp [flipBlock, hiB]
  exact hB.2 (hS (flipBlock x B) hagree)

/-- `bs(f, x) ≤ C(f, x)` for every input `x`. -/
lemma blockSensitivityAt_le_certAt {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    blockSensitivityAt f x ≤ certAt f x := by
  obtain ⟨F, hF, hFcard⟩ := exists_blockSensitivityAt f x
  obtain ⟨S, hS, hScard⟩ := exists_certAt f x
  rw [← hFcard, ← hScard]
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B ∩ S) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hF.2 B₁ hB₁ B₂ hB₂ hne)
  calc
    F.card = ∑ _B ∈ F, 1 := by simp
    _ ≤ ∑ B ∈ F, (B ∩ S).card :=
      Finset.sum_le_sum fun B hB =>
        Finset.one_le_card.mpr (block_inter_cert_nonempty (hF.1 B hB) hS)
    _ = (F.biUnion (fun B => B ∩ S)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)

/-- Block sensitivity is bounded above by certificate complexity: `bs(f) ≤ C(f)`. -/
theorem blockSensitivity_le_certComplexity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    blockSensitivity f ≤ certComplexity f :=
  Finset.sup_le fun x _ =>
    le_trans (blockSensitivityAt_le_certAt f x) (Finset.le_sup (f := certAt f) (Finset.mem_univ x))

/-- Certificate complexity is bounded above by deterministic query complexity: `C(f) ≤ D(f)`. -/
theorem certComplexity_le_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    certComplexity f ≤ dtDepth f := by
  obtain ⟨T, hT, hTd⟩ := exists_queryTree_dtDepth f
  refine le_trans ?_ hTd
  refine Finset.sup_le fun x _ => ?_
  have hcert : IsCertificate f x (T.queriedVars x) := by
    intro y hy
    rw [← hT y, ← hT x]
    exact T.eval_eq_of_eq_on_queriedVars hy
  exact le_trans (certAt_le hcert) (T.queriedVars_card_le_depth x)

/-! #### Nisan's Theorem (1989): `C(f) ≤ s(f) * bs(f)` -/

/-- A sensitive block `B` at `x` is minimal if no proper subset of `B` is a sensitive block. -/
def IsMinimalSensitiveBlock {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : Finset (Fin n)) : Prop :=
  IsSensitiveBlock f x B ∧ ∀ B', B' ⊂ B → ¬ IsSensitiveBlock f x B'

instance instDecidableIsMinimalSensitiveBlock {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (B : Finset (Fin n)) : Decidable (IsMinimalSensitiveBlock f x B) := by
  unfold IsMinimalSensitiveBlock
  infer_instance

lemma exists_minimalSensitiveBlock_subset {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    {B : Finset (Fin n)} (hB : IsSensitiveBlock f x B) :
    ∃ B' ⊆ B, IsMinimalSensitiveBlock f x B' := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ k ih =>
    by_cases hmin : ∀ B₁, B₁ ⊂ B → ¬ IsSensitiveBlock f x B₁
    · exact ⟨B, Finset.Subset.refl _, hB, hmin⟩
    · push Not at hmin
      obtain ⟨B₁, hB₁ss, hB₁sens⟩ := hmin
      have hlt : B₁.card < k := hcard ▸ Finset.card_lt_card hB₁ss
      obtain ⟨B', hB'sub, hB'min⟩ := ih B₁.card hlt hB₁sens rfl
      exact ⟨B', Finset.Subset.trans hB'sub hB₁ss.subset, hB'min⟩

/-- Every minimal sensitive block `B` at `x` has size at most `s(f, flipBlock x B) ≤ s(f)`. -/
lemma card_le_sensitivity_of_minimalSensitiveBlock {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} {B : Finset (Fin n)} (hB : IsMinimalSensitiveBlock f x B) :
    B.card ≤ sensitivity f := by
  let y := flipBlock x B
  have hsub : B ⊆ sensitiveCoords f y := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [flipBit_flipBlock_of_mem x hi]
    have hss : B.erase i ⊂ B := Finset.erase_ssubset hi
    have hnot := hB.2 (B.erase i) hss
    have heq : f (flipBlock x (B.erase i)) = f x := by
      by_cases hne : (B.erase i).Nonempty
      · by_contra hdiff
        exact hnot ⟨hne, hdiff⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, flipBlock_empty]
    rw [heq]
    exact hB.1.2.symm
  exact le_trans (Finset.card_le_card hsub) (sensitivityAt_le_sensitivity f y)

/-- A family of pairwise-disjoint minimal sensitive blocks of `f` at `x`. -/
def IsDisjointMinimalFamily {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, IsMinimalSensitiveBlock f x B) ∧ ∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → Disjoint B₁ B₂

instance instDecidableIsDisjointMinimalFamily {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (F : Finset (Finset (Fin n))) :
    Decidable (IsDisjointMinimalFamily f x F) := by
  unfold IsDisjointMinimalFamily
  infer_instance

/-- **Nisan (1989)**: Certificate complexity is bounded by the product of sensitivity and
block sensitivity: `C(f) ≤ s(f) * bs(f)`. -/
theorem certComplexity_le_sensitivity_mul_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    certComplexity f ≤ sensitivity f * blockSensitivity f := by
  refine Finset.sup_le fun x _ => ?_
  let famSet : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter (IsDisjointMinimalFamily f x)
  have hne : famSet.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsDisjointMinimalFamily]⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_mem_eq_sup famSet hne Finset.card
  have hF : IsDisjointMinimalFamily f x F := (Finset.mem_filter.mp hFmem).2
  let S : Finset (Fin n) := F.biUnion id
  have hcert : IsCertificate f x S := by
    intro y hy
    by_contra hdiff
    let D : Finset (Fin n) := Finset.univ.filter (fun i => y i ≠ x i)
    have hflip : flipBlock x D = y := by
      funext i
      by_cases hi : y i = x i
      · simp [flipBlock, D, hi]
      · simp only [flipBlock, D, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
    have hDne : D.Nonempty := by
      by_contra hDe
      rw [Finset.not_nonempty_iff_eq_empty] at hDe
      rw [hDe, flipBlock_empty] at hflip
      exact hdiff (by rw [← hflip])
    have hDsens : IsSensitiveBlock f x D := ⟨hDne, by rwa [hflip]⟩
    obtain ⟨B, hBsub, hBmin⟩ := exists_minimalSensitiveBlock_subset hDsens
    have hBdisjS : Disjoint B S := by
      rw [Finset.disjoint_left]
      intro i hiB hiS
      have hiD : i ∈ D := hBsub hiB
      exact (Finset.mem_filter.mp hiD).2 (hy i hiS)
    have hBnotMem : B ∉ F := by
      intro hBF
      obtain ⟨i, hiB⟩ := hBmin.1.1
      have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨B, hBF, hiB⟩
      exact Finset.disjoint_left.mp hBdisjS hiB hiS
    have hF' : IsDisjointMinimalFamily f x (insert B F) := by
      refine ⟨?_, ?_⟩
      · intro B' hB'
        rcases Finset.mem_insert.mp hB' with rfl | hB'F
        · exact hBmin
        · exact hF.1 B' hB'F
      · intro B₁ hB₁ B₂ hB₂ hne12
        rcases Finset.mem_insert.mp hB₁ with rfl | hB₁F <;>
        rcases Finset.mem_insert.mp hB₂ with rfl | hB₂F
        · exact absurd rfl hne12
        · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem id hB₂F) hBdisjS
        · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem id hB₁F) hBdisjS).symm
        · exact hF.2 B₁ hB₁F B₂ hB₂F hne12
    have hle : (insert B F).card ≤ F.card := by
      rw [← hFmax]
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'⟩)
    rw [Finset.card_insert_of_notMem hBnotMem] at hle
    omega
  have hFbs : F.card ≤ blockSensitivity f :=
    le_trans (card_le_blockSensitivityAt ⟨fun B hB => (hF.1 B hB).1, hF.2⟩)
      (blockSensitivityAt_le_blockSensitivity f x)
  calc
    certAt f x ≤ S.card := certAt_le hcert
    _ ≤ ∑ B ∈ F, B.card := Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ F, sensitivity f :=
      Finset.sum_le_sum fun B hB => card_le_sensitivity_of_minimalSensitiveBlock (hF.1 B hB)
    _ = F.card * sensitivity f := by simp
    _ = sensitivity f * F.card := Nat.mul_comm _ _
    _ ≤ sensitivity f * blockSensitivity f := Nat.mul_le_mul_left _ hFbs

/-- Corollary of Nisan (1989): `C(f) ≤ bs(f)^2`. -/
theorem certComplexity_le_blockSensitivity_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    certComplexity f ≤ blockSensitivity f ^ 2 := by
  rw [sq]
  exact le_trans (certComplexity_le_sensitivity_mul_blockSensitivity f)
    (Nat.mul_le_mul_right _ (sensitivity_le_blockSensitivity f))

/-! #### Blum–Impagliazzo (1987), Tardos (1989), and Buhrman–de Wolf (2002) -/

/-- Any `1`-certificate and any `0`-certificate of `f` must intersect. -/
theorem cert_inter_nonempty_of_ne {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x y : Fin n → Bool} {S T : Finset (Fin n)}
    (hS : IsCertificate f x S) (hT : IsCertificate f y T) (hne : f x ≠ f y) :
    (S ∩ T).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let z : Fin n → Bool := fun i => if i ∈ S then x i else y i
  have hzx : f z = f x := hS z fun i hi => by simp [z, hi]
  have hzy : f z = f y := hT z fun i hi => by
    have hiS : i ∉ S := fun h => by
      have : i ∈ S ∩ T := Finset.mem_inter.mpr ⟨h, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    simp [z, hiS]
  exact hne (hzx.symm.trans hzy)

/-- Restrict `f` by fixing all coordinates in `S` to match `b`, while preserving the
ambient domain `Fin n → Bool`. -/
def restrictOn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (b : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun j => if j ∈ S then b j else x j)

lemma certAt_restrictOn_le {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (b y : Fin n → Bool) :
    certAt (restrictOn f S b) y ≤
      certAt f (fun j => if j ∈ S then b j else y j) := by
  let z : Fin n → Bool := fun j => if j ∈ S then b j else y j
  obtain ⟨C, hC, hCcard⟩ := exists_certAt f z
  have hC' : IsCertificate (restrictOn f S b) y (C \ S) := by
    intro y' hy'
    apply hC
    intro j hj
    by_cases hjS : j ∈ S
    · simp [z, hjS]
    · simp only [z, hjS, ↓reduceIte]
      exact hy' j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
  exact le_trans (certAt_le hC') (le_trans (Finset.card_le_card Finset.sdiff_subset) hCcard.le)

lemma cert1_restrictOn_le {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (b : Fin n → Bool) :
    cert1 (restrictOn f S b) ≤ cert1 f := by
  refine Finset.sup_le fun y hy => ?_
  have hy1 : restrictOn f S b y = true := (Finset.mem_filter.mp hy).2
  exact le_trans (certAt_restrictOn_le f S b y) (certAt_le_cert1 hy1)

lemma cert0_restrictOn_le_pred {n : ℕ} {f : (Fin n → Bool) → Bool} {x₁ : Fin n → Bool}
    {S : Finset (Fin n)} (hx₁ : f x₁ = true) (hS : IsCertificate f x₁ S) (b : Fin n → Bool) :
    cert0 (restrictOn f S b) ≤ cert0 f - 1 := by
  refine Finset.sup_le fun y hy => ?_
  have hy0 : restrictOn f S b y = false := (Finset.mem_filter.mp hy).2
  let z : Fin n → Bool := fun j => if j ∈ S then b j else y j
  have hz0 : f z = false := hy0
  obtain ⟨C, hC, hCcard⟩ := exists_certAt f z
  have hC' : IsCertificate (restrictOn f S b) y (C \ S) := by
    intro y' hy'
    apply hC
    intro j hj
    by_cases hjS : j ∈ S
    · simp [z, hjS]
    · simp only [z, hjS, ↓reduceIte]
      exact hy' j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
  have hinter : (S ∩ C).Nonempty := cert_inter_nonempty_of_ne hS hC (by simp [hx₁, hz0])
  have hpos : 1 ≤ (C ∩ S).card := by
    rw [Finset.inter_comm]
    exact Finset.one_le_card.mpr hinter
  have hsplit : (C \ S).card + (C ∩ S).card = C.card := Finset.card_sdiff_add_card_inter C S
  have hle : C.card ≤ cert0 f := hCcard.symm ▸ certAt_le_cert0 hz0
  exact le_trans (certAt_le hC') (by omega)

lemma dtDepth_le_add_of_restrictOn {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (d : ℕ) (hd : ∀ b : Fin n → Bool, dtDepth (restrictOn f S b) ≤ d) :
    dtDepth f ≤ S.card + d := by
  classical
  let sub : (Fin n → Bool) → QueryTree n :=
    fun b => Classical.choose (exists_queryTree_dtDepth (restrictOn f S b))
  have hsub_comp : ∀ b, (sub b).Computes (restrictOn f S b) :=
    fun b => (Classical.choose_spec (exists_queryTree_dtDepth (restrictOn f S b))).1
  have hsub_depth : ∀ b, (sub b).depth ≤ d :=
    fun b => le_trans (Classical.choose_spec (exists_queryTree_dtDepth (restrictOn f S b))).2 (hd b)
  let L : List (Fin n) := S.toList
  let T : QueryTree n := QueryTree.queryList L sub (fun _ => false)
  have hTcomp : T.Computes f := by
    intro x
    rw [QueryTree.queryList_eval, hsub_comp]
    simp only [restrictOn]
    congr 1
    funext j
    by_cases hj : j ∈ S
    · have hjL : j ∈ L := Finset.mem_toList.mpr hj
      simp [hj, hjL]
    · simp [hj]
  have hTdepth : T.depth ≤ S.card + d := by
    have h := QueryTree.queryList_depth_le L sub (fun _ => false) d hsub_depth
    have hlen : L.length = S.card := Finset.length_toList S
    dsimp only [T]
    omega
  exact le_trans (dtDepth_le_of_computes hTcomp) hTdepth

/-- **Blum–Impagliazzo (1987) / Tardos (1989)**: `D(f) ≤ C₀(f) * C₁(f)`. -/
theorem dtDepth_le_cert0_mul_cert1 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ cert0 f * cert1 f := by
  induction hk : cert0 f using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases h1 : ∃ x₁, f x₁ = true
    · by_cases h0 : ∃ x₀, f x₀ = false
      · obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₀, hx₀⟩ := h0
        obtain ⟨S, hS, hScard⟩ := exists_certAt f x₁
        have hS_le : S.card ≤ cert1 f := hScard.symm ▸ certAt_le_cert1 hx₁
        have hk_pos : 1 ≤ k := by
          obtain ⟨C₀, hC₀, hC₀card⟩ := exists_certAt f x₀
          have hne : (S ∩ C₀).Nonempty := cert_inter_nonempty_of_ne hS hC₀ (by simp [hx₁, hx₀])
          have hC₀pos : 1 ≤ C₀.card :=
            Finset.one_le_card.mpr (hne.mono Finset.inter_subset_right)
          have hC₀le : C₀.card ≤ k := by
            rw [← hk, hC₀card]
            exact certAt_le_cert0 hx₀
          omega
        have hbranch : ∀ b : Fin n → Bool, dtDepth (restrictOn f S b) ≤ (k - 1) * cert1 f := by
          intro b
          have hc0 : cert0 (restrictOn f S b) ≤ k - 1 := by
            rw [← hk]
            exact cert0_restrictOn_le_pred hx₁ hS b
          have hc1 : cert1 (restrictOn f S b) ≤ cert1 f := cert1_restrictOn_le f S b
          have hlt : cert0 (restrictOn f S b) < k := by omega
          exact le_trans (ih _ hlt (restrictOn f S b) rfl) (Nat.mul_le_mul hc0 hc1)
        have hdt := dtDepth_le_add_of_restrictOn f S ((k - 1) * cert1 f) hbranch
        calc
          dtDepth f ≤ S.card + (k - 1) * cert1 f := hdt
          _ ≤ cert1 f + (k - 1) * cert1 f := Nat.add_le_add_right hS_le _
          _ = (1 + (k - 1)) * cert1 f := by ring
          _ = k * cert1 f := by
            congr 1
            omega
      · have hconst : ∀ x, f x = true := by
          intro x
          cases hx : f x
          · exact absurd ⟨x, hx⟩ h0
          · rfl
        rw [dtDepth_eq_zero_of_const true hconst]
        exact Nat.zero_le _
    · have hconst : ∀ x, f x = false := by
        intro x
        cases hx : f x
        · rfl
        · exact absurd ⟨x, hx⟩ h1
      rw [dtDepth_eq_zero_of_const false hconst]
      exact Nat.zero_le _

/-- Quadratic bound in certificate complexity: `D(f) ≤ C(f)^2`. -/
theorem dtDepth_le_certComplexity_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ certComplexity f ^ 2 := by
  rw [sq]
  exact le_trans (dtDepth_le_cert0_mul_cert1 f)
    (Nat.mul_le_mul (cert0_le_certComplexity f) (cert1_le_certComplexity f))

/-- Quartic bound in block sensitivity: `D(f) ≤ bs(f)^4`. -/
theorem dtDepth_le_blockSensitivity_pow_four {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ blockSensitivity f ^ 4 := by
  have h1 := dtDepth_le_certComplexity_sq f
  have h2 := certComplexity_le_blockSensitivity_sq f
  calc
    dtDepth f ≤ certComplexity f ^ 2 := h1
    _ ≤ (blockSensitivity f ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = blockSensitivity f ^ 4 := by ring

lemma blockSensitivity0_restrictOn_le_pred {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x₁ : Fin n → Bool} {S : Finset (Fin n)} (hx₁ : f x₁ = true) (hS : IsCertificate f x₁ S)
    (b : Fin n → Bool) :
    blockSensitivity0 (restrictOn f S b) ≤ blockSensitivity0 f - 1 := by
  refine Finset.sup_le fun y hy => ?_
  have hy0 : restrictOn f S b y = false := (Finset.mem_filter.mp hy).2
  let z : Fin n → Bool := fun j => if j ∈ S then b j else y j
  have hz0 : f z = false := hy0
  obtain ⟨F, hF, hFcard⟩ := exists_blockSensitivityAt (restrictOn f S b) y
  have hsens_sdiff : ∀ B ∈ F, IsSensitiveBlock f z (B \ S) := by
    intro B hB
    have hBs := hF.1 B hB
    have hflip_eq : (fun j => if j ∈ S then b j else flipBlock y B j) = flipBlock z (B \ S) := by
      funext j
      by_cases hjS : j ∈ S
      · simp [flipBlock, z, hjS]
      · by_cases hjB : j ∈ B
        · simp [flipBlock, z, hjS, hjB]
        · simp [flipBlock, z, hjS, hjB]
    have hneq : f (flipBlock z (B \ S)) ≠ f z := by
      rw [← hflip_eq]
      exact hBs.2
    have hne : (B \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, flipBlock_empty] at hneq
      exact hneq rfl
    exact ⟨hne, hneq⟩
  let F' : Finset (Finset (Fin n)) := F.image (fun B => B \ S)
  have hinj : Set.InjOn (fun B => B \ S) (F : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    obtain ⟨i, hi⟩ := (hsens_sdiff B₁ hB₁).1
    have hi₁ : i ∈ B₁ := (Finset.mem_sdiff.mp hi).1
    dsimp only at heq
    have hi₂ : i ∈ B₂ := (Finset.mem_sdiff.mp (heq ▸ hi)).1
    exact Finset.disjoint_left.mp (hF.2 B₁ hB₁ B₂ hB₂ hne) hi₁ hi₂
  have hF'card : F'.card = F.card := Finset.card_image_of_injOn hinj
  let B₀ : Finset (Fin n) := S.filter (fun j => z j ≠ x₁ j)
  have hB₀agree : ∀ j ∈ S, flipBlock z B₀ j = x₁ j := by
    intro j hjS
    by_cases hzx : z j = x₁ j
    · simp [flipBlock, B₀, hjS, hzx]
    · simp only [flipBlock, B₀, Finset.mem_filter, hjS]
      cases hzj : z j <;> cases hx₁j : x₁ j <;> simp_all
  have hB₀neq : f (flipBlock z B₀) ≠ f z := by
    rw [hS (flipBlock z B₀) hB₀agree, hx₁, hz0]
    decide
  have hB₀ne : B₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, flipBlock_empty] at hB₀neq
    exact hB₀neq rfl
  have hB₀sens : IsSensitiveBlock f z B₀ := ⟨hB₀ne, hB₀neq⟩
  have hB₀subS : B₀ ⊆ S := Finset.filter_subset _ _
  have hB₀notMem : B₀ ∉ F' := by
    intro hmem
    obtain ⟨B, _, hBeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨i, hi⟩ := hB₀ne
    have hiS : i ∈ S := hB₀subS hi
    rw [← hBeq] at hi
    exact (Finset.mem_sdiff.mp hi).2 hiS
  have hfam : IsDisjointSensitiveFamily f z (insert B₀ F') := by
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBF'
      · exact hB₀sens
      · obtain ⟨B₁, hB₁F, rfl⟩ := Finset.mem_image.mp hBF'
        exact hsens_sdiff B₁ hB₁F
    · intro A₁ hA₁ A₂ hA₂ hne12
      rcases Finset.mem_insert.mp hA₁ with rfl | hA₁F' <;>
      rcases Finset.mem_insert.mp hA₂ with rfl | hA₂F'
      · exact absurd rfl hne12
      · obtain ⟨B₂, _, rfl⟩ := Finset.mem_image.mp hA₂F'
        exact Disjoint.mono_left hB₀subS Finset.disjoint_sdiff
      · obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hA₁F'
        exact (Disjoint.mono_left hB₀subS Finset.disjoint_sdiff).symm
      · obtain ⟨B₁, hB₁F, rfl⟩ := Finset.mem_image.mp hA₁F'
        obtain ⟨B₂, hB₂F, rfl⟩ := Finset.mem_image.mp hA₂F'
        have hBne : B₁ ≠ B₂ := fun h => hne12 (by rw [h])
        exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hF.2 B₁ hB₁F B₂ hB₂F hBne)
  have hcard_le : (insert B₀ F').card ≤ blockSensitivity0 f :=
    le_trans (card_le_blockSensitivityAt hfam)
      (Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz0⟩))
  rw [Finset.card_insert_of_notMem hB₀notMem, hF'card, hFcard] at hcard_le
  omega

/-- **Buhrman–de Wolf (2002)**: `D(f) ≤ C₁(f) * bs₀(f)`. -/
theorem dtDepth_le_cert1_mul_blockSensitivity0 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ cert1 f * blockSensitivity0 f := by
  induction hk : blockSensitivity0 f using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases h1 : ∃ x₁, f x₁ = true
    · by_cases h0 : ∃ x₀, f x₀ = false
      · obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₀, hx₀⟩ := h0
        obtain ⟨S, hS, hScard⟩ := exists_certAt f x₁
        have hS_le : S.card ≤ cert1 f := hScard.symm ▸ certAt_le_cert1 hx₁
        have hk_pos : 1 ≤ k := by
          let D : Finset (Fin n) := Finset.univ.filter (fun i => x₀ i ≠ x₁ i)
          have hflip : flipBlock x₀ D = x₁ := by
            funext i
            by_cases hi : x₀ i = x₁ i
            · simp [flipBlock, D, hi]
            · simp only [flipBlock, D, Finset.mem_filter, Finset.mem_univ, true_and]
              cases hx₀i : x₀ i <;> cases hx₁i : x₁ i <;> simp_all
          have hDne : D.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            rw [hempty, flipBlock_empty] at hflip
            rw [hflip] at hx₀
            rw [hx₁] at hx₀
            exact Bool.noConfusion hx₀
          have hDsens : IsSensitiveBlock f x₀ D := ⟨hDne, by rw [hflip, hx₁, hx₀]; decide⟩
          have hfam : IsDisjointSensitiveFamily f x₀ {D} :=
            ⟨by simpa using hDsens, by simp⟩
          have h1le : 1 ≤ blockSensitivity0 f :=
            le_trans (by simpa using card_le_blockSensitivityAt hfam)
              (Finset.le_sup (f := blockSensitivityAt f)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩))
          omega
        have hbranch : ∀ b : Fin n → Bool, dtDepth (restrictOn f S b) ≤ cert1 f * (k - 1) := by
          intro b
          have hbs0 : blockSensitivity0 (restrictOn f S b) ≤ k - 1 := by
            rw [← hk]
            exact blockSensitivity0_restrictOn_le_pred hx₁ hS b
          have hc1 : cert1 (restrictOn f S b) ≤ cert1 f := cert1_restrictOn_le f S b
          have hlt : blockSensitivity0 (restrictOn f S b) < k := by omega
          exact le_trans (ih _ hlt (restrictOn f S b) rfl) (Nat.mul_le_mul hc1 hbs0)
        have hdt := dtDepth_le_add_of_restrictOn f S (cert1 f * (k - 1)) hbranch
        calc
          dtDepth f ≤ S.card + cert1 f * (k - 1) := hdt
          _ ≤ cert1 f + cert1 f * (k - 1) := Nat.add_le_add_right hS_le _
          _ = cert1 f * (1 + (k - 1)) := by ring
          _ = cert1 f * k := by
            congr 1
            omega
      · have hconst : ∀ x, f x = true := by
          intro x
          cases hx : f x
          · exact absurd ⟨x, hx⟩ h0
          · rfl
        rw [dtDepth_eq_zero_of_const true hconst]
        exact Nat.zero_le _
    · have hconst : ∀ x, f x = false := by
        intro x
        cases hx : f x
        · rfl
        · exact absurd ⟨x, hx⟩ h1
      rw [dtDepth_eq_zero_of_const false hconst]
      exact Nat.zero_le _

/-- `D(f) ≤ C(f) * bs(f)`. -/
theorem dtDepth_le_certComplexity_mul_blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ certComplexity f * blockSensitivity f :=
  le_trans (dtDepth_le_cert1_mul_blockSensitivity0 f)
    (Nat.mul_le_mul (cert1_le_certComplexity f) (blockSensitivity0_le_blockSensitivity f))

/-- Cubic bound in block sensitivity (Beals–Buhrman–Cleve–Mosca–de Wolf / Buhrman–de Wolf):
`D(f) ≤ bs(f)^3`. -/
theorem dtDepth_le_blockSensitivity_cube {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f ≤ blockSensitivity f ^ 3 := by
  calc
    dtDepth f ≤ certComplexity f * blockSensitivity f :=
      dtDepth_le_certComplexity_mul_blockSensitivity f
    _ ≤ blockSensitivity f ^ 2 * blockSensitivity f :=
      Nat.mul_le_mul_right _ (certComplexity_le_blockSensitivity_sq f)
    _ = blockSensitivity f ^ 3 := by ring

/-! ### 4. Multilinear Polynomial Representation and Real Degree `deg(f) ≤ D(f)` -/

/-- Embed `Bool` into `ℚ` as `false ↦ 0`, `true ↦ 1`. -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

@[simp]
lemma boolToRat_false : boolToRat false = 0 := rfl

@[simp]
lemma boolToRat_true : boolToRat true = 1 := rfl

/-- The support `{i | x i = true}` of a Boolean input `x`. -/
def boolSupport {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- The indicator input `ofSupport A : Fin n → Bool` with support `A`. -/
def ofSupport {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

@[simp]
lemma boolSupport_ofSupport {n : ℕ} (A : Finset (Fin n)) :
    boolSupport (ofSupport A) = A := by
  ext i
  simp [boolSupport, ofSupport]

@[simp]
lemma ofSupport_boolSupport {n : ℕ} (x : Fin n → Bool) :
    ofSupport (boolSupport x) = x := by
  funext i
  cases h : x i <;> simp [boolSupport, ofSupport, h]

/-- Evaluation of the multilinear monomial `∏_{i ∈ S} x_i` at `x : Fin n → Bool` over `ℚ`. -/
def monomialEval {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, boolToRat (x i)

lemma monomialEval_eq_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEval S x = if S ⊆ boolSupport x then 1 else 0 := by
  by_cases h : S ⊆ boolSupport x
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = true := (Finset.mem_filter.mp (h hi)).2
    simp [hxi]
  · rw [if_neg h]
    rw [Finset.subset_iff] at h
    push Not at h
    obtain ⟨i, hiS, hiNot⟩ := h
    apply Finset.prod_eq_zero hiS
    have hxi : x i = false := by
      cases hx : x i
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩) hiNot
    simp [hxi]

/-- Alternating sum over the powerset of a finite set `D`: equals `1` if `D = ∅` and `0` otherwise. -/
lemma sum_neg_one_pow_card_powerset {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ U ∈ D.powerset, (-1 : ℚ) ^ U.card = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ U ∈ s.powerset.image (insert a), (-1 : ℚ) ^ U.card =
            - ∑ U ∈ s.powerset, (-1 : ℚ) ^ U.card := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, pow_succ]
          ring
        · intro U hU V hV hUV
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
          have := congrArg (fun W => W.erase a) hUV
          simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
      rw [himg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro U hUs hUimg
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hUimg
      exact ha (Finset.mem_powerset.mp hUs (Finset.mem_insert_self a V))

/-- Exact Möbius-inversion multilinear coefficient of `f` at monomial `S` over `ℚ`. -/
def multilinearCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * boolToRat (f (ofSupport T))

/-- Helper: Möbius inversion identity for an arbitrary function `g : Finset (Fin n) → ℚ`. -/
lemma sum_powerset_mobius {n : ℕ} (g : Finset (Fin n) → ℚ) (A : Finset (Fin n)) :
    ∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * g T = g A := by
  have h1 :
      ∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * g T =
        ∑ S ∈ A.powerset, ∑ T ∈ A.powerset,
          if T ⊆ S then (-1 : ℚ) ^ (S.card - T.card) * g T else 0 := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS => ⟨Finset.Subset.trans hTS (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
  rw [h1, Finset.sum_comm]
  have h2 :
      ∀ T ∈ A.powerset,
        (∑ S ∈ A.powerset, if T ⊆ S then (-1 : ℚ) ^ (S.card - T.card) * g T else 0) =
          if T = A then g A else 0 := by
    intro T hT
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij :
        ∑ S ∈ A.powerset.filter (fun S => T ⊆ S), (-1 : ℚ) ^ (S.card - T.card) =
          ∑ U ∈ (A \ T).powerset, (-1 : ℚ) ^ U.card := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
          (Finset.Subset.refl T)
      · intro S₁ hS₁ S₂ hS₂ heq
        have hT₁ : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have hT₂ : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.sdiff_union_of_subset hT₁, ← Finset.sdiff_union_of_subset hT₂, heq]
      · intro U hU
        have hUsub : U ⊆ A \ T := Finset.mem_powerset.mp hU
        refine ⟨U ∪ T, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_right⟩
          exact Finset.union_subset (Finset.Subset.trans hUsub Finset.sdiff_subset) hTA
        · have hdisj : Disjoint U T := Disjoint.mono_left hUsub Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro S hS
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hS).2]
    rw [hbij, sum_neg_one_pow_card_powerset]
    by_cases hEq : T = A
    · subst hEq; simp
    · have hne : A \ T ≠ ∅ := by
        intro hempty
        exact hEq (Finset.Subset.antisymm hTA (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      simp [hEq, hne]
  rw [Finset.sum_congr rfl h2]
  simp

/-- Dual Möbius inversion: recovering coefficients `c S` from their powerset sums. -/
lemma mobius_of_sum_powerset {n : ℕ} (c : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * (∑ R ∈ T.powerset, c R) = c S := by
  have h1 :
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S.card - T.card) * (∑ R ∈ T.powerset, c R) =
        ∑ T ∈ S.powerset, ∑ R ∈ S.powerset,
          if R ⊆ T then (-1 : ℚ) ^ (S.card - T.card) * c R else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext R
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hRT => ⟨Finset.Subset.trans hRT (Finset.mem_powerset.mp hT), hRT⟩, fun h => h.2⟩
  rw [h1, Finset.sum_comm]
  have h2 :
      ∀ R ∈ S.powerset,
        (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℚ) ^ (S.card - T.card) * c R else 0) =
          if R = S then c S else 0 := by
    intro R hR
    have hRS : R ⊆ S := Finset.mem_powerset.mp hR
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij :
        ∑ T ∈ S.powerset.filter (fun T => R ⊆ T), (-1 : ℚ) ^ (S.card - T.card) =
          ∑ V ∈ (S \ R).powerset, (-1 : ℚ) ^ V.card := by
      refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl S) (Finset.mem_filter.mp hT).2
      · intro T₁ hT₁ T₂ hT₂ heq
        have hT₁S : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
        have hT₂S : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
        rw [← Finset.sdiff_sdiff_eq_self hT₁S, ← Finset.sdiff_sdiff_eq_self hT₂S, heq]
      · intro V hV
        have hVsub : V ⊆ S \ R := Finset.mem_powerset.mp hV
        have hVS : V ⊆ S := Finset.Subset.trans hVsub Finset.sdiff_subset
        refine ⟨S \ V, ?_, Finset.sdiff_sdiff_eq_self hVS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro i hiR
        refine Finset.mem_sdiff.mpr ⟨hRS hiR, ?_⟩
        intro hiV
        exact (Finset.mem_sdiff.mp (hVsub hiV)).2 hiR
      · intro T hT
        rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
    rw [hbij, sum_neg_one_pow_card_powerset]
    by_cases hEq : R = S
    · subst hEq; simp
    · have hne : S \ R ≠ ∅ := by
        intro hempty
        exact hEq (Finset.Subset.antisymm hRS (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      simp [hEq, hne]
  rw [Finset.sum_congr rfl h2]
  simp

/-- Exact multilinear polynomial evaluation identity over `ℚ`. -/
theorem multilinear_eval_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), multilinearCoeff f S * monomialEval S x = boolToRat (f x) := by
  have hrew :
      ∑ S : Finset (Fin n), multilinearCoeff f S * monomialEval S x =
        ∑ S ∈ (boolSupport x).powerset, multilinearCoeff f S := by
    calc
      ∑ S : Finset (Fin n), multilinearCoeff f S * monomialEval S x
          = ∑ S : Finset (Fin n), if S ⊆ boolSupport x then multilinearCoeff f S else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [monomialEval_eq_ite]
            split_ifs <;> ring
      _ = ∑ S ∈ Finset.univ.filter (fun S => S ⊆ boolSupport x), multilinearCoeff f S := by
            rw [Finset.sum_filter]
      _ = ∑ S ∈ (boolSupport x).powerset, multilinearCoeff f S := by
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext S
            simp
  rw [hrew]
  unfold multilinearCoeff
  rw [sum_powerset_mobius (fun T => boolToRat (f (ofSupport T))) (boolSupport x),
    ofSupport_boolSupport]

/-- Uniqueness of the multilinear representation of a Boolean function over `ℚ`. -/
theorem multilinearCoeff_unique {n : ℕ} (f : (Fin n → Bool) → Bool)
    (c : Finset (Fin n) → ℚ)
    (hc : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), c S * monomialEval S x = boolToRat (f x)) :
    ∀ S : Finset (Fin n), c S = multilinearCoeff f S := by
  intro S
  have hval : ∀ T : Finset (Fin n), boolToRat (f (ofSupport T)) = ∑ R ∈ T.powerset, c R := by
    intro T
    rw [← hc (ofSupport T)]
    calc
      ∑ R : Finset (Fin n), c R * monomialEval R (ofSupport T)
          = ∑ R : Finset (Fin n), if R ⊆ T then c R else 0 := by
            refine Finset.sum_congr rfl fun R _ => ?_
            rw [monomialEval_eq_ite, boolSupport_ofSupport]
            split_ifs <;> ring
      _ = ∑ R ∈ Finset.univ.filter (fun R => R ⊆ T), c R := by rw [Finset.sum_filter]
      _ = ∑ R ∈ T.powerset, c R := by
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext R
            simp
  unfold multilinearCoeff
  simp_rw [hval]
  exact (mobius_of_sum_powerset c S).symm

/-- The real multilinear degree `deg(f)` of a Boolean function `f` over `ℚ`. -/
def realDegree {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun S => multilinearCoeff f S ≠ 0)).sup Finset.card

lemma realDegree_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : realDegree f ≤ n :=
  Finset.sup_le fun S _ => by simpa using Finset.card_le_univ S

lemma card_le_realDegree {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hS : multilinearCoeff f S ≠ 0) :
    S.card ≤ realDegree f :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Combine two multilinear polynomials `c0`, `c1` across a query on coordinate `i`:
represents `(1 - x_i) P_0(x) + x_i P_1(x)` on `{0, 1}^n`. -/
def queryPolyCoeff {n : ℕ} (i : Fin n) (c0 c1 : Finset (Fin n) → ℚ)
    (R : Finset (Fin n)) : ℚ :=
  if i ∈ R then c1 R + (c1 (R.erase i) - c0 (R.erase i)) else c0 R

lemma sum_queryPolyCoeff_eval {n : ℕ} (i : Fin n) (c0 c1 : Finset (Fin n) → ℚ)
    (x : Fin n → Bool) :
    ∑ R : Finset (Fin n), queryPolyCoeff i c0 c1 R * monomialEval R x =
      if x i then ∑ R : Finset (Fin n), c1 R * monomialEval R x
      else ∑ R : Finset (Fin n), c0 R * monomialEval R x := by
  have hsplit : ∀ (c : Finset (Fin n) → ℚ),
      ∑ R : Finset (Fin n), c R * monomialEval R x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
          (c S * monomialEval S x + c (insert i S) * monomialEval (insert i S) x) := by
    intro c
    rw [Finset.sum_add_distrib]
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset (Fin n))) (fun S => i ∉ S)
      (fun R => c R * monomialEval R x)).symm
    rw [hpart]
    congr 1
    refine Finset.sum_bij (fun R _ => R.erase i) ?_ ?_ ?_ ?_
    · intro R _
      simp
    · intro R₁ hR₁ R₂ hR₂ heq
      have hi₁ : i ∈ R₁ := by simpa using (Finset.mem_filter.mp hR₁).2
      have hi₂ : i ∈ R₂ := by simpa using (Finset.mem_filter.mp hR₂).2
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · intro S hS
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨insert i S, by simp, Finset.erase_insert hiS⟩
    · intro R hR
      have hiR : i ∈ R := by simpa using (Finset.mem_filter.mp hR).2
      rw [Finset.insert_erase hiR]
  rw [hsplit (queryPolyCoeff i c0 c1)]
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsplit c0]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hm0 : monomialEval (insert i S) x = 0 := by
      unfold monomialEval
      rw [Finset.prod_insert hiS, hxi]
      simp
    simp [queryPolyCoeff, hiS, hm0]
  · simp only [↓reduceIte]
    rw [hsplit c1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hm1 : monomialEval (insert i S) x = monomialEval S x := by
      unfold monomialEval
      rw [Finset.prod_insert hiS, hxi]
      simp
    simp only [queryPolyCoeff, hiS, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hiS,
      hm1]
    ring

/-- Multilinear coefficients extracted directly from a decision tree `T`. -/
def QueryTree.polyCoeff {n : ℕ} : QueryTree n → Finset (Fin n) → ℚ
  | .leaf b, R => if R = ∅ then boolToRat b else 0
  | .query i t0 t1, R => queryPolyCoeff i t0.polyCoeff t1.polyCoeff R

lemma QueryTree.polyCoeff_eval {n : ℕ} (T : QueryTree n) (x : Fin n → Bool) :
    ∑ R : Finset (Fin n), T.polyCoeff R * monomialEval R x = boolToRat (T.eval x) := by
  induction T with
  | leaf b =>
    have : ∀ R : Finset (Fin n),
        (if R = ∅ then boolToRat b else 0) * monomialEval R x =
          if R = ∅ then boolToRat b else 0 := by
      intro R
      by_cases hR : R = ∅
      · subst hR; simp [monomialEval]
      · simp [hR]
    simp [QueryTree.polyCoeff, QueryTree.eval, this]
  | query i t0 t1 ih0 ih1 =>
    simp only [QueryTree.polyCoeff, QueryTree.eval]
    rw [sum_queryPolyCoeff_eval, ih0, ih1]
    cases x i <;> rfl

lemma QueryTree.polyCoeff_card_le_depth {n : ℕ} (T : QueryTree n) {R : Finset (Fin n)}
    (hR : T.polyCoeff R ≠ 0) :
    R.card ≤ T.depth := by
  induction T generalizing R with
  | leaf b =>
    simp only [QueryTree.polyCoeff] at hR
    by_cases hE : R = ∅
    · subst hE; simp [QueryTree.depth]
    · simp [hE] at hR
  | query i t0 t1 ih0 ih1 =>
    simp only [QueryTree.polyCoeff, queryPolyCoeff] at hR
    simp only [QueryTree.depth]
    by_cases hiR : i ∈ R
    · rw [if_pos hiR] at hR
      by_cases h1 : t1.polyCoeff R ≠ 0
      · have := ih1 h1; omega
      · by_cases h2 : t1.polyCoeff (R.erase i) ≠ 0
        · have := ih1 h2
          have hcard := Finset.card_erase_add_one hiR
          omega
        · by_cases h3 : t0.polyCoeff (R.erase i) ≠ 0
          · have := ih0 h3
            have hcard := Finset.card_erase_add_one hiR
            omega
          · push Not at h1 h2 h3
            simp [h1, h2, h3] at hR
    · rw [if_neg hiR] at hR
      have := ih0 hR
      omega

/-- The real multilinear degree of `f` is bounded above by its deterministic query complexity:
`deg(f) ≤ D(f)`. -/
theorem realDegree_le_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    realDegree f ≤ dtDepth f := by
  obtain ⟨T, hT, hTd⟩ := exists_queryTree_dtDepth f
  have huniq : ∀ S, T.polyCoeff S = multilinearCoeff f S :=
    multilinearCoeff_unique f T.polyCoeff (fun x => by rw [T.polyCoeff_eval, hT x])
  refine le_trans ?_ hTd
  refine Finset.sup_le fun S hS => ?_
  have hne : T.polyCoeff S ≠ 0 := by
    rw [huniq S]
    exact (Finset.mem_filter.mp hS).2
  exact T.polyCoeff_card_le_depth hne

/-! ### 5. Exact Benchmarks: `OR_n`, `AND_n`, and `PARITY_n` -/

/-- The `n`-bit logical OR function. -/
def orFunc (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- The `n`-bit logical AND function. -/
def andFunc (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- The `n`-bit parity (XOR) function. -/
def parityFunc (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((boolSupport x).card % 2 = 1)

/-- Binomial-type expansion of `∏_{i ∈ U} (1 + a * x_i)` into multilinear monomials. -/
lemma prod_one_add_mul_boolToRat {n : ℕ} (a : ℚ) (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∏ i ∈ U, (1 + a * boolToRat (x i)) =
      ∑ S ∈ U.powerset, a ^ S.card * monomialEval S x := by
  induction U using Finset.induction_on with
  | empty => simp [monomialEval]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ S ∈ s.powerset.image (insert i), a ^ S.card * monomialEval S x =
            a * boolToRat (x i) * ∑ S ∈ s.powerset, a ^ S.card * monomialEval S x := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hiS, pow_succ]
          unfold monomialEval
          rw [Finset.prod_insert hiS]
          ring
        · intro U hU V hV hUV
          have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
          have hiV : i ∉ V := fun h => hi (Finset.mem_powerset.mp hV h)
          have := congrArg (fun W => W.erase i) hUV
          simpa [Finset.erase_insert hiU, Finset.erase_insert hiV] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro U hUs hUimg
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hUimg
      exact hi (Finset.mem_powerset.mp hUs (Finset.mem_insert_self i V))

/-! #### Exact Complexity Measures for `OR_n` -/

theorem sensitivity_orFunc (n : ℕ) : sensitivity (orFunc n) = n := by
  apply le_antisymm
  · exact le_trans (sensitivity_le_blockSensitivity _)
      (le_trans (blockSensitivity_le_certComplexity _)
        (le_trans (certComplexity_le_dtDepth _) (dtDepth_le_n _)))
  · have hall : sensitiveCoords (orFunc n) (fun _ => false) = Finset.univ := by
      ext i
      simp only [sensitiveCoords, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h0 : orFunc n (fun _ => false) = false := by simp [orFunc]
      have h1 : orFunc n (flipBit (fun _ => false) i) = true := by
        simp only [orFunc, decide_eq_true_eq]
        exact ⟨i, by simp⟩
      rw [h0, h1]
      decide
    have hsat : sensitivityAt (orFunc n) (fun _ => false) = n := by
      simp [sensitivityAt, hall]
    have hle := sensitivityAt_le_sensitivity (orFunc n) (fun _ => false)
    rwa [hsat] at hle

theorem blockSensitivity_orFunc (n : ℕ) : blockSensitivity (orFunc n) = n := by
  apply le_antisymm
  · exact le_trans (blockSensitivity_le_certComplexity _)
      (le_trans (certComplexity_le_dtDepth _) (dtDepth_le_n _))
  · have h := sensitivity_le_blockSensitivity (orFunc n)
    rwa [sensitivity_orFunc] at h

theorem certComplexity_orFunc (n : ℕ) : certComplexity (orFunc n) = n := by
  apply le_antisymm
  · exact le_trans (certComplexity_le_dtDepth _) (dtDepth_le_n _)
  · have h := blockSensitivity_le_certComplexity (orFunc n)
    rwa [blockSensitivity_orFunc] at h

theorem dtDepth_orFunc (n : ℕ) : dtDepth (orFunc n) = n := by
  apply le_antisymm
  · exact dtDepth_le_n _
  · have h := certComplexity_le_dtDepth (orFunc n)
    rwa [certComplexity_orFunc] at h

theorem multilinearCoeff_orFunc (n : ℕ) (S : Finset (Fin n)) :
    multilinearCoeff (orFunc n) S = if S = ∅ then 0 else -((-1 : ℚ) ^ S.card) := by
  symm
  refine multilinearCoeff_unique (orFunc n)
    (fun S => if S = ∅ then 0 else -((-1 : ℚ) ^ S.card)) ?_ S
  intro x
  have hprod : ∏ i : Fin n, (1 + (-1 : ℚ) * boolToRat (x i)) = 1 - boolToRat (orFunc n x) := by
    by_cases hex : ∃ i : Fin n, x i = true
    · obtain ⟨i, hi⟩ := hex
      have hor : orFunc n x = true := by
        simp only [orFunc, decide_eq_true_eq]
        exact ⟨i, hi⟩
      rw [hor, boolToRat_true, sub_self]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · push Not at hex
      have hfalse : ∀ i : Fin n, x i = false := fun i => by
        cases h : x i
        · rfl
        · exact absurd h (hex i)
      have hor : orFunc n x = false := by simp [orFunc, hfalse]
      rw [hor, boolToRat_false, sub_zero]
      exact Finset.prod_eq_one fun i _ => by simp [hfalse i]
  have hexp := prod_one_add_mul_boolToRat (-1 : ℚ) (Finset.univ : Finset (Fin n)) x
  rw [Finset.powerset_univ] at hexp
  have hsum :
      ∑ S : Finset (Fin n),
          (if S = ∅ then (0 : ℚ) else -((-1 : ℚ) ^ S.card)) * monomialEval S x =
        1 - ∑ S : Finset (Fin n), (-1 : ℚ) ^ S.card * monomialEval S x := by
    have h0 :
        (1 : ℚ) = ∑ S : Finset (Fin n), if S = ∅ then (-1 : ℚ) ^ S.card * monomialEval S x else 0 := by
      simp [monomialEval]
    rw [h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [monomialEval]
    · simp [hS]
  rw [hsum, ← hexp, hprod]
  ring

theorem realDegree_orFunc (n : ℕ) : realDegree (orFunc n) = n := by
  cases n with
  | zero => exact Nat.eq_zero_of_le_zero (realDegree_le_n (orFunc 0))
  | succ k =>
    apply le_antisymm (realDegree_le_n _)
    have hne : multilinearCoeff (orFunc (k + 1)) Finset.univ ≠ 0 := by
      rw [multilinearCoeff_orFunc]
      have huniv : (Finset.univ : Finset (Fin (k + 1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
      rw [if_neg huniv]
      exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    simpa using card_le_realDegree hne

/-! #### Exact Complexity Measures for `AND_n` -/

theorem sensitivity_andFunc (n : ℕ) : sensitivity (andFunc n) = n := by
  apply le_antisymm
  · exact le_trans (sensitivity_le_blockSensitivity _)
      (le_trans (blockSensitivity_le_certComplexity _)
        (le_trans (certComplexity_le_dtDepth _) (dtDepth_le_n _)))
  · have hall : sensitiveCoords (andFunc n) (fun _ => true) = Finset.univ := by
      ext i
      simp only [sensitiveCoords, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 : andFunc n (fun _ => true) = true := by simp [andFunc]
      have h0 : andFunc n (flipBit (fun _ => true) i) = false := by
        simp only [andFunc, decide_eq_false_iff_not]
        push Not
        exact ⟨i, by simp⟩
      rw [h1, h0]
      decide
    have hsat : sensitivityAt (andFunc n) (fun _ => true) = n := by
      simp [sensitivityAt, hall]
    have hle := sensitivityAt_le_sensitivity (andFunc n) (fun _ => true)
    rwa [hsat] at hle

theorem dtDepth_andFunc (n : ℕ) : dtDepth (andFunc n) = n := by
  apply le_antisymm (dtDepth_le_n _)
  have h := le_trans (sensitivity_le_blockSensitivity (andFunc n))
    (le_trans (blockSensitivity_le_certComplexity _) (certComplexity_le_dtDepth _))
  rwa [sensitivity_andFunc] at h

theorem multilinearCoeff_andFunc (n : ℕ) (S : Finset (Fin n)) :
    multilinearCoeff (andFunc n) S = if S = Finset.univ then 1 else 0 := by
  symm
  refine multilinearCoeff_unique (andFunc n) (fun S => if S = Finset.univ then 1 else 0) ?_ S
  intro x
  have hsum :
      ∑ S : Finset (Fin n), (if S = Finset.univ then (1 : ℚ) else 0) * monomialEval S x =
        monomialEval Finset.univ x := by
    simp
  rw [hsum, monomialEval_eq_ite]
  by_cases hall : ∀ i : Fin n, x i = true
  · have hsub : (Finset.univ : Finset (Fin n)) ⊆ boolSupport x := fun i _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i⟩
    simp [andFunc, hall, hsub]
  · have hnsub : ¬ (Finset.univ : Finset (Fin n)) ⊆ boolSupport x := fun hsub =>
      hall fun i => (Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2
    simp [andFunc, hall, hnsub]

theorem realDegree_andFunc (n : ℕ) : realDegree (andFunc n) = n := by
  apply le_antisymm (realDegree_le_n _)
  have hne : multilinearCoeff (andFunc n) Finset.univ ≠ 0 := by
    rw [multilinearCoeff_andFunc]
    simp
  simpa using card_le_realDegree hne

/-! #### Exact Complexity Measures for `PARITY_n` -/

theorem sensitivity_parityFunc (n : ℕ) : sensitivity (parityFunc n) = n := by
  apply le_antisymm
  · exact le_trans (sensitivity_le_blockSensitivity _)
      (le_trans (blockSensitivity_le_certComplexity _)
        (le_trans (certComplexity_le_dtDepth _) (dtDepth_le_n _)))
  · have hall : sensitiveCoords (parityFunc n) (fun _ => false) = Finset.univ := by
      ext i
      simp only [sensitiveCoords, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h0 : boolSupport (fun _ : Fin n => false) = ∅ := by
        ext j; simp [boolSupport]
      have h1 : boolSupport (flipBit (fun _ : Fin n => false) i) = {i} := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [boolSupport]
        · simp [boolSupport, flipBit, hji]
      simp [parityFunc, h0, h1]
    have hsat : sensitivityAt (parityFunc n) (fun _ => false) = n := by
      simp [sensitivityAt, hall]
    have hle := sensitivityAt_le_sensitivity (parityFunc n) (fun _ => false)
    rwa [hsat] at hle

theorem dtDepth_parityFunc (n : ℕ) : dtDepth (parityFunc n) = n := by
  apply le_antisymm (dtDepth_le_n _)
  have h := le_trans (sensitivity_le_blockSensitivity (parityFunc n))
    (le_trans (blockSensitivity_le_certComplexity _) (certComplexity_le_dtDepth _))
  rwa [sensitivity_parityFunc] at h

theorem multilinearCoeff_parityFunc (n : ℕ) (S : Finset (Fin n)) :
    multilinearCoeff (parityFunc n) S = if S = ∅ then 0 else -((-2 : ℚ) ^ S.card) / 2 := by
  symm
  refine multilinearCoeff_unique (parityFunc n)
    (fun S => if S = ∅ then 0 else -((-2 : ℚ) ^ S.card) / 2) ?_ S
  intro x
  have hprod :
      ∏ i : Fin n, (1 + (-2 : ℚ) * boolToRat (x i)) = 1 - 2 * boolToRat (parityFunc n x) := by
    have hfac :
        ∏ i : Fin n, (1 + (-2 : ℚ) * boolToRat (x i)) = (-1 : ℚ) ^ (boolSupport x).card := by
      calc
        ∏ i : Fin n, (1 + (-2 : ℚ) * boolToRat (x i))
            = ∏ i : Fin n, if i ∈ boolSupport x then (-1 : ℚ) else 1 := by
              refine Finset.prod_congr rfl fun i _ => ?_
              cases hxi : x i
              · simp [boolSupport, hxi]
              · simp [boolSupport, hxi]; ring
        _ = ∏ _i ∈ boolSupport x, (-1 : ℚ) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              congr 1
              ext i
              simp
        _ = (-1 : ℚ) ^ (boolSupport x).card := by simp
    rw [hfac]
    unfold parityFunc
    rcases Nat.mod_two_eq_zero_or_one (boolSupport x).card with heven | hodd
    · have h2 : Even (boolSupport x).card := Nat.even_iff.mpr heven
      rw [h2.neg_one_pow]
      simp [heven]
    · have h2 : Odd (boolSupport x).card := Nat.odd_iff.mpr hodd
      rw [h2.neg_one_pow]
      simp [hodd]
      ring
  have hexp := prod_one_add_mul_boolToRat (-2 : ℚ) (Finset.univ : Finset (Fin n)) x
  rw [Finset.powerset_univ] at hexp
  have hsum :
      ∑ S : Finset (Fin n),
          (if S = ∅ then (0 : ℚ) else -((-2 : ℚ) ^ S.card) / 2) * monomialEval S x =
        (1 - ∑ S : Finset (Fin n), (-2 : ℚ) ^ S.card * monomialEval S x) / 2 := by
    have h0 :
        (1 : ℚ) = ∑ S : Finset (Fin n), if S = ∅ then (-2 : ℚ) ^ S.card * monomialEval S x else 0 := by
      simp [monomialEval]
    rw [h0, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [monomialEval]
    · simp [hS]; ring
  rw [hsum, ← hexp, hprod]
  ring

theorem realDegree_parityFunc (n : ℕ) : realDegree (parityFunc n) = n := by
  cases n with
  | zero => exact Nat.eq_zero_of_le_zero (realDegree_le_n (parityFunc 0))
  | succ k =>
    apply le_antisymm (realDegree_le_n _)
    have hne : multilinearCoeff (parityFunc (k + 1)) Finset.univ ≠ 0 := by
      rw [multilinearCoeff_parityFunc]
      have huniv : (Finset.univ : Finset (Fin (k + 1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
      rw [if_neg huniv]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (by norm_num)
    simpa using card_le_realDegree hne

end ComplexityTheory
