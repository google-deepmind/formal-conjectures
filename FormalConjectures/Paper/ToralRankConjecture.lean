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

public import FormalConjecturesUtil

/-!
# Halperin's toral rank conjecture

Halperin conjectured that if an $r$-torus acts almost freely on a finite CW complex $X$, then
$\dim_{\mathbb{Q}} H^*(X; \mathbb{Q}) \ge 2^r$. The bound is sharp: $T^r$ acts freely on itself and
$\dim_{\mathbb{Q}} H^*(T^r; \mathbb{Q}) = 2^r$. The same total dimension holds for $(S^{2m+1})^r$.
The conjecture is known for $r \le 3$, for hard Lefschetz, Kähler, and co-Kähler manifolds, and
for formal orbit spaces. Puppe and Allday–Puppe proved the linear bound $2r$, and Amann proved
$2(r + \lfloor r/3 \rfloor)$. The case $r \ge 4$ remains open. This statement is distinct from
Halperin's conjecture on the collapse of the rational Serre spectral sequence.

*References:*
* S. Halperin, *Rational homotopy and torus actions*, Aspects of Topology, LMS Lecture Note
  Series 93, Cambridge Univ. Press, 1985, pp. 293–306, Problem 1.4.
* M. Amann, *A bound on the toral rank*, 2012.
* M. Amann and L. Kennard, 2014.
* M. Franz, *J. Math. Pures Appl.* 173 (2023), 1–31.
-/

@[expose] public section

namespace ToralRankConjecture

/-- The compact torus $T^r = (S^1)^r$. -/
abbrev Torus (r : ℕ) := Fin r → Circle

/-- An action is almost free when every stabilizer is finite. -/
def IsAlmostFreeAction {G X : Type*} [Group G] [MulAction G X] : Prop :=
  ∀ x : X, (MulAction.stabilizer G x : Set G).Finite

/-- The sum of Betti numbers through degree `topDim`. -/
def totalBetti (b : ℕ → ℕ) (topDim : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (topDim + 1), b k

/-- The geometric standard $n$-simplex. -/
abbrev GeometricSimplex (n : ℕ) :=
  {x : Fin (n + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The index of `j ≠ i` after deleting the coordinate `i`. -/
def skipPred (n : ℕ) (i j : Fin (n + 2)) (hj : j ≠ i) : Fin (n + 1) :=
  if h : j < i then
    j.castPred (Fin.ne_last_of_lt (h.trans_le i.le_last))
  else
    j.pred (Fin.ne_zero_of_lt (lt_of_le_of_ne (le_of_not_gt h) hj.symm))

@[category test, AMS 55 57]
lemma skipPred_succAbove (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    skipPred n i (i.succAbove k) (Fin.succAbove_ne i k) = k := by
  unfold skipPred
  by_cases hlt : k.castSucc < i
  · have hsucc : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k hlt
    have hlt' : i.succAbove k < i := by simpa [hsucc] using hlt
    rw [dite_eq_left hlt']
    apply Fin.ext
    simp [hsucc, Fin.castPred, Fin.castSucc]
  · have hsucc : i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k (le_of_not_gt hlt)
    have hnlt : ¬ i.succAbove k < i := by
      intro hlt2
      have hle : i ≤ k.castSucc := le_of_not_gt hlt
      have : k.succ < i := by simpa [hsucc] using hlt2
      have h1 : k.1 + 1 < i.1 := this
      have h2 : i.1 ≤ k.1 := hle
      omega
    rw [dite_eq_right hnlt]
    apply Fin.ext
    simp [hsucc, Fin.pred, Fin.succ]

/-- The coordinate of a face, obtained by inserting a zero at `i`. -/
def faceCoord (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) (j : Fin (n + 2)) : ℝ :=
  if h : j = i then 0 else x (skipPred n i j h)

@[category test, AMS 55 57]
lemma faceCoord_succAbove (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    faceCoord n i x (i.succAbove k) = x k := by
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  simp [faceCoord, hne, skipPred_succAbove]

@[category test, AMS 55 57]
lemma faceCoord_self (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    faceCoord n i x i = 0 := by
  simp [faceCoord]

@[category test, AMS 55 57]
lemma faceCoord_nonneg {n : ℕ} {i : Fin (n + 2)} {x : Fin (n + 1) → ℝ}
    (hx : ∀ k, 0 ≤ x k) (j : Fin (n + 2)) : 0 ≤ faceCoord n i x j := by
  unfold faceCoord
  split_ifs <;> simp [hx]

@[category test, AMS 55 57]
lemma sum_faceCoord (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    ∑ j, faceCoord n i x j = ∑ k, x k := by
  rw [Fin.sum_univ_succAbove (fun j => faceCoord n i x j) i, faceCoord_self]
  simp [faceCoord_succAbove]

@[category test, AMS 55 57]
lemma continuous_faceCoord (n : ℕ) (i : Fin (n + 2)) : Continuous (faceCoord n i) := by
  refine continuous_pi fun j => ?_
  unfold faceCoord
  split_ifs <;> fun_prop

/-- The `i`-th face of the geometric simplex. -/
def face (n : ℕ) (i : Fin (n + 2)) (x : GeometricSimplex n) : GeometricSimplex (n + 1) :=
  ⟨faceCoord n i x.1, faceCoord_nonneg x.2.1, by rw [sum_faceCoord, x.2.2]⟩

@[category test, AMS 55 57]
lemma continuous_face (n : ℕ) (i : Fin (n + 2)) : Continuous (face n i) :=
  Continuous.subtype_mk ((continuous_faceCoord n i).comp continuous_subtype_val) _

@[category test, AMS 55 57]
lemma face_succAbove (n : ℕ) (i : Fin (n + 2)) (x : GeometricSimplex n) (k : Fin (n + 1)) :
    (face n i x).1 (i.succAbove k) = x.1 k :=
  faceCoord_succAbove n i x.1 k

@[category test, AMS 55 57]
lemma face_self (n : ℕ) (i : Fin (n + 2)) (x : GeometricSimplex n) : (face n i x).1 i = 0 :=
  faceCoord_self n i x.1

@[category test, AMS 55 57]
lemma skipPred_eq_of_succAbove {n : ℕ} {i j : Fin (n + 2)} {k : Fin (n + 1)}
    (hj : j ≠ i) (h : i.succAbove k = j) : skipPred n i j hj = k := by
  subst h
  exact skipPred_succAbove n i k

@[category test, AMS 55 57]
lemma succAbove_skipPred {n : ℕ} {i j : Fin (n + 2)} (hj : j ≠ i) :
    i.succAbove (skipPred n i j hj) = j := by
  unfold skipPred
  split_ifs with hlt
  · exact Fin.succAbove_castPred_of_lt i j hlt
  · exact Fin.succAbove_pred_of_lt i j (lt_of_le_of_ne (le_of_not_gt hlt) hj.symm)

/-- Every coordinate is the omitted face index or lies in the image of `succAbove`. -/
@[category test, AMS 55 57]
lemma eq_or_succAbove {n : ℕ} (i k : Fin (n + 2)) :
    k = i ∨ ∃ m, i.succAbove m = k := by
  by_cases hk : k = i
  · exact Or.inl hk
  · exact Or.inr ⟨skipPred n i k hk, succAbove_skipPred hk⟩

/-- The simplicial face identity. -/
@[category test, AMS 55 57]
lemma face_face {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 3)) (x : GeometricSimplex n) :
    face (n + 1) b (face n a x) =
      face (n + 1) (b.succAbove a) (face n (a.predAbove b) x) := by
  apply Subtype.ext
  funext k
  have hleft_b : (face (n + 1) b (face n a x)).1 b = 0 := face_self _ _ _
  have hleft_hole : (face (n + 1) b (face n a x)).1 (b.succAbove a) = 0 := by
    rw [face_succAbove, face_self]
  have hleft_emb (m : Fin (n + 1)) :
      (face (n + 1) b (face n a x)).1 (b.succAbove (a.succAbove m)) = x.1 m := by
    rw [face_succAbove, face_succAbove]
  have hright_hole :
      (face (n + 1) (b.succAbove a) (face n (a.predAbove b) x)).1 (b.succAbove a) = 0 :=
    face_self _ _ _
  have hright_emb (m : Fin (n + 1)) :
      (face (n + 1) (b.succAbove a) (face n (a.predAbove b) x)).1
        (b.succAbove (a.succAbove m)) = x.1 m := by
    rw [← Fin.succAbove_succAbove_succAbove_predAbove b a m, face_succAbove, face_succAbove]
  have hright_b :
      (face (n + 1) (b.succAbove a) (face n (a.predAbove b) x)).1 b = 0 := by
    have hb : b ≠ b.succAbove a := Fin.ne_succAbove b a
    -- `b` is the image of `a.predAbove b` under the right-hand face embedding.
    have himage : (b.succAbove a).succAbove (a.predAbove b) = b :=
      Fin.succAbove_succAbove_predAbove b a
    have hval :
        (face (n + 1) (b.succAbove a) (face n (a.predAbove b) x)).1
          ((b.succAbove a).succAbove (a.predAbove b)) = 0 :=
      (face_succAbove (n + 1) (b.succAbove a) (face n (a.predAbove b) x) (a.predAbove b)).trans
        (face_self n (a.predAbove b) x)
    simpa [himage] using hval
  rcases eq_or_succAbove b k with hk | ⟨t, ht⟩
  · subst hk
    rw [hleft_b, hright_b]
  · subst ht
    rcases eq_or_succAbove a t with ht | ⟨m, hm⟩
    · subst ht
      rw [hleft_hole, hright_hole]
    · subst hm
      rw [hleft_emb, hright_emb]

/-- A singular `n`-simplex in `X`. -/
abbrev SingularSimplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(GeometricSimplex n, X)

/-- Rational singular cochains. -/
abbrev Cochain (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  SingularSimplex X n → ℚ

/-- The singular coboundary. -/
def coboundary {X : Type*} [TopologicalSpace X] {n : ℕ} (φ : Cochain X n) :
    Cochain X (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), ((-1 : ℚ) ^ (i : ℕ)) * φ (σ.comp ⟨face n i, continuous_face n i⟩)

@[category test, AMS 55 57]
lemma coboundary_add {X : Type*} [TopologicalSpace X] {n : ℕ} (φ ψ : Cochain X n) :
    coboundary (φ + ψ) = coboundary φ + coboundary ψ := by
  ext σ
  simp [coboundary, Finset.sum_add_distrib, mul_add]

@[category test, AMS 55 57]
lemma coboundary_smul {X : Type*} [TopologicalSpace X] {n : ℕ} (c : ℚ) (φ : Cochain X n) :
    coboundary (c • φ) = c • coboundary φ := by
  ext σ
  simp [coboundary, Finset.mul_sum, mul_left_comm]

/-- The coboundary as a linear map. -/
def coboundaryLM (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Cochain X n →ₗ[ℚ] Cochain X (n + 1) where
  toFun := coboundary
  map_add' := coboundary_add
  map_smul' := coboundary_smul

@[category test, AMS 55 57]
lemma face_comp_face {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : SingularSimplex X (n + 2)) (a : Fin (n + 2)) (b : Fin (n + 3)) :
    (σ.comp ⟨face (n + 1) b, continuous_face (n + 1) b⟩).comp
        ⟨face n a, continuous_face n a⟩ =
      (σ.comp ⟨face (n + 1) (b.succAbove a), continuous_face (n + 1) (b.succAbove a)⟩).comp
        ⟨face n (a.predAbove b), continuous_face n (a.predAbove b)⟩ := by
  ext x
  exact congrArg σ (face_face a b x)

@[category test, AMS 55 57]
lemma sign_swap {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 3)) :
    ((-1 : ℚ) ^ (b.succAbove a : ℕ)) * ((-1 : ℚ) ^ (a.predAbove b : ℕ)) =
      - (((-1 : ℚ) ^ (b : ℕ)) * ((-1 : ℚ) ^ (a : ℕ))) := by
  by_cases h : a.castSucc < b
  · have hb : b.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt b a h
    have ha : a.predAbove b = b.pred (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le _) h)) :=
      Fin.predAbove_of_castSucc_lt a b h
    have hbval : (b.succAbove a : ℕ) = a := by simp [hb]
    have haval : (a.predAbove b : ℕ) = b - 1 := by simp [ha]
    have hbpos : 0 < (b : ℕ) := by
      have : (a.castSucc : ℕ) < b := h
      omega
    rw [hbval, haval]
    have hpow : ((-1 : ℚ) ^ ((b : ℕ) - 1)) = - ((-1 : ℚ) ^ (b : ℕ)) := by
      have hb' : (b : ℕ) = (b : ℕ) - 1 + 1 := by omega
      nth_rw 2 [hb']
      rw [pow_succ]
      ring
    rw [hpow]
    ring
  · have hb : b.succAbove a = a.succ := Fin.succAbove_of_le_castSucc b a (le_of_not_gt h)
    have ha : a.predAbove b = b.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt (le_of_not_gt h) a.castSucc_lt_succ)) :=
      Fin.predAbove_of_le_castSucc a b (le_of_not_gt h)
    have hbval : (b.succAbove a : ℕ) = a + 1 := by simp [hb]
    have haval : (a.predAbove b : ℕ) = b := by simp [ha]
    rw [hbval, haval, pow_succ]
    ring

@[category test, AMS 55 57]
lemma swap_left {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 3)) :
    (b.succAbove a).succAbove (a.predAbove b) = b :=
  Fin.succAbove_succAbove_predAbove b a

@[category test, AMS 55 57]
lemma swap_right {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 3)) :
    (a.predAbove b).predAbove (b.succAbove a) = a :=
  Fin.predAbove_predAbove_succAbove b a

/-- The singular coboundary squares to zero. -/
@[category test, AMS 55 57]
lemma coboundary_coboundary {X : Type*} [TopologicalSpace X] {n : ℕ} (φ : Cochain X n) :
    coboundary (coboundary φ) = 0 := by
  ext σ
  simp only [coboundary, Pi.zero_apply]
  let term (p : Fin (n + 3) × Fin (n + 2)) : ℚ :=
    ((-1 : ℚ) ^ (p.1 : ℕ)) * (((-1 : ℚ) ^ (p.2 : ℕ)) *
      φ ((σ.comp ⟨face (n + 1) p.1, continuous_face (n + 1) p.1⟩).comp
        ⟨face n p.2, continuous_face n p.2⟩))
  let swap (p : Fin (n + 3) × Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
    (p.1.succAbove p.2, p.2.predAbove p.1)
  have hswap : Function.Involutive swap := by
    intro p
    apply Prod.ext
    · exact swap_left p.2 p.1
    · exact swap_right p.2 p.1
  have hsum :
      ∑ b : Fin (n + 3), ∑ a : Fin (n + 2),
          ((-1 : ℚ) ^ (b : ℕ)) *
            (((-1 : ℚ) ^ (a : ℕ)) *
              φ ((σ.comp ⟨face (n + 1) b, continuous_face (n + 1) b⟩).comp
                ⟨face n a, continuous_face n a⟩)) =
        ∑ p : Fin (n + 3) × Fin (n + 2), term p := by
    rw [Fintype.sum_prod_type]
  have hexpand :
      ∑ b : Fin (n + 3), ((-1 : ℚ) ^ (b : ℕ)) *
          (∑ a : Fin (n + 2), ((-1 : ℚ) ^ (a : ℕ)) *
            φ ((σ.comp ⟨face (n + 1) b, continuous_face (n + 1) b⟩).comp
              ⟨face n a, continuous_face n a⟩)) =
        ∑ b : Fin (n + 3), ∑ a : Fin (n + 2),
          ((-1 : ℚ) ^ (b : ℕ)) *
            (((-1 : ℚ) ^ (a : ℕ)) *
              φ ((σ.comp ⟨face (n + 1) b, continuous_face (n + 1) b⟩).comp
                ⟨face n a, continuous_face n a⟩)) := by
    simp [Finset.mul_sum]
  rw [hexpand, hsum]
  have hreindex : ∑ p, term p = ∑ p, term (swap p) := by
    exact (Fintype.sum_bijective swap hswap.bijective _ _ fun _ => rfl).symm
  have hneg : ∀ p, term (swap p) = - term p := by
    intro p
    simp only [term, swap]
    have hfaces := face_comp_face (σ := σ) p.2 p.1
    rw [hfaces]
    have hsign := sign_swap p.2 p.1
    set φv := φ ((σ.comp ⟨face (n + 1) (p.1.succAbove p.2), continuous_face _ _⟩).comp
      ⟨face n (p.2.predAbove p.1), continuous_face _ _⟩)
    calc
      ((-1 : ℚ) ^ ((p.1.succAbove p.2) : ℕ)) *
          (((-1 : ℚ) ^ ((p.2.predAbove p.1) : ℕ)) * φv)
          = (((-1 : ℚ) ^ ((p.1.succAbove p.2) : ℕ)) *
              ((-1 : ℚ) ^ ((p.2.predAbove p.1) : ℕ))) * φv := by ring
      _ = (- (((-1 : ℚ) ^ (p.1 : ℕ)) * ((-1 : ℚ) ^ (p.2 : ℕ)))) * φv := by rw [hsign]
      _ = - (((-1 : ℚ) ^ (p.1 : ℕ)) * (((-1 : ℚ) ^ (p.2 : ℕ)) * φv)) := by ring
  have hS : ∑ p, term p = - ∑ p, term p := by
    calc
      ∑ p, term p = ∑ p, term (swap p) := hreindex
      _ = ∑ p, - term p := Finset.sum_congr rfl fun p _ => hneg p
      _ = - ∑ p, term p := by simp [Finset.sum_neg_distrib]
  linarith

/-- Rational singular cocycles. -/
def cocycles (X : Type*) [TopologicalSpace X] (n : ℕ) : Submodule ℚ (Cochain X n) :=
  LinearMap.ker (coboundaryLM X n)

/-- Rational singular coboundaries. -/
def coboundaries (X : Type*) [TopologicalSpace X] : (n : ℕ) → Submodule ℚ (Cochain X n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (coboundaryLM X n)

@[category test, AMS 55 57]
lemma coboundaries_le_cocycles (X : Type*) [TopologicalSpace X] (n : ℕ) :
    coboundaries X n ≤ cocycles X n := by
  cases n with
  | zero =>
    intro φ hφ
    simp [coboundaries] at hφ
    simp [hφ, cocycles]
  | succ n =>
    intro φ hφ
    obtain ⟨ψ, rfl⟩ := hφ
    change coboundary (coboundary ψ) = 0
    exact coboundary_coboundary ψ

/-- Rational singular cohomology. -/
abbrev SingularCohomology (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  cocycles X n ⧸ (coboundaries X n).comap (cocycles X n).subtype

/-- The `k`-th rational Betti number. -/
noncomputable def betti (X : Type*) [TopologicalSpace X] (k : ℕ) : ℕ :=
  Module.finrank ℚ (SingularCohomology X k)

/-- The total rational cohomology dimension through degree `dim`. -/
noncomputable def totalCohomologyDim (X : Type*) [TopologicalSpace X] (dim : ℕ) : ℕ :=
  totalBetti (betti X) dim

/--
Data for an almost free torus action on a compact Hausdorff space with finite-dimensional
rational cohomology.
-/
structure AlmostFreeTorusActionData where
  /-- The underlying space. -/
  X : Type
  /-- The topology on `X`. -/
  topology : TopologicalSpace X
  /-- `X` is Hausdorff. -/
  t2 : T2Space X
  /-- `X` is compact. -/
  compact : CompactSpace X
  /-- `X` is nonempty. -/
  nonempty : Nonempty X
  /-- A dimension bound above which cohomology vanishes. -/
  dim : ℕ
  /-- Rational Betti numbers of `X`. -/
  betti : ℕ → ℕ
  /-- The Betti numbers are those of singular cohomology. -/
  betti_eq : ∀ k, letI := topology; betti k = ToralRankConjecture.betti X k
  /-- Each cohomology group is finite-dimensional. -/
  betti_finite : ∀ k, letI := topology; FiniteDimensional ℚ (SingularCohomology X k)
  /-- Cohomology vanishes above `dim`. -/
  betti_vanish : ∀ k, dim < k → betti k = 0
  /-- A nonempty space has positive degree-zero Betti number. -/
  betti_zero_pos : 1 ≤ betti 0
  /-- The rank of the acting torus. -/
  r : ℕ
  /-- The torus action. -/
  action : MulAction (Torus r) X
  /-- The action is continuous. -/
  continuous_action : letI := topology; ContinuousSMul (Torus r) X
  /-- The action is almost free. -/
  almostFree : letI := action; IsAlmostFreeAction (G := Torus r) (X := X)

/--
**Halperin's toral rank conjecture.**

If an $r$-torus acts almost freely on a compact Hausdorff space with finite-dimensional rational
cohomology, then the total rational cohomology dimension is at least $2^r$.
-/
@[category research open, AMS 55 57]
theorem toral_rank_conjecture (D : AlmostFreeTorusActionData) :
    2 ^ D.r ≤ totalBetti D.betti D.dim := by
  sorry

/-- A free action is almost free. -/
@[category test, AMS 55 57]
theorem free_action_isAlmostFree {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ x : X, MulAction.stabilizer G x = ⊥) : IsAlmostFreeAction (G := G) (X := X) := by
  intro x
  rw [h x]
  simp [Subgroup.coe_bot]

/-- Left multiplication of a torus on itself is almost free. -/
@[category test, AMS 55 57]
theorem left_mul_torus_isAlmostFree (r : ℕ) :
    IsAlmostFreeAction (G := Torus r) (X := Torus r) := by
  refine free_action_isAlmostFree fun x => ?_
  ext g
  constructor
  · intro hg
    have hmul : g * x = x := hg
    have : g = 1 := mul_right_cancel (hmul.trans (one_mul x).symm)
    simp [this]
  · intro hg
    have : g = 1 := by simpa using hg
    simp [this]

/-- The binomial Betti numbers of $T^r$ sum to $2^r$. -/
@[category test, AMS 55 57]
theorem torus_betti_sharpness (r : ℕ) :
    totalBetti (fun k => Nat.choose r k) r = 2 ^ r := by
  simpa [totalBetti] using Nat.sum_range_choose r

/-- The conjectured bound holds for the trivial torus. -/
@[category test, AMS 55 57]
theorem toral_rank_conjecture_r_zero (D : AlmostFreeTorusActionData) (hr : D.r = 0) :
    2 ^ D.r ≤ totalBetti D.betti D.dim := by
  rw [hr, pow_zero]
  have h0 : D.betti 0 ≤ totalBetti D.betti D.dim := by
    unfold totalBetti
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
  exact le_trans D.betti_zero_pos h0

/-- The conjectured bound is compatible with products. -/
@[category test, AMS 55 57]
theorem product_betti_lower_bound {r₁ r₂ B₁ B₂ : ℕ}
    (h₁ : 2 ^ r₁ ≤ B₁) (h₂ : 2 ^ r₂ ≤ B₂) : 2 ^ (r₁ + r₂) ≤ B₁ * B₂ := by
  rw [pow_add]
  exact Nat.mul_le_mul h₁ h₂

end ToralRankConjecture
