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
# Fox's trapezoidal conjecture

Fox conjectured that the absolute values of the coefficients of the Alexander polynomial of an
alternating knot form a trapezoidal sequence: they strictly increase, then stay constant, then
strictly decrease. The Alexander polynomial is well-defined only up to multiplication by
$\pm t^k$, and the trapezoidal property is invariant under that normalization.

The conjecture is known for $2$-bridge knots, for alternating algebraic knots, and for special
alternating links. It remains open for general alternating knots.

*References:*
* R. H. Fox, *Some problems in knot theory*, Topology of 3-manifolds and related topics,
  Prentice-Hall, 1962, pp. 168–176.
* R. I. Hartley, *On two-bridged knot polynomials*, J. Austral. Math. Soc. **28** (1979),
  241–249.
* K. Murasugi, *On the Alexander polynomial of alternating algebraic knots*, J. Austral. Math.
  Soc. **39** (1985), 317–333.
* P. Hafner, K. Mészáros, and A. Vidinas, *Log-concavity of the Alexander polynomial*,
  Int. Math. Res. Not. (2023).
* T. Kálmán, K. Mészáros, and A. Postnikov, *Trapezoidal property of the generalized Alexander
  polynomial*, Bull. London Math. Soc. **58** (2026).
* K. Mészáros, M. Sherman-Bennett, and A. Vidinas, *A dimer view on Fox's trapezoidal
  conjecture*, [arXiv:2512.02314](https://arxiv.org/abs/2512.02314).
-/

@[expose] public section

open Finset Polynomial Equiv Equiv.Perm

namespace FoxTrapezoidalConjecture

/-- The orbit of `d` under `π`. -/
@[category API, AMS 57]
def orbitOf {D : Type*} [Fintype D] [DecidableEq D] (π : Perm D) (d : D) : Finset D :=
  univ.filter fun e => SameCycle π d e

/-- The number of orbits of a permutation of a finite type. -/
@[category API, AMS 57]
def numOrbits {D : Type*} [Fintype D] [DecidableEq D] (π : Perm D) : ℕ :=
  (univ.image (orbitOf π)).card

/-- One step along the oriented strand. An incoming dart continues across the crossing; an
outgoing dart crosses the edge. -/
@[category API, AMS 57]
def strandStep {D : Type*} (α σ : Perm D) (isIncoming : D → Bool) (d : D) : D :=
  if isIncoming d then σ (σ d) else α d

/-- An alternating oriented knot diagram, encoded as a spherical combinatorial map.
Darts are directed half-edges. The permutation `α` pairs the two darts of an edge, and `σ`
rotates the four darts around a crossing. -/
@[category API, AMS 57]
structure IsAlternatingKnotDiagram {D : Type*} [Fintype D] [DecidableEq D]
    (α σ : Perm D) (isOver isIncoming : D → Bool) : Prop where
  alpha_sq : α ^ 2 = 1
  alpha_free : ∀ d, α d ≠ d
  sigma_four : σ ^ 4 = 1
  sigma_free : ∀ d, σ d ≠ d ∧ σ (σ d) ≠ d
  planar : numOrbits σ + numOrbits (σ * α) = numOrbits α + 2
  knot : numOrbits (σ ^ 2 * α) = 2
  over_opposite : ∀ d, isOver (σ (σ d)) = isOver d
  over_turn : ∀ d, isOver (σ d) = !isOver d
  over_edge : ∀ d, isOver (α d) = !isOver d
  incoming_edge : ∀ d, isIncoming (α d) = !isIncoming d
  incoming_through : ∀ d, isIncoming (σ (σ d)) = !isIncoming d
  unique_in_under : ∀ d, ∃! x, SameCycle σ d x ∧ isIncoming x = true ∧ isOver x = false
  unique_in_over : ∀ d, ∃! x, SameCycle σ d x ∧ isIncoming x = true ∧ isOver x = true
  under_ahead : ∀ d, ∃ k, k ≤ Fintype.card D ∧
    isIncoming ((strandStep α σ isIncoming)^[k] d) = true ∧
      isOver ((strandStep α σ isIncoming)^[k] d) = false

/-- The incoming under dart at the same crossing as `d`. -/
@[category API, AMS 57]
noncomputable def inUnderDart {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) : D :=
  Classical.choose (h.unique_in_under d).exists

/-- The incoming over dart at the same crossing as `d`. -/
@[category API, AMS 57]
noncomputable def inOverDart {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) : D :=
  Classical.choose (h.unique_in_over d).exists

/-- The first incoming under dart reached by following the strand from `d`. -/
@[category API, AMS 57]
noncomputable def arcEnd {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) : D :=
  (strandStep α σ isIncoming)^[Nat.find (h.under_ahead d)] d

/-- The absolute coefficient sequence of a nonzero polynomial is trapezoidal when it strictly
increases, then stays constant, then strictly decreases, with a symmetric plateau. -/
@[category API, AMS 57]
def IsTrapezoidal (p : Polynomial ℤ) : Prop :=
  p ≠ 0 ∧
    ∃ L R : ℕ,
      p.natTrailingDegree ≤ L ∧ L ≤ R ∧ R ≤ p.natDegree ∧
        L - p.natTrailingDegree = p.natDegree - R ∧
          (∀ k, p.natTrailingDegree ≤ k → k < L → |p.coeff k| < |p.coeff (k + 1)|) ∧
            (∀ k, L ≤ k → k < R → |p.coeff k| = |p.coeff (k + 1)|) ∧
              ∀ k, R ≤ k → k < p.natDegree → |p.coeff (k + 1)| < |p.coeff k|

/-- Incoming under darts, one for each crossing. -/
@[category API, AMS 57]
def inUnderDarts {D : Type*} [Fintype D] [DecidableEq D]
    (isOver isIncoming : D → Bool) : Finset D :=
  univ.filter fun d => isIncoming d = true ∧ isOver d = false

@[category API, AMS 57]
lemma inUnderDart_spec {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) :
    SameCycle σ d (inUnderDart h d) ∧
      isIncoming (inUnderDart h d) = true ∧ isOver (inUnderDart h d) = false :=
  Classical.choose_spec (h.unique_in_under d).exists

@[category API, AMS 57]
lemma inOverDart_spec {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) :
    SameCycle σ d (inOverDart h d) ∧
      isIncoming (inOverDart h d) = true ∧ isOver (inOverDart h d) = true :=
  Classical.choose_spec (h.unique_in_over d).exists

@[category API, AMS 57]
lemma inUnderDart_eq_self {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) {d : D}
    (hd : d ∈ inUnderDarts isOver isIncoming) :
    inUnderDart h d = d := by
  have hd' : isIncoming d = true ∧ isOver d = false := by
    simpa [inUnderDarts] using hd
  exact (h.unique_in_under d).unique (inUnderDart_spec h d)
    ⟨SameCycle.refl _ _, hd'.1, hd'.2⟩

@[category API, AMS 57]
lemma inUnderDart_eq_of_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) {d e : D}
    (hde : SameCycle σ d e) :
    inUnderDart h d = inUnderDart h e := by
  have he := inUnderDart_spec h e
  exact (h.unique_in_under d).unique (inUnderDart_spec h d)
    ⟨hde.trans he.1, he.2.1, he.2.2⟩

@[category API, AMS 57]
lemma sameCycle_of_inUnderDart_eq {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) {d e : D}
    (hde : inUnderDart h d = inUnderDart h e) :
    SameCycle σ d e :=
  (inUnderDart_spec h d).1.trans (hde ▸ (inUnderDart_spec h e).1.symm)

@[category API, AMS 57]
lemma mem_orbitOf {D : Type*} [Fintype D] [DecidableEq D] {π : Perm D} {d e : D} :
    e ∈ orbitOf π d ↔ SameCycle π d e := by
  simp [orbitOf]

@[category API, AMS 57]
lemma self_mem_orbitOf {D : Type*} [Fintype D] [DecidableEq D] (π : Perm D) (d : D) :
    d ∈ orbitOf π d :=
  (mem_orbitOf).2 (SameCycle.refl _ _)

@[category API, AMS 57]
lemma orbitOf_eq_iff_inUnderDart_eq {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d e : D) :
    orbitOf σ d = orbitOf σ e ↔ inUnderDart h d = inUnderDart h e := by
  constructor
  · intro horbit
    apply inUnderDart_eq_of_sameCycle h
    have he : e ∈ orbitOf σ d := by
      rw [horbit]
      exact self_mem_orbitOf σ e
    exact (mem_orbitOf).1 he
  · intro hdart
    ext x
    simp only [mem_orbitOf]
    have hde := sameCycle_of_inUnderDart_eq h hdart
    constructor
    · intro hx
      exact hde.symm.trans hx
    · intro hx
      exact hde.trans hx

@[category API, AMS 57]
lemma arcEnd_mem {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) (d : D) :
    arcEnd h d ∈ inUnderDarts isOver isIncoming := by
  have hk := Nat.find_spec (h.under_ahead d)
  simp [arcEnd, inUnderDarts, hk.2.1, hk.2.2]

/-- There is one incoming under dart for each crossing. -/
@[category API, AMS 57]
lemma card_inUnderDarts {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) :
    (inUnderDarts isOver isIncoming).card = numOrbits σ := by
  have himage : univ.image (inUnderDart h) = inUnderDarts isOver isIncoming := by
    ext x
    constructor
    · intro hx
      obtain ⟨d, _, rfl⟩ := mem_image.mp hx
      have hs := inUnderDart_spec h d
      simp [inUnderDarts, hs.2.1, hs.2.2]
    · intro hx
      exact mem_image.mpr ⟨x, mem_univ _, inUnderDart_eq_self h hx⟩
  have hcard :
      (univ.image (orbitOf σ)).card = (univ.image (inUnderDart h)).card := by
    refine card_bij (fun s hs => inUnderDart h (Classical.choose (by
      obtain ⟨d, _, rfl⟩ := mem_image.mp hs
      exact ⟨d, self_mem_orbitOf σ d⟩ : s.Nonempty))) ?_ ?_ ?_
    · intro s hs
      exact mem_image.mpr ⟨Classical.choose (by
        obtain ⟨d, _, rfl⟩ := mem_image.mp hs
        exact ⟨d, self_mem_orbitOf σ d⟩ : s.Nonempty), mem_univ _, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨d₁, _, rfl⟩ := mem_image.mp hs₁
      obtain ⟨d₂, _, rfl⟩ := mem_image.mp hs₂
      have hd₁ : Classical.choose (⟨d₁, self_mem_orbitOf σ d₁⟩ : (orbitOf σ d₁).Nonempty) ∈
          orbitOf σ d₁ :=
        Classical.choose_spec _
      have hd₂ : Classical.choose (⟨d₂, self_mem_orbitOf σ d₂⟩ : (orbitOf σ d₂).Nonempty) ∈
          orbitOf σ d₂ :=
        Classical.choose_spec _
      have hsc₁ : SameCycle σ d₁
          (Classical.choose (⟨d₁, self_mem_orbitOf σ d₁⟩ : (orbitOf σ d₁).Nonempty)) :=
        (mem_orbitOf).1 hd₁
      have hsc₂ : SameCycle σ d₂
          (Classical.choose (⟨d₂, self_mem_orbitOf σ d₂⟩ : (orbitOf σ d₂).Nonempty)) :=
        (mem_orbitOf).1 hd₂
      have hchoose :
          inUnderDart h d₁ = inUnderDart h d₂ :=
        (inUnderDart_eq_of_sameCycle h hsc₁).trans
          (heq.trans (inUnderDart_eq_of_sameCycle h hsc₂).symm)
      exact (orbitOf_eq_iff_inUnderDart_eq h d₁ d₂).mpr hchoose
    · intro x hx
      obtain ⟨d, _, rfl⟩ := mem_image.mp hx
      refine ⟨orbitOf σ d, mem_image.mpr ⟨d, mem_univ _, rfl⟩, ?_⟩
      have hchoose : Classical.choose (⟨d, self_mem_orbitOf σ d⟩ : (orbitOf σ d).Nonempty) ∈
          orbitOf σ d :=
        Classical.choose_spec _
      have hsc : SameCycle σ d
          (Classical.choose (⟨d, self_mem_orbitOf σ d⟩ : (orbitOf σ d).Nonempty)) :=
        (mem_orbitOf).1 hchoose
      exact inUnderDart_eq_of_sameCycle h hsc.symm
  rw [← himage, ← hcard]
  rfl

/-- The Alexander polynomial of an alternating knot diagram.
If the diagram has at most one crossing, the polynomial is `1`. Otherwise the polynomial is the
determinant of the Alexander matrix with one row and one column deleted. The result is
well-defined up to multiplication by `± X ^ k`. -/
@[category API, AMS 57]
noncomputable def alexanderPoly {D : Type*} [Fintype D] [DecidableEq D]
    {α σ : Perm D} {isOver isIncoming : D → Bool}
    (h : IsAlternatingKnotDiagram α σ isOver isIncoming) : Polynomial ℤ :=
  let n := numOrbits σ
  if n = 0 then 1
  else
    let under := inUnderDarts isOver isIncoming
    let eA : under ≃ Fin n := under.equivFinOfCardEq (card_inUnderDarts h)
    let arcIndex (d : D) : Fin n :=
      eA ⟨arcEnd h d, arcEnd_mem h d⟩
    let entry (i j : Fin n) : Polynomial ℤ :=
      let u := (eA.symm i).1
      let o := inOverDart h u
      let iArc := i
      let jArc := arcIndex (σ (σ u))
      let kArc := arcIndex o
      -- Positive when the incoming over dart is followed by the incoming under dart.
      let positive := σ o = u
      let add := fun col z => if j = col then z else 0
      if positive then add iArc 1 + add jArc (-X) + add kArc (X - 1)
      else add iArc (-X) + add jArc 1 + add kArc (X - 1)
    if n = 1 then 1
    else
      let A : Matrix (Fin (n - 1)) (Fin (n - 1)) (Polynomial ℤ) :=
        fun i j => entry ⟨i.1 + 1, by
          have := i.2
          omega⟩ ⟨j.1 + 1, by
          have := j.2
          omega⟩
      A.det

/--
**Fox's trapezoidal conjecture (1962).**

The Alexander polynomial of every alternating knot diagram is nonzero, and the absolute values
of its coefficients form a trapezoidal sequence.
-/
@[category research open, AMS 5 57]
theorem fox_trapezoidal_conjecture :
    ∀ {D : Type} [Fintype D] [DecidableEq D] (α σ : Perm D) (isOver isIncoming : D → Bool)
      (h : IsAlternatingKnotDiagram α σ isOver isIncoming),
        alexanderPoly h ≠ 0 ∧ IsTrapezoidal (alexanderPoly h) := by
  sorry

@[category API, AMS 57]
lemma coeff_trefoil (k : ℕ) :
    (1 - X + X ^ 2 : Polynomial ℤ).coeff k =
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 else 0 := by
  match k with
  | 0 => simp
  | 1 => simp [coeff_one, coeff_X]
  | 2 => simp [coeff_one, coeff_X, coeff_X_pow]
  | k + 3 =>
    have h1 : k + 3 ≠ 1 := by omega
    have h2 : k + 3 ≠ 2 := by omega
    simp [coeff_one, coeff_X, coeff_X_pow, h1, h2]

@[category API, AMS 57]
lemma coeff_figureEight (k : ℕ) :
    (1 - 3 * X + X ^ 2 : Polynomial ℤ).coeff k =
      if k = 0 then 1 else if k = 1 then -3 else if k = 2 then 1 else 0 := by
  match k with
  | 0 => simp
  | 1 => simp [coeff_one, coeff_X]
  | 2 => simp [coeff_one, coeff_X, coeff_X_pow]
  | k + 3 =>
    have h1 : k + 3 ≠ 1 := by omega
    have h2 : k + 3 ≠ 2 := by omega
    simp [coeff_one, coeff_X, coeff_X_pow, h1, h2]

@[category API, AMS 57]
lemma coeff_nonunimodal (k : ℕ) :
    (1 + X ^ 2 : Polynomial ℤ).coeff k =
      if k = 0 then 1 else if k = 2 then 1 else 0 := by
  match k with
  | 0 => simp
  | 1 => simp [coeff_one, coeff_X_pow]
  | 2 => simp [coeff_one, coeff_X_pow]
  | k + 3 =>
    have h2 : k + 3 ≠ 2 := by omega
    simp [coeff_one, coeff_X_pow, h2]

/-- The trefoil Alexander polynomial `1 - t + t^2` is trapezoidal. -/
@[category test, AMS 57]
theorem isTrapezoidal_trefoil :
    IsTrapezoidal (1 - X + X ^ 2 : Polynomial ℤ) := by
  let p : Polynomial ℤ := 1 - X + X ^ 2
  have hc : ∀ k, p.coeff k = if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 1 else 0 :=
    coeff_trefoil
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
    simp [hc] at this
  have hdeg : p.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp [hc]
      omega
    · simp [hc]
  have htrail : p.natTrailingDegree = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have : p.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree hpos
    simp [hc] at this
  refine ⟨hp, 0, 2, by rw [htrail], by omega, by rw [hdeg], by rw [hdeg, htrail], ?_, ?_, ?_⟩
  · intro k _ hk
    omega
  · intro k hk0 hk1
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [hc, hc]; norm_num
    · rw [hc, hc]; norm_num
  · intro k hk0 hk1
    rw [hdeg] at hk1
    omega

/-- The figure-eight Alexander polynomial `1 - 3t + t^2` is trapezoidal. -/
@[category test, AMS 57]
theorem isTrapezoidal_figureEight :
    IsTrapezoidal (1 - 3 * X + X ^ 2 : Polynomial ℤ) := by
  let p : Polynomial ℤ := 1 - 3 * X + X ^ 2
  have hc : ∀ k, p.coeff k = if k = 0 then 1 else if k = 1 then -3 else if k = 2 then 1 else 0 :=
    coeff_figureEight
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
    simp [hc] at this
  have hdeg : p.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp [hc]
      omega
    · simp [hc]
  have htrail : p.natTrailingDegree = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have : p.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree hpos
    simp [hc] at this
  refine ⟨hp, 1, 1, by rw [htrail]; omega, by omega, by rw [hdeg]; omega, by rw [hdeg, htrail], ?_, ?_, ?_⟩
  · intro k hk0 hk1
    rw [htrail] at hk0
    have : k = 0 := by omega
    subst this
    rw [hc, hc]; norm_num
  · intro k hk0 hk1
    omega
  · intro k hk0 hk1
    rw [hdeg] at hk1
    have : k = 1 := by omega
    subst this
    rw [hc, hc]; norm_num

/-- The coefficient sequence `[1, 0, 1]` is not trapezoidal. -/
@[category test, AMS 57]
theorem not_isTrapezoidal_nonunimodal :
    ¬ IsTrapezoidal (1 + X ^ 2 : Polynomial ℤ) := by
  intro h
  let p : Polynomial ℤ := 1 + X ^ 2
  have hc : ∀ k, p.coeff k = if k = 0 then 1 else if k = 2 then 1 else 0 :=
    coeff_nonunimodal
  have hdeg : p.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp [hc]
      omega
    · simp [hc]
  have htrail : p.natTrailingDegree = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have : p.coeff 0 = 0 := coeff_eq_zero_of_lt_natTrailingDegree hpos
    simp [hc] at this
  obtain ⟨_, L, R, hm, hLR, hRM, hsym, hinc, hplat, _⟩ := h
  rw [htrail] at hm hsym
  rw [hdeg] at hRM hsym
  have hcoeff0 : |p.coeff 0| = 1 := by simp [hc]
  have hcoeff1 : |p.coeff 1| = 0 := by simp [hc]
  have hcoeff2 : |p.coeff 2| = 1 := by simp [hc]
  -- The middle absolute coefficient is smaller than both neighbours, so the sequence is not
  -- trapezoidal.
  by_cases hL : L = 0
  · have hR : R = 2 := by omega
    have heq := hplat 0 (by omega) (by omega)
    rw [show (1 + X ^ 2 : Polynomial ℤ).coeff 0 = 1 by simp,
      show (1 + X ^ 2 : Polynomial ℤ).coeff 1 = 0 by simp [coeff_one, coeff_X_pow]] at heq
    norm_num at heq
  · have hLpos : 1 ≤ L := by omega
    have hlt := hinc 0 (by rw [htrail]) (by omega)
    rw [show (1 + X ^ 2 : Polynomial ℤ).coeff 0 = 1 by simp,
      show (1 + X ^ 2 : Polynomial ℤ).coeff 1 = 0 by simp [coeff_one, coeff_X_pow]] at hlt
    norm_num at hlt

/-- Multiplying by a power of `X` preserves the trapezoidal property. -/
@[category test, AMS 57]
theorem isTrapezoidal_mul_X_pow {p : Polynomial ℤ} (hp : IsTrapezoidal p) (k : ℕ) :
    IsTrapezoidal (p * X ^ k) := by
  obtain ⟨hp0, L, R, hm, hLR, hRM, hsym, hinc, hplat, hdec⟩ := hp
  have hX : (X ^ k : Polynomial ℤ) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hq0 : p * X ^ k ≠ 0 := mul_ne_zero hp0 hX
  have hdeg : (p * X ^ k).natDegree = p.natDegree + k := by
    rw [natDegree_mul' (by
      rw [leadingCoeff_X_pow, mul_one]
      exact mt leadingCoeff_eq_zero.mp hp0), natDegree_X_pow]
  have htrail : (p * X ^ k).natTrailingDegree = p.natTrailingDegree + k :=
    natTrailingDegree_mul_X_pow hp0 k
  have hcoeff : ∀ t, (p * X ^ k).coeff (t + k) = p.coeff t := fun t => by
    simpa [add_comm] using coeff_mul_X_pow p k t
  refine ⟨hq0, L + k, R + k, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro m hm' hml
    have hk_le : k ≤ m := by omega
    have hshift := hinc (m - k) (by omega) (by omega)
    have hm_eq : m - k + k = m := Nat.sub_add_cancel hk_le
    have hleft : (p * X ^ k).coeff m = p.coeff (m - k) := by
      conv_lhs => rw [← hm_eq]
      exact hcoeff _
    have hright : (p * X ^ k).coeff (m + 1) = p.coeff (m - k + 1) := by
      rw [show m + 1 = (m - k + 1) + k by omega]
      exact hcoeff _
    rw [hleft, hright]
    exact hshift
  · intro m hm' hmr
    have hk_le : k ≤ m := by omega
    have hshift := hplat (m - k) (by omega) (by omega)
    have hm_eq : m - k + k = m := Nat.sub_add_cancel hk_le
    have hleft : (p * X ^ k).coeff m = p.coeff (m - k) := by
      conv_lhs => rw [← hm_eq]
      exact hcoeff _
    have hright : (p * X ^ k).coeff (m + 1) = p.coeff (m - k + 1) := by
      rw [show m + 1 = (m - k + 1) + k by omega]
      exact hcoeff _
    rw [hleft, hright]
    exact hshift
  · intro m hm' hmd
    have hk_le : k ≤ m := by omega
    have hshift := hdec (m - k) (by omega) (by omega)
    have hm_eq : m - k + k = m := Nat.sub_add_cancel hk_le
    have hleft : (p * X ^ k).coeff m = p.coeff (m - k) := by
      conv_lhs => rw [← hm_eq]
      exact hcoeff _
    have hright : (p * X ^ k).coeff (m + 1) = p.coeff (m - k + 1) := by
      rw [show m + 1 = (m - k + 1) + k by omega]
      exact hcoeff _
    rw [hleft, hright]
    exact hshift

/-- Rotation of the four darts at each crossing of the alternating trefoil. -/
@[category API, AMS 57]
def trefoilSigmaFun (d : Fin 12) : Fin 12 :=
  ⟨(d.1 / 4) * 4 + (d.1 + 1) % 4, by
    have := d.2
    omega⟩

/-- Edge pairing of the alternating trefoil. -/
@[category API, AMS 57]
def trefoilAlphaFun : Fin 12 → Fin 12
  | 0 => 9
  | 1 => 4
  | 2 => 7
  | 3 => 10
  | 4 => 1
  | 5 => 8
  | 6 => 11
  | 7 => 2
  | 8 => 5
  | 9 => 0
  | 10 => 3
  | 11 => 6

@[category API, AMS 57]
lemma trefoilSigmaFun_bijective : Function.Bijective trefoilSigmaFun := by
  decide

@[category API, AMS 57]
lemma trefoilAlphaFun_bijective : Function.Bijective trefoilAlphaFun := by
  decide

/-- The crossing rotation of the alternating trefoil. -/
@[category API, AMS 57]
noncomputable def trefoilSigma : Perm (Fin 12) :=
  Equiv.ofBijective trefoilSigmaFun trefoilSigmaFun_bijective

/-- The edge pairing of the alternating trefoil. -/
@[category API, AMS 57]
noncomputable def trefoilAlpha : Perm (Fin 12) :=
  Equiv.ofBijective trefoilAlphaFun trefoilAlphaFun_bijective

/-- Over/under labels of the alternating trefoil. -/
@[category API, AMS 57]
def trefoilIsOver (d : Fin 12) : Bool :=
  d.1 % 4 = 1 || d.1 % 4 = 3

/-- Incoming labels of the alternating trefoil. -/
@[category API, AMS 57]
def trefoilIsIncoming (d : Fin 12) : Bool :=
  d.1 % 4 = 0 || d.1 % 4 = 3

@[category API, AMS 57]
lemma trefoilSigma_apply (d : Fin 12) : trefoilSigma d = trefoilSigmaFun d :=
  rfl

@[category API, AMS 57]
lemma trefoilAlpha_apply (d : Fin 12) : trefoilAlpha d = trefoilAlphaFun d :=
  rfl

@[category API, AMS 57]
lemma trefoilSigma_crossing (d : Fin 12) : (trefoilSigma d).1 / 4 = d.1 / 4 := by
  simp [trefoilSigma_apply, trefoilSigmaFun]
  omega

@[category API, AMS 57]
lemma trefoilSigma_pow_val (k : ℕ) (d : Fin 12) :
    ((trefoilSigma ^ k) d).1 = d.1 / 4 * 4 + (d.1 % 4 + k) % 4 := by
  induction k generalizing d with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [pow_succ, Perm.mul_apply, ih, trefoilSigma_apply]
    simp [trefoilSigmaFun]
    omega

@[category API, AMS 57]
lemma trefoilSigma_pow_crossing (k : ℕ) (d : Fin 12) :
    ((trefoilSigma ^ k) d).1 / 4 = d.1 / 4 := by
  rw [trefoilSigma_pow_val]
  omega

@[category API, AMS 57]
lemma trefoil_sameCrossing {d x : Fin 12} (h : SameCycle trefoilSigma d x) :
    d.1 / 4 = x.1 / 4 := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | ofNat k =>
    have hk : (trefoilSigma ^ k) d = x := by
      simpa [zpow_natCast] using hi
    rw [← hk, trefoilSigma_pow_crossing]
  | negSucc k =>
    have hk : (trefoilSigma ^ (k + 1)) x = d := by
      have hinv : (trefoilSigma ^ Int.negSucc k) d = x := hi
      have := congrArg (trefoilSigma ^ (k + 1)) hinv
      simpa [zpow_negSucc] using this.symm
    rw [← hk, trefoilSigma_pow_crossing]

@[category API, AMS 57]
lemma trefoil_sameCycle_pow {d x : Fin 12} {k : ℕ}
    (hk : (trefoilSigma ^ k) d = x) : SameCycle trefoilSigma d x :=
  ⟨k, by simpa [zpow_natCast] using hk⟩

/-- The alternating trefoil diagram satisfies the oriented knot-diagram axioms. -/
@[category test, AMS 57]
theorem trefoil_isAlternatingKnotDiagram :
    IsAlternatingKnotDiagram trefoilAlpha trefoilSigma trefoilIsOver trefoilIsIncoming := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro d
    let u : Fin 12 := ⟨d.1 / 4 * 4, by have := d.2; omega⟩
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, by decide +revert, by decide +revert⟩
      match h : d.1 % 4 with
      | 0 =>
        have : u = d := by
          apply Fin.ext
          simp [u]
          omega
        simpa [this] using SameCycle.refl trefoilSigma d
      | 1 =>
        apply trefoil_sameCycle_pow (k := 3)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | 2 =>
        apply trefoil_sameCycle_pow (k := 2)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | 3 =>
        apply trefoil_sameCycle_pow (k := 1)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | n + 4 => omega
    · intro y hy
      have hcross : y.1 / 4 = d.1 / 4 := (trefoil_sameCrossing hy.1).symm
      have hyin : y.1 % 4 = 0 := by
        have hin : y.1 % 4 = 0 ∨ y.1 % 4 = 3 := by
          simpa [trefoilIsIncoming, Bool.or_eq_true, decide_eq_true_eq] using hy.2.1
        have hunder : ¬ (y.1 % 4 = 1 ∨ y.1 % 4 = 3) := by
          simpa [trefoilIsOver, Bool.or_eq_true, decide_eq_true_eq] using hy.2.2
        omega
      apply Fin.ext
      simp [u]
      omega
  · intro d
    let u : Fin 12 := ⟨d.1 / 4 * 4 + 3, by have := d.2; omega⟩
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, by decide +revert, by decide +revert⟩
      match h : d.1 % 4 with
      | 0 =>
        apply trefoil_sameCycle_pow (k := 3)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | 1 =>
        apply trefoil_sameCycle_pow (k := 2)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | 2 =>
        apply trefoil_sameCycle_pow (k := 1)
        apply Fin.ext
        rw [trefoilSigma_pow_val]
        simp [u]
        omega
      | 3 =>
        have : u = d := by
          apply Fin.ext
          simp [u]
          omega
        simpa [this] using SameCycle.refl trefoilSigma d
      | n + 4 => omega
    · intro y hy
      have hcross : y.1 / 4 = d.1 / 4 := (trefoil_sameCrossing hy.1).symm
      have hyin : y.1 % 4 = 3 := by
        have hin : y.1 % 4 = 0 ∨ y.1 % 4 = 3 := by
          simpa [trefoilIsIncoming, Bool.or_eq_true, decide_eq_true_eq] using hy.2.1
        have hover : y.1 % 4 = 1 ∨ y.1 % 4 = 3 := by
          simpa [trefoilIsOver, Bool.or_eq_true, decide_eq_true_eq] using hy.2.2
        omega
      apply Fin.ext
      simp [u]
      omega
  · decide

@[category API, AMS 57]
lemma trefoil_numOrbits : numOrbits trefoilSigma = 3 := by
  decide

@[category API, AMS 57]
def trefoilStep (d : Fin 12) : Fin 12 :=
  if trefoilIsIncoming d then trefoilSigmaFun (trefoilSigmaFun d) else trefoilAlphaFun d

@[category API, AMS 57]
lemma trefoil_strandStep (d : Fin 12) :
    strandStep trefoilAlpha trefoilSigma trefoilIsIncoming d = trefoilStep d := by
  simp [strandStep, trefoilStep, trefoilSigma_apply, trefoilAlpha_apply]

@[category API, AMS 57]
def trefoilArcEndFun : Fin 12 → Fin 12
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 4
  | 4 => 4
  | 5 => 8
  | 6 => 0
  | 7 => 8
  | 8 => 8
  | 9 => 0
  | 10 => 4
  | 11 => 0

@[category API, AMS 57]
lemma trefoil_under_at_arcEnd (d : Fin 12) :
    trefoilIsIncoming (trefoilArcEndFun d) = true ∧
      trefoilIsOver (trefoilArcEndFun d) = false := by
  fin_cases d <;> decide

@[category API, AMS 57]
lemma trefoil_arcEnd (d : Fin 12) :
    arcEnd trefoil_isAlternatingKnotDiagram d = trefoilArcEndFun d := by
  let p : ℕ → Prop := fun k =>
    k ≤ Fintype.card (Fin 12) ∧
      trefoilIsIncoming ((strandStep trefoilAlpha trefoilSigma trefoilIsIncoming)^[k] d) = true ∧
        trefoilIsOver ((strandStep trefoilAlpha trefoilSigma trefoilIsIncoming)^[k] d) = false
  have hstep : ∀ k, (strandStep trefoilAlpha trefoilSigma trefoilIsIncoming)^[k] d =
      trefoilStep^[k] d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [Function.iterate_succ_apply', ih, trefoil_strandStep]
  have hfind (k : ℕ) (hk : p k) (hmin : ∀ m < k, ¬ p m) :
      Nat.find (trefoil_isAlternatingKnotDiagram.under_ahead d) = k :=
    (Nat.find_eq_iff _).2 ⟨hk, hmin⟩
  have close (k : ℕ) (hk : p k) (hmin : ∀ m < k, ¬ p m)
      (hend : trefoilStep^[k] d = trefoilArcEndFun d) :
      arcEnd trefoil_isAlternatingKnotDiagram d = trefoilArcEndFun d := by
    rw [arcEnd, hfind k hk hmin, hstep, hend]
  fin_cases d
  · refine close 0 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm; omega
    · decide
  · refine close 1 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      have : m = 0 := by omega
      subst this
      simp [p]
      decide
    · decide
  · refine close 3 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide
  · refine close 2 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide
  · refine close 0 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm; omega
    · decide
  · refine close 1 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      have : m = 0 := by omega
      subst this
      simp [p]
      decide
    · decide
  · refine close 3 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide
  · refine close 2 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide
  · refine close 0 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm; omega
    · decide
  · refine close 1 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      have : m = 0 := by omega
      subst this
      simp [p]
      decide
    · decide
  · refine close 3 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide
  · refine close 2 ?_ ?_ ?_
    · simp [p]; decide
    · intro m hm
      interval_cases m <;> simp [p] <;> decide
    · decide

@[category API, AMS 57]
lemma trefoil_inUnderDarts :
    inUnderDarts trefoilIsOver trefoilIsIncoming = {0, 4, 8} := by
  decide

@[category API, AMS 57]
lemma trefoil_inUnderDart (d : Fin 12) :
    inUnderDart trefoil_isAlternatingKnotDiagram d = ⟨d.1 / 4 * 4, by have := d.2; omega⟩ := by
  have hmem : (⟨d.1 / 4 * 4, by have := d.2; omega⟩ : Fin 12) ∈
      inUnderDarts trefoilIsOver trefoilIsIncoming := by
    fin_cases d <;> decide
  have hself := inUnderDart_eq_self trefoil_isAlternatingKnotDiagram hmem
  have hsc : SameCycle trefoilSigma d ⟨d.1 / 4 * 4, by have := d.2; omega⟩ := by
    -- The incoming under dart of the crossing is reached by rotating from `d`.
    match h : d.1 % 4 with
    | 0 =>
      have : (⟨d.1 / 4 * 4, by have := d.2; omega⟩ : Fin 12) = d := by
        apply Fin.ext; simp; omega
      simpa [this] using SameCycle.refl trefoilSigma d
    | 1 =>
      apply trefoil_sameCycle_pow (k := 3)
      apply Fin.ext
      rw [trefoilSigma_pow_val]
      simp
      omega
    | 2 =>
      apply trefoil_sameCycle_pow (k := 2)
      apply Fin.ext
      rw [trefoilSigma_pow_val]
      simp
      omega
    | 3 =>
      apply trefoil_sameCycle_pow (k := 1)
      apply Fin.ext
      rw [trefoilSigma_pow_val]
      simp
      omega
    | n + 4 => omega
  exact (inUnderDart_eq_of_sameCycle trefoil_isAlternatingKnotDiagram hsc).trans hself

@[category API, AMS 57]
lemma trefoil_inOverDart (d : Fin 12) :
    inOverDart trefoil_isAlternatingKnotDiagram d = ⟨d.1 / 4 * 4 + 3, by have := d.2; omega⟩ := by
  have hs := inOverDart_spec trefoil_isAlternatingKnotDiagram d
  have hcross : (inOverDart trefoil_isAlternatingKnotDiagram d).1 / 4 = d.1 / 4 :=
    (trefoil_sameCrossing hs.1).symm
  have hin : (inOverDart trefoil_isAlternatingKnotDiagram d).1 % 4 = 0 ∨
      (inOverDart trefoil_isAlternatingKnotDiagram d).1 % 4 = 3 := by
    simpa [trefoilIsIncoming, Bool.or_eq_true, decide_eq_true_eq] using hs.2.1
  have hover : (inOverDart trefoil_isAlternatingKnotDiagram d).1 % 4 = 1 ∨
      (inOverDart trefoil_isAlternatingKnotDiagram d).1 % 4 = 3 := by
    simpa [trefoilIsOver, Bool.or_eq_true, decide_eq_true_eq] using hs.2.2
  apply Fin.ext
  simp
  omega

@[category API, AMS 57]
lemma trefoil_out_under (d : Fin 12) (hd : d = 0 ∨ d = 4 ∨ d = 8) :
    trefoilSigma (trefoilSigma d) =
      if d = 0 then 2 else if d = 4 then 6 else 10 := by
  rcases hd with rfl | rfl | rfl <;> decide

@[category API, AMS 57]
lemma trefoil_positive (d : Fin 12) (hd : d = 0 ∨ d = 4 ∨ d = 8) :
    trefoilSigma (inOverDart trefoil_isAlternatingKnotDiagram d) = d := by
  rw [trefoil_inOverDart]
  rcases hd with rfl | rfl | rfl <;> decide

@[category API, AMS 57]
lemma trefoil_under_cases {d : Fin 12}
    (hd : d ∈ inUnderDarts trefoilIsOver trefoilIsIncoming) :
    d = 0 ∨ d = 4 ∨ d = 8 := by
  rw [trefoil_inUnderDarts] at hd
  simpa using hd

set_option maxHeartbeats 2000000 in
/-- The Alexander polynomial of the alternating trefoil is `±(1 - t + t^2)`. -/
@[category test, AMS 57]
theorem alexanderPoly_trefoil :
    alexanderPoly trefoil_isAlternatingKnotDiagram = 1 - X + X ^ 2 ∨
      alexanderPoly trefoil_isAlternatingKnotDiagram = -(1 - X + X ^ 2) := by
  let h := trefoil_isAlternatingKnotDiagram
  let n := numOrbits trefoilSigma
  have hn : n = 3 := trefoil_numOrbits
  let under := inUnderDarts trefoilIsOver trefoilIsIncoming
  let eA : under ≃ Fin n := under.equivFinOfCardEq (card_inUnderDarts h)
  let arcIndex (d : Fin 12) : Fin n := eA ⟨arcEnd h d, arcEnd_mem h d⟩
  let entry (i j : Fin n) : Polynomial ℤ :=
    let u := (eA.symm i).1
    let o := inOverDart h u
    let iArc := i
    let jArc := arcIndex (trefoilSigma (trefoilSigma u))
    let kArc := arcIndex o
    let positive := trefoilSigma o = u
    let add := fun col z => if j = col then z else 0
    if positive then add iArc 1 + add jArc (-X) + add kArc (X - 1)
    else add iArc (-X) + add jArc 1 + add kArc (X - 1)
  have hpoly : alexanderPoly h =
      if n = 0 then 1 else if n = 1 then 1 else
        Matrix.det (fun i j : Fin (n - 1) =>
          entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) := by
    simp [alexanderPoly, n, under, eA, arcIndex, entry]
  simp [hpoly, hn]
  -- The deleted row and column are those of index `0`.
  let a : Fin 12 := (eA.symm ⟨0, by omega⟩).1
  let b : Fin 12 := (eA.symm ⟨1, by omega⟩).1
  let c : Fin 12 := (eA.symm ⟨2, by omega⟩).1
  have ha : a = 0 ∨ a = 4 ∨ a = 8 := trefoil_under_cases (eA.symm ⟨0, by omega⟩).2
  have hb : b = 0 ∨ b = 4 ∨ b = 8 := trefoil_under_cases (eA.symm ⟨1, by omega⟩).2
  have hc : c = 0 ∨ c = 4 ∨ c = 8 := trefoil_under_cases (eA.symm ⟨2, by omega⟩).2
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        apply eA.symm.injective
        exact Subtype.ext heq
      cases this
    · intro heq
      have : (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
        apply eA.symm.injective
        exact Subtype.ext heq
      cases this
    · intro heq
      have : (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
        apply eA.symm.injective
        exact Subtype.ext heq
      cases this
  -- Arc indices of the outgoing under dart and the incoming over dart.
  have jArc0 : arcIndex (trefoilSigma (trefoilSigma 0)) = eA ⟨8, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_out_under, trefoil_arcEnd, trefoilArcEndFun]
  have jArc4 : arcIndex (trefoilSigma (trefoilSigma 4)) = eA ⟨0, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_out_under, trefoil_arcEnd, trefoilArcEndFun]
  have jArc8 : arcIndex (trefoilSigma (trefoilSigma 8)) = eA ⟨4, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_out_under, trefoil_arcEnd, trefoilArcEndFun]
  have kArc0 : arcIndex (inOverDart h 0) = eA ⟨4, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_inOverDart, trefoil_arcEnd, trefoilArcEndFun]
  have kArc4 : arcIndex (inOverDart h 4) = eA ⟨8, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_inOverDart, trefoil_arcEnd, trefoilArcEndFun]
  have kArc8 : arcIndex (inOverDart h 8) = eA ⟨0, by decide⟩ := by
    apply congrArg eA
    apply Subtype.ext
    simp [trefoil_inOverDart, trefoil_arcEnd, trefoilArcEndFun]
  -- Finish by cases on the deleted arc.
  have hnm : n - 1 = 2 := by omega
  let A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := fun i j =>
    entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩
  have hdetA : A.det =
      entry ⟨1, by omega⟩ ⟨1, by omega⟩ * entry ⟨2, by omega⟩ ⟨2, by omega⟩ -
        entry ⟨1, by omega⟩ ⟨2, by omega⟩ * entry ⟨2, by omega⟩ ⟨1, by omega⟩ := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hdet :
      Matrix.det (fun i j : Fin (n - 1) =>
        entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) = A.det := by
    let e : Fin (n - 1) ≃ Fin 2 := finCongr hnm
    have hA : (fun i j : Fin (n - 1) =>
        entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) =
        A.submatrix e e := by
      funext i j
      simp only [A]
      apply congrArg₂ entry <;> apply Fin.ext <;> simp [e]
    rw [hA, Matrix.det_submatrix_equiv_self]
  rw [hdet, hdetA]
  have idx_of {d : Fin 12} {i : Fin n} (hd : d ∈ under)
      (hi : (eA.symm i).1 = d) : eA ⟨d, hd⟩ = i := by
    apply eA.symm.injective
    apply Subtype.ext
    simpa using hi.symm
  have eval (i j : Fin n) (u : Fin 12) (hu : u = 0 ∨ u = 4 ∨ u = 8)
      (hiu : (eA.symm i).1 = u) :
      entry i j =
        (if j = i then 1 else 0) +
          (if j = arcIndex (trefoilSigma (trefoilSigma u)) then -X else 0) +
            (if j = arcIndex (inOverDart h u) then X - 1 else 0) := by
    have hpos := trefoil_positive u hu
    simp [entry, hiu, hpos]
  -- The six ordered pairs of remaining arcs give `±(1 - t + t^2)`.
  rcases ha with ha0 | ha4 | ha8
  · have hb' : b = 4 ∨ b = 8 := by
      rcases hb with hb0 | hb4 | hb8
      · exact (hne.1 (ha0.trans hb0.symm)).elim
      · exact Or.inl hb4
      · exact Or.inr hb8
    rcases hb' with hb4 | hb8
    · have hc8 : c = 8 := by
        rcases hc with hc0 | hc4 | hc8
        · exact (hne.2.1 (ha0.trans hc0.symm)).elim
        · exact (hne.2.2 (hb4.trans hc4.symm)).elim
        · exact hc8
      have i0 : eA ⟨0, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha0
      have i4 : eA ⟨4, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb4
      have i8 : eA ⟨8, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc8
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 4 (by decide) hb4, jArc4, kArc4, i0, i8]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = X - 1 := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 4 (by decide) hb4, jArc4, kArc4, i0, i8]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = -X := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 8 (by decide) hc8, jArc8, kArc8, i0, i4]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 8 (by decide) hc8, jArc8, kArc8, i0, i4]
        simp
      left
      rw [e11, e12, e21, e22]
      ring
    · have hc4 : c = 4 := by
        rcases hc with hc0 | hc4 | hc8
        · exact (hne.2.1 (ha0.trans hc0.symm)).elim
        · exact hc4
        · exact (hne.2.2 (hb8.trans hc8.symm)).elim
      have i0 : eA ⟨0, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha0
      have i8 : eA ⟨8, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb8
      have i4 : eA ⟨4, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc4
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 8 (by decide) hb8, jArc8, kArc8, i0, i4]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = -X := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 8 (by decide) hb8, jArc8, kArc8, i0, i4]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = X - 1 := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 4 (by decide) hc4, jArc4, kArc4, i0, i8]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 4 (by decide) hc4, jArc4, kArc4, i0, i8]
        simp
      left
      rw [e11, e12, e21, e22]
      ring
  · have hb' : b = 0 ∨ b = 8 := by
      rcases hb with hb0 | hb4 | hb8
      · exact Or.inl hb0
      · exact (hne.1 (ha4.trans hb4.symm)).elim
      · exact Or.inr hb8
    rcases hb' with hb0 | hb8
    · have hc8 : c = 8 := by
        rcases hc with hc0 | hc4 | hc8
        · exact (hne.2.2 (hb0.trans hc0.symm)).elim
        · exact (hne.2.1 (ha4.trans hc4.symm)).elim
        · exact hc8
      have i4 : eA ⟨4, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha4
      have i0 : eA ⟨0, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb0
      have i8 : eA ⟨8, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc8
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 0 (by decide) hb0, jArc0, kArc0, i4, i8]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = -X := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 0 (by decide) hb0, jArc0, kArc0, i4, i8]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = X - 1 := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 8 (by decide) hc8, jArc8, kArc8, i0, i4]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 8 (by decide) hc8, jArc8, kArc8, i0, i4]
        simp
      left
      rw [e11, e12, e21, e22]
      ring
    · have hc0 : c = 0 := by
        rcases hc with hc0 | hc4 | hc8
        · exact hc0
        · exact (hne.2.1 (ha4.trans hc4.symm)).elim
        · exact (hne.2.2 (hb8.trans hc8.symm)).elim
      have i4 : eA ⟨4, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha4
      have i8 : eA ⟨8, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb8
      have i0 : eA ⟨0, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc0
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 8 (by decide) hb8, jArc8, kArc8, i0, i4]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = X - 1 := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 8 (by decide) hb8, jArc8, kArc8, i0, i4]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = -X := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 0 (by decide) hc0, jArc0, kArc0, i4, i8]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 0 (by decide) hc0, jArc0, kArc0, i4, i8]
        simp
      left
      rw [e11, e12, e21, e22]
      ring
  · have hb' : b = 0 ∨ b = 4 := by
      rcases hb with hb0 | hb4 | hb8
      · exact Or.inl hb0
      · exact Or.inr hb4
      · exact (hne.1 (ha8.trans hb8.symm)).elim
    rcases hb' with hb0 | hb4
    · have hc4 : c = 4 := by
        rcases hc with hc0 | hc4 | hc8
        · exact (hne.2.2 (hb0.trans hc0.symm)).elim
        · exact hc4
        · exact (hne.2.1 (ha8.trans hc8.symm)).elim
      have i8 : eA ⟨8, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha8
      have i0 : eA ⟨0, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb0
      have i4 : eA ⟨4, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc4
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 0 (by decide) hb0, jArc0, kArc0, i4, i8]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = X - 1 := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 0 (by decide) hb0, jArc0, kArc0, i4, i8]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = -X := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 4 (by decide) hc4, jArc4, kArc4, i0, i8]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 4 (by decide) hc4, jArc4, kArc4, i0, i8]
        simp
      left
      rw [e11, e12, e21, e22]
      ring
    · have hc0 : c = 0 := by
        rcases hc with hc0 | hc4 | hc8
        · exact hc0
        · exact (hne.2.2 (hb4.trans hc4.symm)).elim
        · exact (hne.2.1 (ha8.trans hc8.symm)).elim
      have i8 : eA ⟨8, by decide⟩ = ⟨0, by omega⟩ := idx_of (by decide) ha8
      have i4 : eA ⟨4, by decide⟩ = ⟨1, by omega⟩ := idx_of (by decide) hb4
      have i0 : eA ⟨0, by decide⟩ = ⟨2, by omega⟩ := idx_of (by decide) hc0
      have e11 : entry ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
        rw [eval ⟨1, by omega⟩ ⟨1, by omega⟩ 4 (by decide) hb4, jArc4, kArc4, i0, i8]
        simp
      have e12 : entry ⟨1, by omega⟩ ⟨2, by omega⟩ = -X := by
        rw [eval ⟨1, by omega⟩ ⟨2, by omega⟩ 4 (by decide) hb4, jArc4, kArc4, i0, i8]
        simp
      have e21 : entry ⟨2, by omega⟩ ⟨1, by omega⟩ = X - 1 := by
        rw [eval ⟨2, by omega⟩ ⟨1, by omega⟩ 0 (by decide) hc0, jArc0, kArc0, i4, i8]
        simp
      have e22 : entry ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
        rw [eval ⟨2, by omega⟩ ⟨2, by omega⟩ 0 (by decide) hc0, jArc0, kArc0, i4, i8]
        simp
      left
      rw [e11, e12, e21, e22]
      ring

/-- Negating a polynomial preserves the trapezoidal property. -/
@[category test, AMS 57]
theorem isTrapezoidal_neg {p : Polynomial ℤ} (hp : IsTrapezoidal p) :
    IsTrapezoidal (-p) := by
  obtain ⟨hp0, L, R, hrest⟩ := hp
  refine ⟨neg_ne_zero.mpr hp0, L, R, ?_⟩
  simpa [natDegree_neg, natTrailingDegree_neg, coeff_neg, abs_neg] using hrest


/-- Conjugating a permutation preserves its number of orbits. -/
@[category API, AMS 57]
lemma numOrbits_conj {D : Type*} [Fintype D] [DecidableEq D] (g τ : Perm D) :
    numOrbits (g * τ * g⁻¹) = numOrbits τ := by
  have hsc : ∀ x y : D, SameCycle (g * τ * g⁻¹) x y ↔ SameCycle τ (g⁻¹ x) (g⁻¹ y) := by
    intro x y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      simp [Perm.mul_apply]
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply, hk]
      simp
  have horb : ∀ d : D, (orbitOf (g * τ * g⁻¹) d).image (fun x => g⁻¹ x) = orbitOf τ (g⁻¹ d) := by
    intro d
    ext x
    rw [Finset.mem_image, mem_orbitOf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hsc d y).mp (mem_orbitOf.mp hy)
    · intro hx
      exact ⟨g x, mem_orbitOf.mpr ((hsc d (g x)).mpr (by simpa using hx)), by simp⟩
  unfold numOrbits
  refine Finset.card_bij (fun s _ => s.image (fun x => g⁻¹ x)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨g⁻¹ d, Finset.mem_univ _, (horb d).symm⟩
  · intro s₁ _ s₂ _ heq
    ext x
    have h := Finset.ext_iff.mp heq (g⁻¹ x)
    simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at h
    exact h
  · intro s hs
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨orbitOf (g * τ * g⁻¹) (g d), Finset.mem_image.mpr ⟨g d, Finset.mem_univ _, rfl⟩, ?_⟩
    simpa using horb (g d)

/-- Inverting a permutation preserves its number of orbits. -/
@[category API, AMS 57]
lemma numOrbits_inv {D : Type*} [Fintype D] [DecidableEq D] (τ : Perm D) :
    numOrbits τ⁻¹ = numOrbits τ := by
  have horb : ∀ d : D, orbitOf τ⁻¹ d = orbitOf τ d := by
    intro d
    ext x
    simp [mem_orbitOf, Equiv.Perm.sameCycle_inv]
  unfold numOrbits
  congr 1
  ext s
  simp [horb]

/-- The mirror trefoil diagram, obtained by reversing the cyclic crossing orientation
`trefoilSigma` to `trefoilSigma⁻¹` so that every crossing is negative. -/
@[category API, AMS 57]
lemma mirrorTrefoil_isAlternatingKnotDiagram :
    IsAlternatingKnotDiagram trefoilAlpha trefoilSigma⁻¹ trefoilIsOver trefoilIsIncoming := by
  have h := trefoil_isAlternatingKnotDiagram
  have hsq : trefoilSigma⁻¹ ^ 2 = trefoilSigma ^ 2 := by
    have h4 : trefoilSigma ^ 4 = 1 := h.sigma_four
    have h2 : trefoilSigma ^ 2 * trefoilSigma ^ 2 = 1 := by simpa [← pow_add] using h4
    calc
      trefoilSigma⁻¹ ^ 2 = (trefoilSigma ^ 2)⁻¹ := inv_pow _ _
      _ = trefoilSigma ^ 2 := inv_eq_of_mul_eq_one_right h2
  have hsq_app : ∀ d, trefoilSigma⁻¹ (trefoilSigma⁻¹ d) = trefoilSigma (trefoilSigma d) := by
    intro d
    have := Equiv.Perm.congr_fun hsq d
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  have hsc : ∀ d x, SameCycle trefoilSigma⁻¹ d x ↔ SameCycle trefoilSigma d x := fun _ _ =>
    Equiv.Perm.sameCycle_inv
  have hstep : strandStep trefoilAlpha trefoilSigma⁻¹ trefoilIsIncoming =
      strandStep trefoilAlpha trefoilSigma trefoilIsIncoming := by
    funext d; simp only [strandStep]; rw [hsq_app d]
  refine ⟨h.alpha_sq, h.alpha_free, ?_, ?_, ?_, ?_, ?_, ?_, h.over_edge, h.incoming_edge, ?_,
    ?_, ?_, ?_⟩
  · rw [inv_pow, h.sigma_four, inv_one]
  · intro d
    refine ⟨fun hd => ?_, ?_⟩
    · have := congrArg trefoilSigma hd
      simp at this
      exact (h.sigma_free d).1 this.symm
    · rw [hsq_app]; exact (h.sigma_free d).2
  · have ha : trefoilAlpha⁻¹ = trefoilAlpha :=
      inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h.alpha_sq)
    have hconj : (trefoilSigma⁻¹ * trefoilAlpha)⁻¹ =
        trefoilAlpha * (trefoilSigma * trefoilAlpha) * trefoilAlpha⁻¹ := by
      rw [mul_inv_rev, inv_inv, ha]
      have hsqa : trefoilAlpha * trefoilAlpha = 1 := by simpa [pow_two] using h.alpha_sq
      rw [mul_assoc, mul_assoc, hsqa, mul_one]
    have horb2 : numOrbits (trefoilSigma⁻¹ * trefoilAlpha) =
        numOrbits (trefoilSigma * trefoilAlpha) := by
      rw [← numOrbits_inv (trefoilSigma⁻¹ * trefoilAlpha), hconj, numOrbits_conj]
    rw [numOrbits_inv, horb2]
    exact h.planar
  · rw [hsq]; exact h.knot
  · intro d; rw [hsq_app]; exact h.over_opposite d
  · intro d
    have := h.over_turn (trefoilSigma⁻¹ d)
    simpa using this.symm
  · intro d; rw [hsq_app]; exact h.incoming_through d
  · intro d; simpa [hsc] using h.unique_in_under d
  · intro d; simpa [hsc] using h.unique_in_over d
  · intro d; rw [hstep]; exact h.under_ahead d

set_option maxHeartbeats 2000000 in
/-- Diagram-level negative-crossing test: the mirror trefoil (all crossings negative) has
Alexander polynomial `±(1 - t + t^2)`. -/
@[category test, AMS 57]
theorem alexanderPoly_mirrorTrefoil :
    alexanderPoly mirrorTrefoil_isAlternatingKnotDiagram = 1 - X + X ^ 2 ∨
      alexanderPoly mirrorTrefoil_isAlternatingKnotDiagram = -(1 - X + X ^ 2) := by
  let h := mirrorTrefoil_isAlternatingKnotDiagram
  let h0 := trefoil_isAlternatingKnotDiagram
  have hsc : ∀ d x, SameCycle trefoilSigma⁻¹ d x ↔ SameCycle trefoilSigma d x := fun _ _ =>
    Equiv.Perm.sameCycle_inv
  let n := numOrbits trefoilSigma⁻¹
  have hn : n = 3 := by
    dsimp [n]
    rw [numOrbits_inv, trefoil_numOrbits]
  have hsq_app : ∀ d, trefoilSigma⁻¹ (trefoilSigma⁻¹ d) = trefoilSigma (trefoilSigma d) := by
    intro d
    have h4 : trefoilSigma ^ 4 = 1 := h0.sigma_four
    have h2 : trefoilSigma ^ 2 * trefoilSigma ^ 2 = 1 := by simpa [← pow_add] using h4
    have hsq : trefoilSigma⁻¹ ^ 2 = trefoilSigma ^ 2 := by
      calc trefoilSigma⁻¹ ^ 2 = (trefoilSigma ^ 2)⁻¹ := inv_pow _ _
      _ = trefoilSigma ^ 2 := inv_eq_of_mul_eq_one_right h2
    have := Equiv.Perm.congr_fun hsq d
    simpa [pow_two, Equiv.Perm.mul_apply] using this
  have hstep : strandStep trefoilAlpha trefoilSigma⁻¹ trefoilIsIncoming =
      strandStep trefoilAlpha trefoilSigma trefoilIsIncoming := by
    funext d; simp only [strandStep]; rw [hsq_app d]
  have harc : ∀ d, arcEnd h d = trefoilArcEndFun d := by
    intro d
    have : arcEnd h d = arcEnd h0 d := by simp [arcEnd, hstep]
    rw [this, trefoil_arcEnd]
  have hover : ∀ d, inOverDart h d = inOverDart h0 d := by
    intro d
    have hs := inOverDart_spec h d
    exact (h0.unique_in_over d).unique ⟨(hsc d _).mp hs.1, hs.2.1, hs.2.2⟩ (inOverDart_spec h0 d)
  have hneg : ∀ u, u = 0 ∨ u = 4 ∨ u = 8 → ¬ (trefoilSigma⁻¹ (inOverDart h u) = u) := by
    intro u hu heq
    rw [hover u, trefoil_inOverDart] at heq
    have h1 : (⟨u.1 / 4 * 4 + 3, by have := u.2; omega⟩ : Fin 12) = trefoilSigma u := by
      have := congrArg trefoilSigma heq
      simpa using this
    rw [trefoilSigma_apply] at h1
    rcases hu with rfl | rfl | rfl <;> simp [trefoilSigmaFun, Fin.ext_iff] at h1
  let under := inUnderDarts trefoilIsOver trefoilIsIncoming
  let eA : under ≃ Fin n := under.equivFinOfCardEq (card_inUnderDarts h)
  let arcIndex (d : Fin 12) : Fin n := eA ⟨arcEnd h d, arcEnd_mem h d⟩
  let entry (i j : Fin n) : Polynomial ℤ :=
    let u := (eA.symm i).1
    let o := inOverDart h u
    let iArc := i
    let jArc := arcIndex (trefoilSigma⁻¹ (trefoilSigma⁻¹ u))
    let kArc := arcIndex o
    let positive := trefoilSigma⁻¹ o = u
    let add := fun col z => if j = col then z else 0
    if positive then add iArc 1 + add jArc (-X) + add kArc (X - 1)
    else add iArc (-X) + add jArc 1 + add kArc (X - 1)
  have hpoly : alexanderPoly h =
      if n = 0 then 1 else if n = 1 then 1 else
        Matrix.det (fun i j : Fin (n - 1) =>
          entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) := by
    simp [alexanderPoly, n, under, eA, arcIndex, entry]
  simp [hpoly, hn]
  let a : Fin 12 := (eA.symm ⟨0, by omega⟩).1
  let b : Fin 12 := (eA.symm ⟨1, by omega⟩).1
  let c : Fin 12 := (eA.symm ⟨2, by omega⟩).1
  have ha : a = 0 ∨ a = 4 ∨ a = 8 := trefoil_under_cases (eA.symm ⟨0, by omega⟩).2
  have hb : b = 0 ∨ b = 4 ∨ b = 8 := trefoil_under_cases (eA.symm ⟨1, by omega⟩).2
  have hc : c = 0 ∨ c = 4 ∨ c = 8 := trefoil_under_cases (eA.symm ⟨2, by omega⟩).2
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq; have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := eA.symm.injective (Subtype.ext heq); cases this
    · intro heq; have : (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ := eA.symm.injective (Subtype.ext heq); cases this
    · intro heq; have : (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := eA.symm.injective (Subtype.ext heq); cases this
  have jArc0 : arcIndex (trefoilSigma⁻¹ (trefoilSigma⁻¹ 0)) = eA ⟨8, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; change arcEnd h (trefoilSigma⁻¹ (trefoilSigma⁻¹ 0)) = 8; rw [hsq_app, trefoil_out_under 0 (by decide)]; simp [harc, trefoilArcEndFun]
  have jArc4 : arcIndex (trefoilSigma⁻¹ (trefoilSigma⁻¹ 4)) = eA ⟨0, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; change arcEnd h (trefoilSigma⁻¹ (trefoilSigma⁻¹ 4)) = 0; rw [hsq_app, trefoil_out_under 4 (by decide)]; simp [harc, trefoilArcEndFun]
  have jArc8 : arcIndex (trefoilSigma⁻¹ (trefoilSigma⁻¹ 8)) = eA ⟨4, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; change arcEnd h (trefoilSigma⁻¹ (trefoilSigma⁻¹ 8)) = 4; rw [hsq_app, trefoil_out_under 8 (by decide)]; simp [harc, trefoilArcEndFun]
  have kArc0 : arcIndex (inOverDart h 0) = eA ⟨4, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; simp [hover, trefoil_inOverDart, harc, trefoilArcEndFun]
  have kArc4 : arcIndex (inOverDart h 4) = eA ⟨8, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; simp [hover, trefoil_inOverDart, harc, trefoilArcEndFun]
  have kArc8 : arcIndex (inOverDart h 8) = eA ⟨0, by decide⟩ := by
    apply congrArg eA; apply Subtype.ext; simp [hover, trefoil_inOverDart, harc, trefoilArcEndFun]
  have hnm : n - 1 = 2 := by omega
  let A : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := fun i j =>
    entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩
  have hdetA : A.det =
      entry ⟨1, by omega⟩ ⟨1, by omega⟩ * entry ⟨2, by omega⟩ ⟨2, by omega⟩ -
        entry ⟨1, by omega⟩ ⟨2, by omega⟩ * entry ⟨2, by omega⟩ ⟨1, by omega⟩ := by
    rw [Matrix.det_fin_two]; simp [A]
  have hdet :
      Matrix.det (fun i j : Fin (n - 1) =>
        entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) = A.det := by
    let e : Fin (n - 1) ≃ Fin 2 := finCongr hnm
    have hA : (fun i j : Fin (n - 1) =>
        entry ⟨i.1 + 1, by have := i.2; omega⟩ ⟨j.1 + 1, by have := j.2; omega⟩) =
        A.submatrix e e := by
      funext i j; simp only [A]; apply congrArg₂ entry <;> apply Fin.ext <;> simp [e]
    rw [hA, Matrix.det_submatrix_equiv_self]
  rw [hdet, hdetA]
  have idx_of {d : Fin 12} {i : Fin n} (hd : d ∈ under)
      (hi : (eA.symm i).1 = d) : eA ⟨d, hd⟩ = i := by
    apply eA.symm.injective; apply Subtype.ext; simpa using hi.symm
  have eval (i j : Fin n) (u : Fin 12) (hu : u = 0 ∨ u = 4 ∨ u = 8)
      (hiu : (eA.symm i).1 = u) :
      entry i j =
        (if j = i then -X else 0) +
          (if j = arcIndex (trefoilSigma⁻¹ (trefoilSigma⁻¹ u)) then 1 else 0) +
            (if j = arcIndex (inOverDart h u) then X - 1 else 0) := by
    dsimp only [entry]
    rw [hiu]
    simp only [ite_eq_right_iff]
    intro hpos
    exact (hneg u hu hpos).elim
  rcases ha with ha0 | ha4 | ha8
  · have hb' : b = 4 ∨ b = 8 := by rcases hb with h1 | h1 | h1 <;> [exact (hne.1 (ha0.trans h1.symm)).elim; exact Or.inl h1; exact Or.inr h1]
    rcases hb' with hb4 | hb8
    · have hc8 : c = 8 := by rcases hc with h1 | h1 | h1 <;> [exact (hne.2.1 (ha0.trans h1.symm)).elim; exact (hne.2.2 (hb4.trans h1.symm)).elim; exact h1]
      have i0 := idx_of (by decide) ha0; have i4 := idx_of (by decide) hb4; have i8 := idx_of (by decide) hc8
      rw [eval _ _ 4 (by decide) hb4, eval _ _ 8 (by decide) hc8, eval _ _ 4 (by decide) hb4, eval _ _ 8 (by decide) hc8, jArc4, kArc4, jArc8, kArc8, i0, i4, i8]
      left; simp; ring
    · have hc4 : c = 4 := by rcases hc with h1 | h1 | h1 <;> [exact (hne.2.1 (ha0.trans h1.symm)).elim; exact h1; exact (hne.2.2 (hb8.trans h1.symm)).elim]
      have i0 := idx_of (by decide) ha0; have i8 := idx_of (by decide) hb8; have i4 := idx_of (by decide) hc4
      rw [eval _ _ 8 (by decide) hb8, eval _ _ 4 (by decide) hc4, eval _ _ 8 (by decide) hb8, eval _ _ 4 (by decide) hc4, jArc4, kArc4, jArc8, kArc8, i0, i4, i8]
      left; simp; ring
  · have hb' : b = 0 ∨ b = 8 := by rcases hb with h1 | h1 | h1 <;> [exact Or.inl h1; exact (hne.1 (ha4.trans h1.symm)).elim; exact Or.inr h1]
    rcases hb' with hb0 | hb8
    · have hc8 : c = 8 := by rcases hc with h1 | h1 | h1 <;> [exact (hne.2.2 (hb0.trans h1.symm)).elim; exact (hne.2.1 (ha4.trans h1.symm)).elim; exact h1]
      have i4 := idx_of (by decide) ha4; have i0 := idx_of (by decide) hb0; have i8 := idx_of (by decide) hc8
      rw [eval _ _ 0 (by decide) hb0, eval _ _ 8 (by decide) hc8, eval _ _ 0 (by decide) hb0, eval _ _ 8 (by decide) hc8, jArc0, kArc0, jArc8, kArc8, i0, i4, i8]
      left; simp; ring
    · have hc0 : c = 0 := by rcases hc with h1 | h1 | h1 <;> [exact h1; exact (hne.2.1 (ha4.trans h1.symm)).elim; exact (hne.2.2 (hb8.trans h1.symm)).elim]
      have i4 := idx_of (by decide) ha4; have i8 := idx_of (by decide) hb8; have i0 := idx_of (by decide) hc0
      rw [eval _ _ 8 (by decide) hb8, eval _ _ 0 (by decide) hc0, eval _ _ 8 (by decide) hb8, eval _ _ 0 (by decide) hc0, jArc0, kArc0, jArc8, kArc8, i0, i4, i8]
      left; simp; ring
  · have hb' : b = 0 ∨ b = 4 := by rcases hb with h1 | h1 | h1 <;> [exact Or.inl h1; exact Or.inr h1; exact (hne.1 (ha8.trans h1.symm)).elim]
    rcases hb' with hb0 | hb4
    · have hc4 : c = 4 := by rcases hc with h1 | h1 | h1 <;> [exact (hne.2.2 (hb0.trans h1.symm)).elim; exact h1; exact (hne.2.1 (ha8.trans h1.symm)).elim]
      have i8 := idx_of (by decide) ha8; have i0 := idx_of (by decide) hb0; have i4 := idx_of (by decide) hc4
      rw [eval _ _ 0 (by decide) hb0, eval _ _ 4 (by decide) hc4, eval _ _ 0 (by decide) hb0, eval _ _ 4 (by decide) hc4, jArc0, kArc0, jArc4, kArc4, i0, i4, i8]
      left; simp; ring
    · have hc0 : c = 0 := by rcases hc with h1 | h1 | h1 <;> [exact h1; exact (hne.2.2 (hb4.trans h1.symm)).elim; exact (hne.2.1 (ha8.trans h1.symm)).elim]
      have i8 := idx_of (by decide) ha8; have i4 := idx_of (by decide) hb4; have i0 := idx_of (by decide) hc0
      rw [eval _ _ 4 (by decide) hb4, eval _ _ 0 (by decide) hc0, eval _ _ 4 (by decide) hb4, eval _ _ 0 (by decide) hc0, jArc0, kArc0, jArc4, kArc4, i0, i4, i8]
      left; simp; ring

end FoxTrapezoidalConjecture
