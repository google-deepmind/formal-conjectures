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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Proofs, Schwartz–Zippel, LFKN Sum-Check, and Positive Algebrization

This file formalizes foundational algebraic interactive proof machinery over arbitrary integral
domains and finite fields:

## Main Definitions and Results

1. **Schwartz–Zippel Lemma (1979/1980) and Polynomial Identity Testing (`PIT`)**:
   - `ComplexityTheory.schwartz_zippel`: over any integral domain `R`, a nonzero `n`-variate
     polynomial `P : MvPolynomial (Fin n) R` of total degree `≤ d` vanishes on at most a `d / |S|`
     fraction of `S^n` (`S.card * zeros.card ≤ d * S.card ^ n`).
   - `ComplexityTheory.schwartz_zippel_prob`: rational probability form `zeros.card / |S|^n ≤ d / |S|`.
   - `ComplexityTheory.pit_soundness`: two distinct polynomials of total degree `≤ d` agree on at
     most a `d / |S|` fraction of `S^n`.

2. **Public-Coin Interactive Proofs & LFKN (1992) Sum-Check Protocol**:
   - `ComplexityTheory.SumCheckProver F n`: adaptive `n`-round prover sending a univariate
     polynomial `g_i : Polynomial F` given prior verifier challenges `Fin i → F`.
   - `ComplexityTheory.sumcheckAccepts` and `ComplexityTheory.sumcheckAcceptProb`: the Sum-Check
     verifier and its exact rational acceptance probability over `Fin n → F`.
   - `ComplexityTheory.honestSumCheckProver` and `ComplexityTheory.boolCubeSum`: the honest prover
     and Boolean-hypercube sum `∑ b ∈ {0,1}^n, P(b)`.
   - `ComplexityTheory.sumcheck_completeness`: if every variable has individual degree `≤ d` and
     `H = boolCubeSum P`, the honest prover is accepted with probability `1`.
   - `ComplexityTheory.sumcheck_soundness`: if every variable has individual degree `≤ d` and
     `H ≠ boolCubeSum P`, every adaptive prover is accepted with probability `≤ n * d / |F|`.
   - `ComplexityTheory.sumcheckAccepts_congr_eval`: the verifier queries `P` only once, at the
     single final challenge vector `r`.

3. **Arithmetization of `#SAT` / `UNSAT` and Positive Algebrization Bridge**:
   - `ComplexityTheory.IPClause`, `ComplexityTheory.IPCNF`, `ComplexityTheory.satCount`, and
     `ComplexityTheory.arithmetizeCNF`: CNF arithmetization preserving truth values on `{0, 1}^n`
     (`arithmetizeCNF_eval_bool`), summing to `satCount φ` (`arithmetizeCNF_boolCubeSum`), with
     individual variable degree `≤ φ.length` (`arithmetizeCNF_degreeOf_le`).
   - `ComplexityTheory.sharpSAT_sumcheck_ip` and `ComplexityTheory.unsat_sumcheck_ip`: over
     `ZMod p` for prime `p > max (2^n) (3 * n * φ.length)`, Sum-Check yields a public-coin
     interactive proof for `#SAT` and `UNSAT` with completeness `1` and soundness `≤ 1 / 3`.
   - `ComplexityTheory.multilinearExtPoly` and `ComplexityTheory.algebrizing_sumcheck_oracle`:
     positive algebrization witness — for any Boolean oracle slice `A : (Fin n → Bool) → Bool`,
     its multilinear extension `multilinearExtPoly (ZMod p) A` has individual degree `≤ 1` and
     supports a Sum-Check IP for counting `|{w | A w = true}|` making a single final query to
     `multilinearExtPoly (ZMod p) A` with completeness `1` and soundness `≤ n / p`.

4. **Optimal-Prover Game-Tree Recurrence (`IP ⊆ PSPACE`)**:
   - `ComplexityTheory.PublicCoinVerifier`, `ComplexityTheory.PublicCoinProver`,
     `ComplexityTheory.acceptProb`, and `ComplexityTheory.optAcceptProb`: general `n`-round
     public-coin interactive proofs and their exact recursive max-average game-tree value.
   - `ComplexityTheory.acceptProb_le_optAcceptProb` and `ComplexityTheory.exists_optimal_prover`:
     no adaptive prover exceeds `optAcceptProb V`, and an explicit recursive `optimalProver`
     achieves it.
   - `ComplexityTheory.optSumCheckProb`, `ComplexityTheory.sumcheckAcceptProb_le_optSumCheckProb`,
     and `ComplexityTheory.exists_optimal_sumcheck_prover`: exact specialization to Sum-Check.

*References:*
- J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*,
  J. ACM 27(4), 1980, 701–717.
- R. Zippel, *Probabilistic algorithms for sparse polynomials*, EUROSAM 1979, 216–226.
- C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*,
  J. ACM 39(4), 1992, 859–868.
- A. Shamir, *IP = PSPACE*, J. ACM 39(4), 1992, 869–877.
- S. Aaronson and A. Wigderson, *Algebrization: A new barrier in complexity theory*,
  ACM Trans. Comput. Theory 1(1), 2009, Article 2.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Combinatorial & Algebraic Helpers -/

/-- Decompose a filtered product `S^{n+1}` into a sum over the `n`-dimensional tail `S^n`
of the filtered 1-dimensional fibers in `S`. -/
theorem card_filter_piFinset_succ {α : Type*} [DecidableEq α] {n : ℕ} (S : Finset α)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    ((Fintype.piFinset fun _ : Fin (n + 1) => S).filter P).card =
      ∑ b ∈ (Fintype.piFinset fun _ : Fin n => S),
        (S.filter fun x => P (Fin.cons x b)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨Fin.tail a, a 0⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
    rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter]
    refine ⟨fun i => ha.1 i.succ, ha.1 0, ?_⟩
    simpa [Fin.cons_self_tail] using ha.2
  · intro a₁ _ a₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rw [← Fin.cons_self_tail a₁, ← Fin.cons_self_tail a₂, h.1, h.2]
  · intro ⟨b, x⟩ hbx
    rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter] at hbx
    refine ⟨Fin.cons x b, ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Fin.cases hbx.2.1 (fun j => hbx.1 j) i, hbx.2.2⟩
    · simp

/-- Decompose a filtered `Fin (n + 1) → α` over `Finset.univ` by its first coordinate. -/
theorem card_filter_univ_succ {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ x : α, (Finset.univ.filter fun t : Fin n → α => P (Fin.cons x t)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨a 0, Fin.tail a⟩) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, by simpa [Fin.cons_self_tail] using ha.2⟩
  · intro a₁ _ a₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rw [← Fin.cons_self_tail a₁, ← Fin.cons_self_tail a₂, h.1, h.2]
  · intro ⟨x, t⟩ hxt
    rw [Finset.mem_sigma, Finset.mem_filter] at hxt
    exact ⟨Fin.cons x t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxt.2.2⟩, by simp⟩

/-- A nonzero univariate polynomial over an integral domain has at most `p.natDegree` roots in any
finite set `S`. -/
theorem card_roots_in_finset_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (p : Polynomial R) (hp : p ≠ 0) (S : Finset R) :
    (S.filter fun x => p.eval x = 0).card ≤ p.natDegree := by
  have hsub : (S.filter fun x => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact hx.2
  calc
    (S.filter fun x => p.eval x = 0).card
        ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Negation preserves the total degree of a multivariate polynomial. -/
theorem totalDegree_neg_le {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    (-P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hm' : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    simpa [MvPolynomial.coeff_neg] using hm
  exact MvPolynomial.le_totalDegree hm'

/-- The total degree of a difference is bounded by the maximum of the two total degrees. -/
theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add P (-Q)).trans (max_le_max le_rfl (totalDegree_neg_le Q))

/-- Negation preserves individual variable degree. -/
theorem degreeOf_neg_le {σ R : Type*} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (-P).degreeOf i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hm' : m ∈ P.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    simpa [MvPolynomial.coeff_neg] using hm
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hm'

/-- Individual variable degree of a difference is bounded by the maximum of the two degrees. -/
theorem degreeOf_sub_le {σ R : Type*} [CommRing R] (i : σ) (P Q : MvPolynomial σ R) :
    (P - Q).degreeOf i ≤ max (P.degreeOf i) (Q.degreeOf i) := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.degreeOf_add_le i P (-Q)).trans (max_le_max le_rfl (degreeOf_neg_le i Q))

/-! ## Section 2: The Schwartz–Zippel Lemma and Polynomial Identity Testing -/

/-- **Schwartz–Zippel Lemma (1979/1980)** (integer-counting form):
Over any integral domain `R`, if `P : MvPolynomial (Fin n) R` is nonzero with total degree `≤ d`,
and `S : Finset R`, then
`S.card * |{a ∈ S^n | P(a) = 0}| ≤ d * S.card ^ n`. -/
theorem schwartz_zippel {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ {n d : ℕ} (P : MvPolynomial (Fin n) R) (_hP : P ≠ 0) (_hdeg : P.totalDegree ≤ d)
      (S : Finset R),
      S.card * ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
        MvPolynomial.eval a P = 0).card ≤ d * S.card ^ n
  | 0, d, P, hP, _, S => by
    have hempty : ((Fintype.piFinset fun _ : Fin 0 => S).filter fun a =>
        MvPolynomial.eval a P = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _
      rw [P.eq_C_of_isEmpty] at hP ⊢
      simpa [MvPolynomial.eval_C] using MvPolynomial.C_ne_zero.mp hP
    rw [hempty]
    simp
  | n + 1, d, P, hP, hdeg, S => by
    let Q : Polynomial (MvPolynomial (Fin n) R) := MvPolynomial.finSuccEquiv R n P
    have hQ : Q ≠ 0 := by
      simpa [Q] using (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv R n)).2 hP
    let k : ℕ := Q.natDegree
    let L : MvPolynomial (Fin n) R := Q.leadingCoeff
    have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ
    have hdeg_add : L.totalDegree + k ≤ d := by
      have h1 : (Q.coeff k).totalDegree + k ≤ P.totalDegree :=
        MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k
          (show ((MvPolynomial.finSuccEquiv R n) P).coeff Q.natDegree ≠ 0 from hL)
      exact h1.trans hdeg
    have hk_le : k ≤ d := le_trans (Nat.le_add_left k L.totalDegree) hdeg_add
    have hL_deg : L.totalDegree ≤ d - k := Nat.le_sub_of_add_le hdeg_add
    let B : Finset (Fin n → R) := Fintype.piFinset fun _ : Fin n => S
    have hB_card : B.card = S.card ^ n := by
      simp [B, Fintype.card_piFinset]
    let B₀ : Finset (Fin n → R) := B.filter fun b => MvPolynomial.eval b L = 0
    let B₁ : Finset (Fin n → R) := B.filter fun b => MvPolynomial.eval b L ≠ 0
    have hzeros_eq :
        ((Fintype.piFinset fun _ : Fin (n + 1) => S).filter fun a =>
            MvPolynomial.eval a P = 0).card =
          ∑ b ∈ B, (S.filter fun x =>
            (Q.map (MvPolynomial.eval b)).eval x = 0).card := by
      rw [card_filter_piFinset_succ S (fun a => MvPolynomial.eval a P = 0)]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      ext x
      simp [Q, MvPolynomial.eval_eq_eval_mv_eval']
    have hsplit :
        ∑ b ∈ B, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card =
          (∑ b ∈ B₀, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card) +
          (∑ b ∈ B₁, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card) := by
      simpa [B₀, B₁] using (Finset.sum_filter_add_sum_filter_not B
        (fun b => MvPolynomial.eval b L = 0)
        (fun b => (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card)).symm
    have hsum0 :
        ∑ b ∈ B₀, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card ≤
          B₀.card * S.card := by
      calc
        ∑ b ∈ B₀, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card
            ≤ ∑ _b ∈ B₀, S.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = B₀.card * S.card := by simp
    have hsum1 :
        ∑ b ∈ B₁, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card ≤
          S.card ^ n * k := by
      have hterm : ∀ b ∈ B₁,
          (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card ≤ k := by
        intro b hb
        rw [Finset.mem_filter] at hb
        let qb : Polynomial R := Q.map (MvPolynomial.eval b)
        have hqb_ne : qb ≠ 0 := by
          intro hzero
          have hc : qb.coeff k = 0 := by simp [hzero]
          rw [Polynomial.coeff_map] at hc
          exact hb.2 hc
        have hqb_deg : qb.natDegree ≤ k := Polynomial.natDegree_map_le
        exact (card_roots_in_finset_le qb hqb_ne S).trans hqb_deg
      calc
        ∑ b ∈ B₁, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card
            ≤ ∑ _b ∈ B₁, k := Finset.sum_le_sum hterm
        _ = B₁.card * k := by simp
        _ ≤ B.card * k := Nat.mul_le_mul_right k (Finset.card_filter_le _ _)
        _ = S.card ^ n * k := by rw [hB_card]
    have hIH : S.card * B₀.card ≤ (d - k) * S.card ^ n :=
      schwartz_zippel L hL hL_deg S
    calc
      S.card * ((Fintype.piFinset fun _ : Fin (n + 1) => S).filter fun a =>
          MvPolynomial.eval a P = 0).card
          = S.card * ((∑ b ∈ B₀, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card) +
              (∑ b ∈ B₁, (S.filter fun x => (Q.map (MvPolynomial.eval b)).eval x = 0).card)) := by
            rw [hzeros_eq, hsplit]
      _ ≤ S.card * (B₀.card * S.card + S.card ^ n * k) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hsum0 hsum1)
      _ = (S.card * B₀.card) * S.card + k * S.card ^ (n + 1) := by
            rw [pow_succ]; ring
      _ ≤ ((d - k) * S.card ^ n) * S.card + k * S.card ^ (n + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hIH) _
      _ = ((d - k) + k) * S.card ^ (n + 1) := by
            rw [pow_succ]; ring
      _ = d * S.card ^ (n + 1) := by
            rw [Nat.sub_add_cancel hk_le]

/-- **Schwartz–Zippel Lemma** (rational probability form):
For a nonempty finite subset `S` of an integral domain `R`, a nonzero polynomial `P` of total
degree `≤ d` vanishes on at most a `d / |S|` fraction of `S^n`. -/
theorem schwartz_zippel_prob {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : ℕ} (P : MvPolynomial (Fin n) R) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d)
    (S : Finset R) (hS : S.Nonempty) :
    (((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
        MvPolynomial.eval a P = 0).card : ℚ) / (S.card : ℚ) ^ n ≤ (d : ℚ) / S.card := by
  have hS_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.2 hS.card_pos
  have hSn_pos : (0 : ℚ) < (S.card : ℚ) ^ n := pow_pos hS_pos n
  rw [div_le_div_iff₀ hSn_pos hS_pos]
  have hnat := schwartz_zippel P hP hdeg S
  have hq : ((S.card * ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
      MvPolynomial.eval a P = 0).card : ℕ) : ℚ) ≤ ((d * S.card ^ n : ℕ) : ℚ) :=
    Nat.cast_le.2 hnat
  push_cast at hq
  linarith

/-- **Polynomial Identity Testing (`PIT`) Soundness** (integer form):
Two distinct `n`-variate polynomials `P ≠ Q` of total degree `≤ d` over an integral domain `R`
agree on at most a `d / |S|` fraction of `S^n`. -/
theorem pit_agreement_card_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : ℕ} (P Q : MvPolynomial (Fin n) R) (hne : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (S : Finset R) :
    S.card * ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
      MvPolynomial.eval a P = MvPolynomial.eval a Q).card ≤ d * S.card ^ n := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.2 hne
  have hsub_deg : (P - Q).totalDegree ≤ d :=
    (totalDegree_sub_le P Q).trans (max_le hP hQ)
  have hfilter :
      ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
          MvPolynomial.eval a P = MvPolynomial.eval a Q) =
        ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
          MvPolynomial.eval a (P - Q) = 0) := by
    ext a
    simp [map_sub, sub_eq_zero]
  rw [hfilter]
  exact schwartz_zippel (P - Q) hsub_ne hsub_deg S

/-- **Polynomial Identity Testing (`PIT`) Soundness** (rational probability form):
Two distinct `n`-variate polynomials `P ≠ Q` of total degree `≤ d` over an integral domain `R`
agree on at most a `d / |S|` fraction of `S^n` for any nonempty finite set `S`. -/
theorem pit_soundness {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : ℕ} (P Q : MvPolynomial (Fin n) R) (hne : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (S : Finset R) (hS : S.Nonempty) :
    (((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
        MvPolynomial.eval a P = MvPolynomial.eval a Q).card : ℚ) / (S.card : ℚ) ^ n ≤
      (d : ℚ) / S.card := by
  have hS_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.2 hS.card_pos
  have hSn_pos : (0 : ℚ) < (S.card : ℚ) ^ n := pow_pos hS_pos n
  rw [div_le_div_iff₀ hSn_pos hS_pos]
  have hq : ((S.card * ((Fintype.piFinset fun _ : Fin n => S).filter fun a =>
      MvPolynomial.eval a P = MvPolynomial.eval a Q).card : ℕ) : ℚ) ≤
      ((d * S.card ^ n : ℕ) : ℚ) :=
    Nat.cast_le.2 (pit_agreement_card_le P Q hne hP hQ S)
  push_cast at hq
  linarith

/-! ## Section 3: Public-Coin Interactive Proofs & LFKN (1992) Sum-Check Protocol -/

/-- Embed a Boolean into any ring via `false ↦ 0`, `true ↦ 1`. -/
def boolToRing (R : Type*) [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

@[simp]
theorem boolToRing_false (R : Type*) [CommRing R] : boolToRing R false = 0 := rfl

@[simp]
theorem boolToRing_true (R : Type*) [CommRing R] : boolToRing R true = 1 := rfl

/-- Embed a Boolean vector `Fin n → Bool` into `Fin n → R`. -/
def boolVecToRing (R : Type*) [CommRing R] {n : ℕ} (b : Fin n → Bool) : Fin n → R :=
  fun i => boolToRing R (b i)

/-- The sum of a multivariate polynomial `P : MvPolynomial (Fin n) R` over the Boolean hypercube
`{0, 1}^n`. -/
noncomputable def boolCubeSum {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R) : R :=
  ∑ b : Fin n → Bool, MvPolynomial.eval (fun i => if b i then 1 else 0) P

/-- Restrict a challenge vector `r : Fin n → α` to its first `k` coordinates (`k : Fin n`). -/
def prefixChallenges {α : Type*} {n : ℕ} (r : Fin n → α) (k : Fin n) : Fin k → α :=
  fun j => r ⟨j.1, lt_trans j.2 k.2⟩

/-- An adaptive `n`-round Sum-Check prover over `F`: at round `i : Fin n`, given the prior
verifier challenges `r_0, ..., r_{i-1}`, the prover sends a univariate polynomial `g_i : F[X]`. -/
abbrev SumCheckProver (F : Type*) [Semiring F] (n : ℕ) :=
  ∀ i : Fin n, (Fin i → F) → Polynomial F

/-- The claimed sum entering round `k` (`0 ≤ k ≤ n`) when interacting with `prover` on verifier
challenges `r`. At `k = 0` this is `H`; at `k + 1` it is `g_k(r_k)`. -/
def sumcheckClaimed {F : Type*} [Field F] {n : ℕ} (H : F) (prover : SumCheckProver F n)
    (r : Fin n → F) : ∀ k : ℕ, k ≤ n → F
  | 0, _ => H
  | k + 1, hk => (prover ⟨k, hk⟩ (prefixChallenges r ⟨k, hk⟩)).eval (r ⟨k, hk⟩)

/-- The LFKN Sum-Check verifier on polynomial `P`, individual degree bound `d`, claimed sum `H`,
adaptive prover `prover`, and verifier random challenges `r : Fin n → F`:
- At every round `i : Fin n`, checks `g_i.natDegree ≤ d` and `g_i(0) + g_i(1) = claimed_i`.
- After round `n`, checks `claimed_n = P(r)` using a single oracle evaluation of `P` at `r`. -/
noncomputable def sumcheckAccepts {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) (prover : SumCheckProver F n)
    (r : Fin n → F) : Bool :=
  decide ((∀ i : Fin n,
      (prover i (prefixChallenges r i)).natDegree ≤ d ∧
      (prover i (prefixChallenges r i)).eval 0 + (prover i (prefixChallenges r i)).eval 1 =
        sumcheckClaimed H prover r i.1 (Nat.le_of_lt i.2)) ∧
    sumcheckClaimed H prover r n (le_refl n) = MvPolynomial.eval r P)

/-- Exact rational acceptance probability of the Sum-Check verifier over uniformly random
challenges `r : Fin n → F`. -/
noncomputable def sumcheckAcceptProb {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) (prover : SumCheckProver F n) : ℚ :=
  ((Finset.univ.filter fun r : Fin n → F => sumcheckAccepts P d H prover r = true).card : ℚ) /
    (Fintype.card F : ℚ) ^ n

/-- Single-query oracle property: the Sum-Check verifier depends on `P` solely through the single
final evaluation `MvPolynomial.eval r P`. -/
theorem sumcheckAccepts_congr_eval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P Q : MvPolynomial (Fin n) F) (d : ℕ) (H : F) (prover : SumCheckProver F n)
    (r : Fin n → F) (heq : MvPolynomial.eval r P = MvPolynomial.eval r Q) :
    sumcheckAccepts P d H prover r = sumcheckAccepts Q d H prover r := by
  simp [sumcheckAccepts, heq]

/-- Partially evaluate the first variable `X 0` of `P : MvPolynomial (Fin (n + 1)) R` at `x : R`. -/
noncomputable def evalFirst {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (x : R) : MvPolynomial (Fin n) R :=
  (MvPolynomial.finSuccEquiv R n P).eval (MvPolynomial.C x)

/-- Shift an `(n + 1)`-round adaptive Sum-Check prover to an `n`-round prover by fixing the first
verifier challenge to `x : F`. -/
def shiftSumCheckProver {F : Type*} [Semiring F] {n : ℕ} (prover : SumCheckProver F (n + 1))
    (x : F) : SumCheckProver F n :=
  fun i prev => prover i.succ (Fin.cons x prev)

theorem eval_evalFirst {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (x : R) (t : Fin n → R) :
    MvPolynomial.eval t (evalFirst P x) = MvPolynomial.eval (Fin.cons x t) P := by
  rw [evalFirst, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ (MvPolynomial.finSuccEquiv R n P) (RingHom.id _)
    (MvPolynomial.eval t) (MvPolynomial.C x)
  rw [RingHom.comp_id, MvPolynomial.eval_C] at h
  exact h

theorem eval₂_C_evalFirst {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (x : R) (g : Fin n → Polynomial R) :
    MvPolynomial.eval₂ Polynomial.C g (evalFirst P x) =
      MvPolynomial.eval₂ Polynomial.C (Fin.cons (Polynomial.C x) g) P := by
  let φ : MvPolynomial (Fin (n + 1)) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C (Fin.cons (Polynomial.C x) g)
  let ψ : MvPolynomial (Fin (n + 1)) R →+* Polynomial R :=
    (MvPolynomial.eval₂Hom Polynomial.C g).comp
      ((Polynomial.evalRingHom (MvPolynomial.C x)).comp
        (MvPolynomial.finSuccEquiv R n).toRingHom)
  change ψ P = φ P
  have hcomp : ψ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ, φ, MvPolynomial.finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [ψ, φ, MvPolynomial.finSuccEquiv_apply]
      · intro j
        simp [ψ, φ, MvPolynomial.finSuccEquiv_apply]
  rw [hcomp]

theorem evalFirst_degreeOf_le {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (x : R) (j : Fin n) :
    (evalFirst P x).degreeOf j ≤ P.degreeOf j.succ := by
  rw [evalFirst, Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro k _
  have hpow : (MvPolynomial.C x : MvPolynomial (Fin n) R) ^ k = MvPolynomial.C (x ^ k) := by
    rw [map_pow]
  rw [hpow]
  exact (MvPolynomial.degreeOf_mul_C_le _ j (x ^ k)).trans
    (MvPolynomial.degreeOf_coeff_finSuccEquiv P j k)

theorem prefixChallenges_zero {α : Type*} {n : ℕ} (r : Fin (n + 1) → α) :
    prefixChallenges r 0 = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

theorem prefixChallenges_succ {α : Type*} {n : ℕ} (r : Fin (n + 1) → α) (j : Fin n) :
    prefixChallenges r j.succ = Fin.cons (r 0) (prefixChallenges (Fin.tail r) j) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · rfl
  · intro m
    rfl

theorem sumcheckClaimed_succ_step {F : Type*} [Field F] {n : ℕ}
    (H : F) (prover : SumCheckProver F (n + 1)) (r : Fin (n + 1) → F) :
    ∀ (k : ℕ) (hk : k ≤ n),
      sumcheckClaimed H prover r (k + 1) (Nat.succ_le_succ hk) =
        sumcheckClaimed ((prover 0 Fin.elim0).eval (r 0))
          (shiftSumCheckProver prover (r 0)) (Fin.tail r) k hk
  | 0, _ => by
    simp [sumcheckClaimed, prefixChallenges_zero]
  | k + 1, hk => by
    simp only [sumcheckClaimed, shiftSumCheckProver]
    have hpref : prefixChallenges r ⟨k + 1, Nat.succ_le_succ hk⟩ =
        Fin.cons (r 0) (prefixChallenges (Fin.tail r) ⟨k, hk⟩) :=
      prefixChallenges_succ r ⟨k, hk⟩
    rw [hpref]
    rfl

theorem sumcheckAccepts_zero {F : Type*} [Field F] [DecidableEq F]
    (P : MvPolynomial (Fin 0) F) (d : ℕ) (H : F) (prover : SumCheckProver F 0)
    (r : Fin 0 → F) :
    sumcheckAccepts P d H prover r = decide (H = MvPolynomial.eval r P) := by
  simp [sumcheckAccepts, sumcheckClaimed]

theorem sumcheckAccepts_succ {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (d : ℕ) (H : F)
    (prover : SumCheckProver F (n + 1)) (r : Fin (n + 1) → F) :
    sumcheckAccepts P d H prover r =
      (decide ((prover 0 Fin.elim0).natDegree ≤ d ∧
        (prover 0 Fin.elim0).eval 0 + (prover 0 Fin.elim0).eval 1 = H) &&
      sumcheckAccepts (evalFirst P (r 0)) d ((prover 0 Fin.elim0).eval (r 0))
        (shiftSumCheckProver prover (r 0)) (Fin.tail r)) := by
  rw [Bool.eq_iff_iff]
  unfold sumcheckAccepts
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hfinal⟩
    have h0 := hall 0
    rw [prefixChallenges_zero] at h0
    simp only [Fin.val_zero, sumcheckClaimed] at h0
    refine ⟨h0, ⟨?_, ?_⟩⟩
    · intro j
      have hj := hall j.succ
      rw [prefixChallenges_succ] at hj
      have hcl : sumcheckClaimed H prover r j.succ.1 (Nat.le_of_lt j.succ.2) =
          sumcheckClaimed ((prover 0 Fin.elim0).eval (r 0))
            (shiftSumCheckProver prover (r 0)) (Fin.tail r) j.1 (Nat.le_of_lt j.2) :=
        sumcheckClaimed_succ_step H prover r j.1 (Nat.le_of_lt j.2)
      rw [hcl] at hj
      exact hj
    · rw [← sumcheckClaimed_succ_step H prover r n (le_refl n), hfinal, eval_evalFirst,
        Fin.cons_self_tail]
  · rintro ⟨h0, hall, hfinal⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [prefixChallenges_zero]
        simpa [sumcheckClaimed] using h0
      · intro j
        have hj := hall j
        rw [prefixChallenges_succ]
        have hcl : sumcheckClaimed H prover r j.succ.1 (Nat.le_of_lt j.succ.2) =
            sumcheckClaimed ((prover 0 Fin.elim0).eval (r 0))
              (shiftSumCheckProver prover (r 0)) (Fin.tail r) j.1 (Nat.le_of_lt j.2) :=
          sumcheckClaimed_succ_step H prover r j.1 (Nat.le_of_lt j.2)
        rw [hcl]
        exact hj
    · rw [sumcheckClaimed_succ_step H prover r n (le_refl n), hfinal, eval_evalFirst,
        Fin.cons_self_tail]

/-- The honest Sum-Check prover for `P : MvPolynomial (Fin n) F`:
at round `i`, given prior challenges `prev : Fin i → F`, sums `P(prev, X, b)` over all remaining
Boolean suffix assignments `b : Fin (n - (i + 1)) → Bool`. -/
noncomputable def honestSumCheckProver {F : Type*} [Field F] {n : ℕ} (P : MvPolynomial (Fin n) F) :
    SumCheckProver F n :=
  fun i prev =>
    ∑ b : Fin (n - (i.1 + 1)) → Bool,
      MvPolynomial.eval₂ Polynomial.C
        (fun k : Fin n =>
          if h1 : k.1 < i.1 then Polynomial.C (prev ⟨k.1, h1⟩)
          else if h2 : k.1 = i.1 then Polynomial.X
          else Polynomial.C (if b ⟨k.1 - (i.1 + 1), by omega⟩ then 1 else 0))
        P

theorem shiftSumCheckProver_honest {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (x : F) :
    shiftSumCheckProver (honestSumCheckProver P) x = honestSumCheckProver (evalFirst P x) := by
  funext i prev
  simp only [shiftSumCheckProver, honestSumCheckProver]
  have hdim : n + 1 - (i.succ.1 + 1) = n - (i.1 + 1) := by
    simp only [Fin.val_succ]
    omega
  let e : (Fin (n - (i.1 + 1)) → Bool) ≃ (Fin (n + 1 - (i.succ.1 + 1)) → Bool) :=
    { toFun := fun b k => b ⟨k.1, by omega⟩
      invFun := fun b k => b ⟨k.1, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_C_evalFirst]
  congr 1
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [Fin.cons_zero]
  · intro j
    rw [Fin.cons_succ]
    by_cases h1 : j.1 < i.1
    · have h1' : j.succ.1 < i.succ.1 := Nat.succ_lt_succ h1
      rw [dif_pos h1', dif_pos h1]
      rfl
    · have h1' : ¬ j.succ.1 < i.succ.1 := by simp only [Fin.val_succ]; omega
      by_cases h2 : j.1 = i.1
      · have h2' : j.succ.1 = i.succ.1 := by simp only [Fin.val_succ]; omega
        rw [dif_neg h1', dif_pos h2', dif_neg h1, dif_pos h2]
      · have h2' : j.succ.1 ≠ i.succ.1 := by simp only [Fin.val_succ]; omega
        rw [dif_neg h1', dif_neg h2', dif_neg h1, dif_neg h2]
        congr 3
        refine congrArg b (Fin.ext ?_)
        simp only [Fin.val_succ]
        omega

/-- Explicit formula for the honest prover's round-0 univariate polynomial. -/
theorem honestSumCheckProver_zero {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) :
    honestSumCheckProver P 0 Fin.elim0 =
      ∑ b : Fin n → Bool,
        (MvPolynomial.finSuccEquiv F n P).map
          (MvPolynomial.eval fun j : Fin n => if b j then (1 : F) else 0) := by
  simp only [honestSumCheckProver]
  have hdim : n + 1 - ((0 : Fin (n + 1)).1 + 1) = n := by simp
  let e : (Fin n → Bool) ≃ (Fin (n + 1 - ((0 : Fin (n + 1)).1 + 1)) → Bool) :=
    Equiv.arrowCongr (Fin.castOrderIso hdim.symm).toEquiv (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  let φ : MvPolynomial (Fin (n + 1)) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun k : Fin (n + 1) =>
        if h1 : k.1 < (0 : Fin (n + 1)).1 then Polynomial.C (Fin.elim0 ⟨k.1, h1⟩)
        else if h2 : k.1 = (0 : Fin (n + 1)).1 then Polynomial.X
        else Polynomial.C (if e b ⟨k.1 - ((0 : Fin (n + 1)).1 + 1), by
          have hk := k.isLt; simp only [Fin.val_zero] at *; omega⟩ then 1 else 0))
  let ψ : MvPolynomial (Fin (n + 1)) F →+* Polynomial F :=
    (Polynomial.mapRingHom (MvPolynomial.eval fun j : Fin n => if b j then (1 : F) else 0)).comp
      (MvPolynomial.finSuccEquiv F n).toRingHom
  change φ P = ψ P
  have hcomp : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, ψ, MvPolynomial.finSuccEquiv_apply]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [φ, ψ, MvPolynomial.finSuccEquiv_apply]
      · intro j
        simp [φ, ψ, MvPolynomial.finSuccEquiv_apply, e]
        rfl
  rw [hcomp]

theorem honestSumCheckProver_zero_natDegree_le {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) :
    (honestSumCheckProver P 0 Fin.elim0).natDegree ≤ P.degreeOf 0 := by
  rw [honestSumCheckProver_zero]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun b _ => ?_⟩
  exact Polynomial.natDegree_map_le.trans
    (le_of_eq (MvPolynomial.natDegree_finSuccEquiv P))

theorem honestSumCheckProver_zero_eval {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (x : F) :
    (honestSumCheckProver P 0 Fin.elim0).eval x = boolCubeSum (evalFirst P x) := by
  rw [honestSumCheckProver_zero, Polynomial.eval_finsetSum, boolCubeSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← MvPolynomial.eval_eq_eval_mv_eval', eval_evalFirst]

theorem boolCubeSum_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 0) R) (r : Fin 0 → R) :
    boolCubeSum P = MvPolynomial.eval r P := by
  unfold boolCubeSum
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)]
  · refine congrArg (fun v => MvPolynomial.eval v P) ?_
    funext i
    exact Fin.elim0 i
  · intro b _ hb
    exact absurd (by funext i; exact Fin.elim0 i) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem boolCubeSum_succ {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) :
    boolCubeSum P = boolCubeSum (evalFirst P 0) + boolCubeSum (evalFirst P 1) := by
  unfold boolCubeSum
  have heq :
      (∑ b : Fin (n + 1) → Bool, MvPolynomial.eval (fun i => if b i then (1 : R) else 0) P) =
        ∑ p : Bool × (Fin n → Bool),
          MvPolynomial.eval
            (fun i => if (Fin.cons p.1 p.2 : Fin (n + 1) → Bool) i then (1 : R) else 0) P := by
    exact (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
      (fun b => MvPolynomial.eval (fun i => if b i then (1 : R) else 0) P)).symm
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_evalFirst]
    refine congrArg (fun v => MvPolynomial.eval v P) ?_
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_evalFirst]
    refine congrArg (fun v => MvPolynomial.eval v P) ?_
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem honestSumCheckProver_zero_eval_zero_add_one {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) :
    (honestSumCheckProver P 0 Fin.elim0).eval 0 + (honestSumCheckProver P 0 Fin.elim0).eval 1 =
      boolCubeSum P := by
  rw [honestSumCheckProver_zero_eval, honestSumCheckProver_zero_eval, ← boolCubeSum_succ]

/-- Pointwise completeness of the LFKN Sum-Check protocol: on every challenge vector `r`, the
verifier accepts the honest prover. -/
theorem sumcheckAccepts_honest {F : Type*} [Field F] [DecidableEq F] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) F) (d : ℕ),
      (∀ i : Fin n, P.degreeOf i ≤ d) →
      ∀ r : Fin n → F, sumcheckAccepts P d (boolCubeSum P) (honestSumCheckProver P) r = true
  | 0, P, d, _, r => by
    rw [sumcheckAccepts_zero, boolCubeSum_zero P r]
    simp
  | n + 1, P, d, hdeg, r => by
    rw [sumcheckAccepts_succ]
    have h0 : (honestSumCheckProver P 0 Fin.elim0).natDegree ≤ d :=
      (honestSumCheckProver_zero_natDegree_le P).trans (hdeg 0)
    have hsum : (honestSumCheckProver P 0 Fin.elim0).eval 0 +
        (honestSumCheckProver P 0 Fin.elim0).eval 1 = boolCubeSum P :=
      honestSumCheckProver_zero_eval_zero_add_one P
    have heval : (honestSumCheckProver P 0 Fin.elim0).eval (r 0) =
        boolCubeSum (evalFirst P (r 0)) :=
      honestSumCheckProver_zero_eval P (r 0)
    rw [heval, shiftSumCheckProver_honest]
    have hdeg' : ∀ i : Fin n, (evalFirst P (r 0)).degreeOf i ≤ d :=
      fun i => (evalFirst_degreeOf_le P (r 0) i).trans (hdeg i.succ)
    have hrec := sumcheckAccepts_honest (evalFirst P (r 0)) d hdeg' (Fin.tail r)
    simp [h0, hsum, hrec]

/-- **LFKN Sum-Check Completeness (1992)**:
If `P : MvPolynomial (Fin n) F` has individual degree `≤ d` in every variable and
`H = boolCubeSum P`, then the honest prover is accepted with probability `1`. -/
theorem sumcheck_completeness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (H : F)
    (hdeg : ∀ i : Fin n, P.degreeOf i ≤ d) (hH : H = boolCubeSum P) :
    sumcheckAcceptProb P d H (honestSumCheckProver P) = 1 := by
  subst hH
  unfold sumcheckAcceptProb
  have hfilter :
      (Finset.univ.filter fun r : Fin n → F =>
          sumcheckAccepts P d (boolCubeSum P) (honestSumCheckProver P) r = true) =
        Finset.univ := by
    ext r
    simp [sumcheckAccepts_honest P d hdeg r]
  rw [hfilter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hF_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.2 Fintype.card_pos
  have hFn_ne : ((Fintype.card F : ℚ) ^ n) ≠ 0 := ne_of_gt (pow_pos hF_pos n)
  push_cast
  exact div_self hFn_ne

/-- **LFKN Sum-Check Soundness** (integer-counting form):
If `P : MvPolynomial (Fin n) F` has individual degree `≤ d` in every variable and
`H ≠ boolCubeSum P`, then for every adaptive prover `prover`,
`|F| * |{r : Fin n → F | sumcheckAccepts P d H prover r = true}| ≤ n * d * |F|^n`. -/
theorem sumcheck_soundness_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) (prover : SumCheckProver F n),
      (∀ i : Fin n, P.degreeOf i ≤ d) → H ≠ boolCubeSum P →
      Fintype.card F * (Finset.univ.filter fun r : Fin n → F =>
        sumcheckAccepts P d H prover r = true).card ≤
        n * d * Fintype.card F ^ n
  | 0, P, d, H, prover, _, hne => by
    have hempty : (Finset.univ.filter fun r : Fin 0 → F =>
        sumcheckAccepts P d H prover r = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      rw [sumcheckAccepts_zero, ← boolCubeSum_zero P r]
      simp [hne]
    rw [hempty]
    simp
  | n + 1, P, d, H, prover, hdeg, hne => by
    let g : Polynomial F := prover 0 Fin.elim0
    let gstar : Polynomial F := honestSumCheckProver P 0 Fin.elim0
    by_cases hround0 : g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = H
    · have hg_ne : g ≠ gstar := by
        intro heq
        apply hne
        rw [← hround0.2, heq]
        exact honestSumCheckProver_zero_eval_zero_add_one P
      have hsub_ne : g - gstar ≠ 0 := sub_ne_zero.2 hg_ne
      have hgstar_deg : gstar.natDegree ≤ d :=
        (honestSumCheckProver_zero_natDegree_le P).trans (hdeg 0)
      have hsub_deg : (g - gstar).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le g gstar).trans (max_le hround0.1 hgstar_deg)
      let cnt : F → ℕ := fun x =>
        (Finset.univ.filter fun t : Fin n → F =>
          sumcheckAccepts (evalFirst P x) d (g.eval x)
            (shiftSumCheckProver prover x) t = true).card
      have hcard_eq :
          (Finset.univ.filter fun r : Fin (n + 1) → F =>
              sumcheckAccepts P d H prover r = true).card =
            ∑ x : F, cnt x := by
        rw [card_filter_univ_succ]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [sumcheckAccepts_succ]
        simp [g, hround0, Fin.cons_zero, Fin.tail_cons]
      let Bad : Finset F := Finset.univ.filter fun x => g.eval x = gstar.eval x
      let Good : Finset F := Finset.univ.filter fun x => g.eval x ≠ gstar.eval x
      have hBad_card : Bad.card ≤ d := by
        have hBad_eq : Bad = Finset.univ.filter fun x => (g - gstar).eval x = 0 := by
          ext x
          simp [Bad, Polynomial.eval_sub, sub_eq_zero]
        rw [hBad_eq]
        exact (card_roots_in_finset_le (g - gstar) hsub_ne Finset.univ).trans hsub_deg
      have hsplit : ∑ x : F, cnt x = (∑ x ∈ Bad, cnt x) + (∑ x ∈ Good, cnt x) := by
        simpa [Bad, Good] using (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : F => g.eval x = gstar.eval x) cnt).symm
      have hBad_sum : Fintype.card F * ∑ x ∈ Bad, cnt x ≤ d * Fintype.card F ^ (n + 1) := by
        have h1 : ∑ x ∈ Bad, cnt x ≤ Bad.card * Fintype.card F ^ n := by
          calc
            ∑ x ∈ Bad, cnt x
                ≤ ∑ _x ∈ Bad, Fintype.card F ^ n := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  calc
                    cnt x ≤ (Finset.univ : Finset (Fin n → F)).card := Finset.card_filter_le _ _
                    _ = Fintype.card F ^ n := by simp
            _ = Bad.card * Fintype.card F ^ n := by simp
        calc
          Fintype.card F * ∑ x ∈ Bad, cnt x
              ≤ Fintype.card F * (Bad.card * Fintype.card F ^ n) := Nat.mul_le_mul_left _ h1
          _ = Bad.card * Fintype.card F ^ (n + 1) := by rw [pow_succ]; ring
          _ ≤ d * Fintype.card F ^ (n + 1) := Nat.mul_le_mul_right _ hBad_card
      have hGood_sum :
          Fintype.card F * ∑ x ∈ Good, cnt x ≤ n * d * Fintype.card F ^ (n + 1) := by
        rw [Finset.mul_sum]
        have hterm : ∀ x ∈ Good, Fintype.card F * cnt x ≤ n * d * Fintype.card F ^ n := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hdeg' : ∀ i : Fin n, (evalFirst P x).degreeOf i ≤ d :=
            fun i => (evalFirst_degreeOf_le P x i).trans (hdeg i.succ)
          have hne' : g.eval x ≠ boolCubeSum (evalFirst P x) := by
            simpa [gstar, honestSumCheckProver_zero_eval] using hx.2
          exact sumcheck_soundness_card (evalFirst P x) d (g.eval x)
            (shiftSumCheckProver prover x) hdeg' hne'
        calc
          ∑ x ∈ Good, Fintype.card F * cnt x
              ≤ ∑ _x ∈ Good, (n * d * Fintype.card F ^ n) := Finset.sum_le_sum hterm
          _ = Good.card * (n * d * Fintype.card F ^ n) := by simp
          _ ≤ Fintype.card F * (n * d * Fintype.card F ^ n) :=
                Nat.mul_le_mul_right _ (by simpa using Finset.card_filter_le Finset.univ _)
          _ = n * d * Fintype.card F ^ (n + 1) := by rw [pow_succ]; ring
      calc
        Fintype.card F * (Finset.univ.filter fun r : Fin (n + 1) → F =>
            sumcheckAccepts P d H prover r = true).card
            = Fintype.card F * ((∑ x ∈ Bad, cnt x) + (∑ x ∈ Good, cnt x)) := by
              rw [hcard_eq, hsplit]
        _ = Fintype.card F * (∑ x ∈ Bad, cnt x) + Fintype.card F * (∑ x ∈ Good, cnt x) := by
              rw [Nat.mul_add]
        _ ≤ d * Fintype.card F ^ (n + 1) + n * d * Fintype.card F ^ (n + 1) :=
              Nat.add_le_add hBad_sum hGood_sum
        _ = (n + 1) * d * Fintype.card F ^ (n + 1) := by ring
    · have hempty : (Finset.univ.filter fun r : Fin (n + 1) → F =>
          sumcheckAccepts P d H prover r = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _
        rw [sumcheckAccepts_succ]
        simp [g, hround0]
      rw [hempty]
      simp

/-- **LFKN Sum-Check Soundness (1992)**:
If `P : MvPolynomial (Fin n) F` has individual degree `≤ d` in every variable and
`H ≠ boolCubeSum P`, then **every** adaptive prover `prover` is accepted with probability at most
`(n * d : ℚ) / Fintype.card F`. -/
theorem sumcheck_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (H : F)
    (hdeg : ∀ i : Fin n, P.degreeOf i ≤ d) (hne : H ≠ boolCubeSum P)
    (prover : SumCheckProver F n) :
    sumcheckAcceptProb P d H prover ≤ (n * d : ℚ) / Fintype.card F := by
  unfold sumcheckAcceptProb
  have hF_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.2 Fintype.card_pos
  have hFn_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ n := pow_pos hF_pos n
  rw [div_le_div_iff₀ hFn_pos hF_pos]
  have hq : ((Fintype.card F * (Finset.univ.filter fun r : Fin n → F =>
      sumcheckAccepts P d H prover r = true).card : ℕ) : ℚ) ≤
      ((n * d * Fintype.card F ^ n : ℕ) : ℚ) :=
    Nat.cast_le.2 (sumcheck_soundness_card P d H prover hdeg hne)
  push_cast at hq
  linarith

/-! ## Section 4: Arithmetization of `#SAT` / `UNSAT` and Positive Algebrization -/

/-- A CNF clause over `n` Boolean variables, represented as a list of literals `(i, pos)` where
`pos = true` denotes `x_i` and `pos = false` denotes `¬ x_i`, with no variable repeated. -/
structure IPClause (n : ℕ) where
  lits : List (Fin n × Bool)
  nodup_vars : (lits.map Prod.fst).Nodup

/-- Evaluate a single clause on a Boolean assignment `b : Fin n → Bool`. -/
def IPClause.eval {n : ℕ} (C : IPClause n) (b : Fin n → Bool) : Bool :=
  C.lits.any fun ℓ => b ℓ.1 == ℓ.2

/-- A CNF formula over `n` Boolean variables is a list of clauses. -/
abbrev IPCNF (n : ℕ) := List (IPClause n)

/-- Evaluate a CNF formula on a Boolean assignment `b : Fin n → Bool`. -/
def IPCNF.eval {n : ℕ} (φ : IPCNF n) (b : Fin n → Bool) : Bool :=
  φ.all fun C => C.eval b

/-- The number of satisfying Boolean assignments of a CNF formula `φ`. -/
def satCount {n : ℕ} (φ : IPCNF n) : ℕ :=
  (Finset.univ.filter fun b : Fin n → Bool => φ.eval b = true).card

theorem satCount_le_pow {n : ℕ} (φ : IPCNF n) : satCount φ ≤ 2 ^ n := by
  calc
    satCount φ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Arithmetize a single literal `(i, pos)` into `1 - X i` (if positive) or `X i` (if negative),
which evaluates to `0` iff the literal is satisfied and `1` iff it is falsified. -/
noncomputable def arithmetizeFalsifiedLit (F : Type*) [CommRing F] {n : ℕ} (ℓ : Fin n × Bool) :
    MvPolynomial (Fin n) F :=
  if ℓ.2 then 1 - MvPolynomial.X ℓ.1 else MvPolynomial.X ℓ.1

/-- Arithmetize a CNF clause `C`: `1 - ∏ ℓ ∈ C, (if ℓ.2 then 1 - X ℓ.1 else X ℓ.1)`. -/
noncomputable def arithmetizeClause (F : Type*) [CommRing F] {n : ℕ} (C : IPClause n) :
    MvPolynomial (Fin n) F :=
  1 - (C.lits.map (arithmetizeFalsifiedLit F)).prod

/-- Arithmetize a CNF formula `φ`: `∏ C ∈ φ, arithmetizeClause F C`. -/
noncomputable def arithmetizeCNF (F : Type*) [CommRing F] {n : ℕ} (φ : IPCNF n) :
    MvPolynomial (Fin n) F :=
  (φ.map (arithmetizeClause F)).prod

theorem arithmetizeFalsifiedLit_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (ℓ : Fin n × Bool) (b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0) (arithmetizeFalsifiedLit F ℓ) =
      if (b ℓ.1 == ℓ.2) then 0 else 1 := by
  rcases ℓ with ⟨i, pos⟩
  cases pos <;> cases hbi : b i <;> simp [arithmetizeFalsifiedLit, hbi]

theorem list_prod_arithmetizeFalsifiedLit_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (lits : List (Fin n × Bool)) (b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0)
        (lits.map (arithmetizeFalsifiedLit F)).prod =
      if (lits.any fun ℓ => b ℓ.1 == ℓ.2) then 0 else 1 := by
  induction lits with
  | nil => simp
  | cons ℓ rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, List.any_cons,
      arithmetizeFalsifiedLit_eval_bool, ih]
    have hmul : ∀ x y : Bool,
        ((if x = true then (0 : F) else 1) * (if y = true then (0 : F) else 1)) =
          if (x || y) = true then 0 else 1 := by
      intro x y; cases x <;> cases y <;> simp
    exact hmul (b ℓ.1 == ℓ.2) (rest.any fun ℓ => b ℓ.1 == ℓ.2)

theorem arithmetizeClause_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (C : IPClause n) (b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0) (arithmetizeClause F C) =
      if C.eval b then 1 else 0 := by
  unfold arithmetizeClause IPClause.eval
  rw [map_sub, map_one, list_prod_arithmetizeFalsifiedLit_eval_bool]
  cases (C.lits.any fun ℓ => b ℓ.1 == ℓ.2) <;> simp

/-- Arithmetization agrees with CNF truth evaluation on the entire Boolean hypercube `{0, 1}^n`. -/
theorem arithmetizeCNF_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (φ : IPCNF n) (b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0) (arithmetizeCNF F φ) =
      if φ.eval b then 1 else 0 := by
  induction φ with
  | nil => simp [arithmetizeCNF, IPCNF.eval]
  | cons C rest ih =>
    simp only [arithmetizeCNF, List.map_cons, List.prod_cons, map_mul, IPCNF.eval, List.all_cons]
    rw [arithmetizeClause_eval_bool]
    have ih' : MvPolynomial.eval (fun i => if b i then (1 : F) else 0)
        (rest.map (arithmetizeClause F)).prod =
        if (rest.all fun C => C.eval b) then 1 else 0 := ih
    rw [ih']
    have hmul : ∀ x y : Bool,
        ((if x = true then (1 : F) else 0) * (if y = true then (1 : F) else 0)) =
          if (x && y) = true then 1 else 0 := by
      intro x y; cases x <;> cases y <;> simp
    exact hmul (C.eval b) (rest.all fun C => C.eval b)

/-- The Boolean-hypercube sum of `arithmetizeCNF F φ` equals `(satCount φ : F)`. -/
theorem arithmetizeCNF_boolCubeSum (F : Type*) [CommRing F] {n : ℕ} (φ : IPCNF n) :
    boolCubeSum (arithmetizeCNF F φ) = (satCount φ : F) := by
  unfold boolCubeSum satCount
  simp_rw [arithmetizeCNF_eval_bool]
  rw [Finset.sum_boole]

theorem arithmetizeFalsifiedLit_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (ℓ : Fin n × Bool) (i : Fin n) :
    (arithmetizeFalsifiedLit F ℓ).degreeOf i ≤ if ℓ.1 = i then 1 else 0 := by
  rcases ℓ with ⟨j, pos⟩
  by_cases hij : j = i
  · subst hij
    cases pos
    · simp only [arithmetizeFalsifiedLit, Bool.false_eq_true, ↓reduceIte]
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact absurd rfl hm
    · simp only [arithmetizeFalsifiedLit, ↓reduceIte]
      refine (degreeOf_sub_le j 1 (MvPolynomial.X j)).trans ?_
      rw [MvPolynomial.degreeOf_one]
      refine max_le (Nat.zero_le 1) ?_
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact absurd rfl hm
  · have hne : i ≠ j := Ne.symm hij
    cases pos
    · simp [arithmetizeFalsifiedLit, hij, MvPolynomial.degreeOf_X_of_ne (R := F) hne]
    · simp only [arithmetizeFalsifiedLit, ↓reduceIte, hij]
      refine (degreeOf_sub_le i 1 (MvPolynomial.X j)).trans ?_
      simp [MvPolynomial.degreeOf_one, MvPolynomial.degreeOf_X_of_ne (R := F) hne]

theorem list_prod_arithmetizeFalsifiedLit_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (lits : List (Fin n × Bool)) (hnodup : (lits.map Prod.fst).Nodup) (i : Fin n) :
    ((lits.map (arithmetizeFalsifiedLit F)).prod).degreeOf i ≤
      if i ∈ lits.map Prod.fst then 1 else 0 := by
  induction lits with
  | nil => simp [MvPolynomial.degreeOf_one]
  | cons ℓ rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    rw [List.map_cons, List.prod_cons]
    have hmul := MvPolynomial.degreeOf_mul_le i
      (arithmetizeFalsifiedLit F ℓ) (rest.map (arithmetizeFalsifiedLit F)).prod
    have hlit := arithmetizeFalsifiedLit_degreeOf_le F ℓ i
    have hrest := ih hnodup_rest
    by_cases heq : ℓ.1 = i
    · subst heq
      have hnot : ℓ.1 ∉ rest.map Prod.fst := hnotmem
      simp only [↓reduceIte, hnot] at hlit hrest
      simp only [List.map_cons, List.mem_cons, true_or, ↓reduceIte]
      omega
    · have hne : i ≠ ℓ.1 := Ne.symm heq
      simp only [heq, ↓reduceIte] at hlit
      simp only [List.map_cons, List.mem_cons, hne, false_or]
      omega

theorem arithmetizeClause_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (C : IPClause n) (i : Fin n) :
    (arithmetizeClause F C).degreeOf i ≤ 1 := by
  unfold arithmetizeClause
  refine (degreeOf_sub_le i 1 _).trans ?_
  rw [MvPolynomial.degreeOf_one]
  refine max_le (Nat.zero_le 1) ?_
  refine (list_prod_arithmetizeFalsifiedLit_degreeOf_le F C.lits C.nodup_vars i).trans ?_
  split_ifs <;> omega

/-- Every variable has individual degree at most `φ.length` in `arithmetizeCNF F φ`. -/
theorem arithmetizeCNF_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (φ : IPCNF n) (i : Fin n) :
    (arithmetizeCNF F φ).degreeOf i ≤ φ.length := by
  induction φ with
  | nil => simp [arithmetizeCNF, MvPolynomial.degreeOf_one]
  | cons C rest ih =>
    have hcons : arithmetizeCNF F (C :: rest) = arithmetizeClause F C * arithmetizeCNF F rest := by
      simp [arithmetizeCNF]
    rw [hcons, List.length_cons]
    have hmul := MvPolynomial.degreeOf_mul_le i (arithmetizeClause F C) (arithmetizeCNF F rest)
    have hC := arithmetizeClause_degreeOf_le F C i
    omega

/-- In `ZMod p`, distinct natural numbers strictly below `p` remain distinct modulo `p`. -/
theorem zmod_natCast_ne_of_lt {p a b : ℕ} [NeZero p] (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro heq
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  exact hne heq

/-- **`#SAT` Sum-Check Interactive Proof**:
Over `ZMod p` for any prime `p > max (2 ^ n) (3 * n * φ.length)`, the LFKN Sum-Check protocol on
`arithmetizeCNF (ZMod p) φ` verifies `#SAT` claims `k ≤ 2 ^ n` with:
- **Perfect Completeness (`1`)** when `k = satCount φ`, and
- **Soundness (`≤ 1 / 3`)** against every adaptive prover when `k ≠ satCount φ`. -/
theorem sharpSAT_sumcheck_ip {n p : ℕ} [Fact p.Prime] (φ : IPCNF n)
    (hp : max (2 ^ n) (3 * n * φ.length) < p) (k : ℕ) (hk : k ≤ 2 ^ n) :
    (k = satCount φ →
      sumcheckAcceptProb (arithmetizeCNF (ZMod p) φ) φ.length (k : ZMod p)
        (honestSumCheckProver (arithmetizeCNF (ZMod p) φ)) = 1) ∧
    (k ≠ satCount φ →
      ∀ prover : SumCheckProver (ZMod p) n,
        sumcheckAcceptProb (arithmetizeCNF (ZMod p) φ) φ.length (k : ZMod p) prover ≤ 1 / 3) := by
  have hp_pow : 2 ^ n < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hp_deg : 3 * n * φ.length < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hdeg : ∀ i : Fin n, (arithmetizeCNF (ZMod p) φ).degreeOf i ≤ φ.length :=
    arithmetizeCNF_degreeOf_le (ZMod p) φ
  refine ⟨fun hEq => ?_, fun hNe prover => ?_⟩
  · apply sumcheck_completeness _ _ hdeg
    rw [arithmetizeCNF_boolCubeSum, hEq]
  · have hcast_ne : (k : ZMod p) ≠ boolCubeSum (arithmetizeCNF (ZMod p) φ) := by
      rw [arithmetizeCNF_boolCubeSum]
      exact zmod_natCast_ne_of_lt (lt_of_le_of_lt hk hp_pow)
        (lt_of_le_of_lt (satCount_le_pow φ) hp_pow) hNe
    have hsound := sumcheck_soundness (arithmetizeCNF (ZMod p) φ) (k : ZMod p) hdeg hcast_ne prover
    rw [ZMod.card p] at hsound
    refine hsound.trans ?_
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 3)]
    have hq : ((3 * n * φ.length : ℕ) : ℚ) < (p : ℚ) := Nat.cast_lt.2 hp_deg
    push_cast at hq
    linarith

/-- **`UNSAT` Sum-Check Interactive Proof** (the `k = 0` specialization of `#SAT`):
Over `ZMod p` for any prime `p > max (2 ^ n) (3 * n * φ.length)`:
- If `φ` is unsatisfiable (`∀ b, φ.eval b = false`), the honest prover is accepted with
  probability `1`.
- If `φ` is satisfiable (`∃ b, φ.eval b = true`), every adaptive prover is accepted with
  probability `≤ 1 / 3`. -/
theorem unsat_sumcheck_ip {n p : ℕ} [Fact p.Prime] (φ : IPCNF n)
    (hp : max (2 ^ n) (3 * n * φ.length) < p) :
    ((∀ b : Fin n → Bool, φ.eval b = false) →
      sumcheckAcceptProb (arithmetizeCNF (ZMod p) φ) φ.length (0 : ZMod p)
        (honestSumCheckProver (arithmetizeCNF (ZMod p) φ)) = 1) ∧
    ((∃ b : Fin n → Bool, φ.eval b = true) →
      ∀ prover : SumCheckProver (ZMod p) n,
        sumcheckAcceptProb (arithmetizeCNF (ZMod p) φ) φ.length (0 : ZMod p) prover ≤ 1 / 3) := by
  have hmain := sharpSAT_sumcheck_ip φ hp 0 (Nat.zero_le _)
  refine ⟨fun hunsat => ?_, fun hsat prover => ?_⟩
  · have hzero : 0 = satCount φ := by
      symm
      unfold satCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      simp [hunsat b]
    simpa using hmain.1 hzero
  · rcases hsat with ⟨b, hb⟩
    have hne : 0 ≠ satCount φ := by
      intro hzero
      have hcard : (Finset.univ.filter fun x : Fin n → Bool => φ.eval x = true).card = 0 :=
        hzero.symm
      rw [Finset.card_eq_zero] at hcard
      have hmem : b ∈ (Finset.univ.filter fun x : Fin n → Bool => φ.eval x = true) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
      rw [hcard] at hmem
      exact Finset.notMem_empty b hmem
    simpa using hmain.2 hne prover

/-! ### Positive Algebrization Bridge: Multilinear Extension Oracle `Ã_n` -/

/-- Multilinear Lagrange basis polynomial `χ_w(X) = ∏ i, (if w i then X i else 1 - X i)`
for `w : Fin n → Bool`. -/
noncomputable def multilinearBasis (F : Type*) [CommRing F] {n : ℕ} (w : Fin n → Bool) :
    MvPolynomial (Fin n) F :=
  ∏ i : Fin n, if w i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- The unique multilinear extension polynomial `Ã_n : MvPolynomial (Fin n) F` of a Boolean oracle
slice `A : (Fin n → Bool) → Bool`. -/
noncomputable def multilinearExtPoly (F : Type*) [CommRing F] {n : ℕ}
    (A : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) F :=
  ∑ w : Fin n → Bool, if A w then multilinearBasis F w else 0

/-- The number of `true` inputs of a Boolean oracle slice `A : (Fin n → Bool) → Bool`. -/
def oracleCount {n : ℕ} (A : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Bool => A w = true).card

theorem oracleCount_le_pow {n : ℕ} (A : (Fin n → Bool) → Bool) : oracleCount A ≤ 2 ^ n := by
  calc
    oracleCount A ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

theorem multilinearBasis_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (w b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0) (multilinearBasis F w) =
      if b = w then 1 else 0 := by
  unfold multilinearBasis
  rw [map_prod]
  by_cases hbw : b = w
  · subst hbw
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hbi : b i <;> simp [hbi]
  · simp only [hbw, ↓reduceIte]
    have hex : ∃ i : Fin n, b i ≠ w i := by
      by_contra hall
      push Not at hall
      exact hbw (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hbi : b i <;> cases hwi : w i <;> simp_all

/-- `multilinearExtPoly F A` agrees with `A` on every point of the Boolean hypercube `{0, 1}^n`. -/
theorem multilinearExtPoly_eval_bool (F : Type*) [CommRing F] {n : ℕ}
    (A : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    MvPolynomial.eval (fun i => if b i then (1 : F) else 0) (multilinearExtPoly F A) =
      if A b then 1 else 0 := by
  unfold multilinearExtPoly
  rw [map_sum]
  rw [Finset.sum_eq_single b]
  · cases hAb : A b
    · simp
    · simp [multilinearBasis_eval_bool]
  · intro w _ hwb
    cases hAw : A w
    · simp
    · simp [multilinearBasis_eval_bool, Ne.symm hwb]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- The Boolean-hypercube sum of `multilinearExtPoly F A` equals `(oracleCount A : F)`. -/
theorem multilinearExtPoly_boolCubeSum (F : Type*) [CommRing F] {n : ℕ}
    (A : (Fin n → Bool) → Bool) :
    boolCubeSum (multilinearExtPoly F A) = (oracleCount A : F) := by
  unfold boolCubeSum oracleCount
  simp_rw [multilinearExtPoly_eval_bool]
  rw [Finset.sum_boole]

theorem multilinearBasis_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (w : Fin n → Bool) (i : Fin n) :
    (multilinearBasis F w).degreeOf i ≤ 1 := by
  unfold multilinearBasis
  refine (MvPolynomial.degreeOf_prod_le i _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · cases hwi : w i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (degreeOf_sub_le i 1 (MvPolynomial.X i)).trans ?_
      rw [MvPolynomial.degreeOf_one]
      refine max_le (Nat.zero_le 1) ?_
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact absurd rfl hm
    · simp only [↓reduceIte]
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact absurd rfl hm
  · intro j _ hji
    have hne : i ≠ j := Ne.symm hji
    cases hwi : w j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ((1 : MvPolynomial (Fin n) F) - MvPolynomial.X j).degreeOf i ≤ 0 :=
        (degreeOf_sub_le i (1 : MvPolynomial (Fin n) F) (MvPolynomial.X j)).trans
          (by simp [MvPolynomial.degreeOf_one, MvPolynomial.degreeOf_X_of_ne (R := F) hne])
      exact Nat.eq_zero_of_le_zero h0
    · simp [MvPolynomial.degreeOf_X_of_ne (R := F) hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every variable has individual degree at most `1` in `multilinearExtPoly F A`. -/
theorem multilinearExtPoly_degreeOf_le (F : Type*) [CommRing F] {n : ℕ}
    (A : (Fin n → Bool) → Bool) (i : Fin n) :
    (multilinearExtPoly F A).degreeOf i ≤ 1 := by
  unfold multilinearExtPoly
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro w _
  split_ifs
  · exact multilinearBasis_degreeOf_le F w i
  · simp [MvPolynomial.degreeOf_zero]

/-- **Positive Algebrization Witness (`algebrizing_sumcheck_oracle`)**:
For any Boolean oracle slice `A : (Fin n → Bool) → Bool` and any prime `p > 2 ^ n`, the LFKN
Sum-Check protocol on the multilinear extension `Ã_n = multilinearExtPoly (ZMod p) A` (individual
degree `≤ 1`) verifies counts `k ≤ 2 ^ n` with:
- **Perfect Completeness (`1`)** when `k = oracleCount A`,
- **Soundness (`≤ n / p`)** against every adaptive prover when `k ≠ oracleCount A`,
- **Single-query oracle access**: on each challenge vector `r`, `sumcheckAccepts` queries `Ã_n`
  at the single point `r` (`sumcheckAccepts_congr_eval`). -/
theorem algebrizing_sumcheck_oracle {n p : ℕ} [Fact p.Prime] (A : (Fin n → Bool) → Bool)
    (hp : 2 ^ n < p) (k : ℕ) (hk : k ≤ 2 ^ n) :
    (k = oracleCount A →
      sumcheckAcceptProb (multilinearExtPoly (ZMod p) A) 1 (k : ZMod p)
        (honestSumCheckProver (multilinearExtPoly (ZMod p) A)) = 1) ∧
    (k ≠ oracleCount A →
      ∀ prover : SumCheckProver (ZMod p) n,
        sumcheckAcceptProb (multilinearExtPoly (ZMod p) A) 1 (k : ZMod p) prover ≤
          (n : ℚ) / p) := by
  have hdeg : ∀ i : Fin n, (multilinearExtPoly (ZMod p) A).degreeOf i ≤ 1 :=
    multilinearExtPoly_degreeOf_le (ZMod p) A
  refine ⟨fun hEq => ?_, fun hNe prover => ?_⟩
  · apply sumcheck_completeness _ _ hdeg
    rw [multilinearExtPoly_boolCubeSum, hEq]
  · have hcast_ne : (k : ZMod p) ≠ boolCubeSum (multilinearExtPoly (ZMod p) A) := by
      rw [multilinearExtPoly_boolCubeSum]
      exact zmod_natCast_ne_of_lt (lt_of_le_of_lt hk hp)
        (lt_of_le_of_lt (oracleCount_le_pow A) hp) hNe
    have hsound := sumcheck_soundness (multilinearExtPoly (ZMod p) A) (k : ZMod p)
      hdeg hcast_ne prover
    rw [ZMod.card p] at hsound
    simpa using hsound

/-! ## Section 5: Optimal-Prover Game-Tree Recurrence (`IP ⊆ PSPACE`) -/

/-- A general `n`-round public-coin verifier over challenge space `C` and prover message space `M`:
accepts or rejects given the complete transcript of prover messages `Fin n → M` and verifier
random challenges `Fin n → C`. -/
abbrev PublicCoinVerifier (C M : Type*) (n : ℕ) :=
  (Fin n → M) → (Fin n → C) → Bool

/-- A general `n`-round adaptive prover over challenge space `C` and message space `M`. -/
abbrev PublicCoinProver (C M : Type*) (n : ℕ) :=
  ∀ i : Fin n, (Fin i → C) → M

/-- The message transcript generated by an adaptive prover `prover` on verifier coins `r`. -/
def proverTranscript {C M : Type*} {n : ℕ} (prover : PublicCoinProver C M n) (r : Fin n → C) :
    Fin n → M :=
  fun i => prover i (prefixChallenges r i)

/-- Fix the first round of an `(n + 1)`-round verifier to prover message `m` and challenge `c`. -/
def fixVerifierRound {C M : Type*} {n : ℕ} (V : PublicCoinVerifier C M (n + 1))
    (m : M) (c : C) : PublicCoinVerifier C M n :=
  fun ms cs => V (Fin.cons m ms) (Fin.cons c cs)

/-- Shift an `(n + 1)`-round adaptive prover by fixing the first verifier challenge to `c`. -/
def shiftPublicCoinProver {C M : Type*} {n : ℕ} (prover : PublicCoinProver C M (n + 1)) (c : C) :
    PublicCoinProver C M n :=
  fun i prev => prover i.succ (Fin.cons c prev)

/-- Exact rational acceptance probability of a public-coin verifier `V` interacting with an
adaptive prover `prover` over uniformly random coins `r : Fin n → C`. -/
def acceptProb {C M : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
    (V : PublicCoinVerifier C M n) (prover : PublicCoinProver C M n) : ℚ :=
  ((Finset.univ.filter fun r : Fin n → C => V (proverTranscript prover r) r = true).card : ℚ) /
    (Fintype.card C : ℚ) ^ n

/-- The exact `n`-round max-average game-tree acceptance probability (`IP ⊆ PSPACE` recurrence):
at each round, maximizes over prover messages `m : M` and averages over verifier coins `c : C`. -/
def optAcceptProb {C M : Type*} [Fintype C] [Fintype M] [Nonempty M] :
    ∀ {n : ℕ}, PublicCoinVerifier C M n → ℚ
  | 0, V => if V Fin.elim0 Fin.elim0 then 1 else 0
  | _ + 1, V =>
    Finset.univ.sup' Finset.univ_nonempty fun m : M =>
      (∑ c : C, optAcceptProb (fixVerifierRound V m c)) / (Fintype.card C : ℚ)

theorem acceptProb_zero {C M : Type*} [Fintype C] [DecidableEq C]
    (V : PublicCoinVerifier C M 0) (prover : PublicCoinProver C M 0) :
    acceptProb V prover = if V Fin.elim0 Fin.elim0 then 1 else 0 := by
  unfold acceptProb
  have htr : ∀ r : Fin 0 → C, proverTranscript prover r = Fin.elim0 := fun r => by
    funext i; exact Fin.elim0 i
  have hr : ∀ r : Fin 0 → C, r = Fin.elim0 := fun r => by
    funext i; exact Fin.elim0 i
  cases hV : V Fin.elim0 Fin.elim0
  · have hempty : (Finset.univ.filter fun r : Fin 0 → C =>
        V (proverTranscript prover r) r = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      rw [htr r, hr r, hV]
      simp
    rw [hempty]
    simp
  · have huniv : (Finset.univ.filter fun r : Fin 0 → C =>
        V (proverTranscript prover r) r = true) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htr r, hr r, hV]
      simp
    rw [huniv]
    simp

theorem acceptProb_succ {C M : Type*} [Fintype C] [Nonempty C] [DecidableEq C] {n : ℕ}
    (V : PublicCoinVerifier C M (n + 1)) (prover : PublicCoinProver C M (n + 1)) :
    acceptProb V prover =
      (∑ c : C, acceptProb (fixVerifierRound V (prover 0 Fin.elim0) c)
        (shiftPublicCoinProver prover c)) / (Fintype.card C : ℚ) := by
  unfold acceptProb
  have hcard :
      (Finset.univ.filter fun r : Fin (n + 1) → C =>
          V (proverTranscript prover r) r = true).card =
        ∑ c : C, (Finset.univ.filter fun t : Fin n → C =>
          fixVerifierRound V (prover 0 Fin.elim0) c
            (proverTranscript (shiftPublicCoinProver prover c) t) t = true).card := by
    rw [card_filter_univ_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext t
    have htr : proverTranscript prover (Fin.cons c t) =
        Fin.cons (prover 0 Fin.elim0) (proverTranscript (shiftPublicCoinProver prover c) t) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [proverTranscript, prefixChallenges_zero]
      · intro j
        simp [proverTranscript, shiftPublicCoinProver, prefixChallenges_succ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fixVerifierRound, htr]
  rw [hcard, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [div_div, pow_succ]

/-- **Upper Bound (`acceptProb_le_optAcceptProb`)**:
No adaptive prover can achieve acceptance probability exceeding `optAcceptProb V`. -/
theorem acceptProb_le_optAcceptProb {C M : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype M] [Nonempty M] :
    ∀ {n : ℕ} (V : PublicCoinVerifier C M n) (prover : PublicCoinProver C M n),
      acceptProb V prover ≤ optAcceptProb V
  | 0, V, prover => by
    rw [acceptProb_zero]
    exact le_rfl
  | _ + 1, V, prover => by
    rw [acceptProb_succ]
    have hC_pos : (0 : ℚ) < (Fintype.card C : ℚ) := Nat.cast_pos.2 Fintype.card_pos
    have havg :
        (∑ c : C, acceptProb (fixVerifierRound V (prover 0 Fin.elim0) c)
          (shiftPublicCoinProver prover c)) / (Fintype.card C : ℚ) ≤
        (∑ c : C, optAcceptProb (fixVerifierRound V (prover 0 Fin.elim0) c)) /
          (Fintype.card C : ℚ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hC_pos)
      exact Finset.sum_le_sum fun c _ =>
        acceptProb_le_optAcceptProb (fixVerifierRound V (prover 0 Fin.elim0) c)
          (shiftPublicCoinProver prover c)
    exact havg.trans (Finset.le_sup' (f := fun m : M =>
      (∑ c : C, optAcceptProb (fixVerifierRound V m c)) / (Fintype.card C : ℚ))
      (Finset.mem_univ (prover 0 Fin.elim0)))

/-- **Existence of an Optimal Prover (`exists_optimal_prover`)**:
For every `n`-round public-coin verifier `V` over finite nonempty message and challenge spaces,
there exists an adaptive prover achieving `optAcceptProb V` exactly. -/
theorem exists_optimal_prover {C M : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype M] [Nonempty M] :
    ∀ {n : ℕ} (V : PublicCoinVerifier C M n),
      ∃ prover : PublicCoinProver C M n, acceptProb V prover = optAcceptProb V
  | 0, V => ⟨fun i => Fin.elim0 i, acceptProb_zero V _⟩
  | n + 1, V => by
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun m : M => (∑ c : C, optAcceptProb (fixVerifierRound V m c)) / (Fintype.card C : ℚ))
    have hsub : ∀ c : C, ∃ p : PublicCoinProver C M n,
        acceptProb (fixVerifierRound V m₀ c) p = optAcceptProb (fixVerifierRound V m₀ c) :=
      fun c => exists_optimal_prover (fixVerifierRound V m₀ c)
    choose subProver hsubProver using hsub
    let Popt : PublicCoinProver C M (n + 1) := fun i prev =>
      Fin.cases (motive := fun k : Fin (n + 1) => (Fin k.1 → C) → M)
        (fun _ => m₀)
        (fun j prev' => subProver (prev' ⟨0, Nat.zero_lt_succ j.1⟩) j (Fin.tail (n := j.1) prev'))
        i prev
    refine ⟨Popt, ?_⟩
    rw [acceptProb_succ]
    have h0 : Popt 0 Fin.elim0 = m₀ := rfl
    have hshift : ∀ c : C, shiftPublicCoinProver Popt c = subProver c := by
      intro c
      funext j prev
      simp only [shiftPublicCoinProver, Popt, Fin.cases_succ]
      rfl
    rw [h0]
    simp_rw [hshift, hsubProver]
    exact hm₀.symm

/-! ### Specialization of the Optimal-Prover Recurrence to Sum-Check -/

/-- Finite encoding of univariate polynomials of degree `≤ d` over `F`, with `none` representing
any polynomial whose degree exceeds `d` (which is rejected by the Sum-Check verifier). -/
abbrev BoundedPolyMsg (F : Type*) (d : ℕ) := Option (Fin (d + 1) → F)

/-- Encode any univariate polynomial `g : Polynomial F` into `BoundedPolyMsg F d`. -/
noncomputable def encodePolyMsg {F : Type*} [Semiring F] (d : ℕ) (g : Polynomial F) :
    BoundedPolyMsg F d :=
  if g.natDegree ≤ d then some (fun k : Fin (d + 1) => g.coeff k.1) else none

/-- Decode a `BoundedPolyMsg F d` back to a univariate polynomial over `F`; `none` decodes to
`X ^ (d + 1)`, which has degree `d + 1 > d`. -/
noncomputable def decodePolyMsg {F : Type*} [Field F] (d : ℕ) : BoundedPolyMsg F d → Polynomial F
  | none => Polynomial.X ^ (d + 1)
  | some c => ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.1

theorem decodePolyMsg_encodePolyMsg {F : Type*} [Field F] {d : ℕ} {g : Polynomial F}
    (hdeg : g.natDegree ≤ d) :
    decodePolyMsg d (encodePolyMsg d g) = g := by
  simp only [encodePolyMsg, hdeg, ↓reduceIte, decodePolyMsg]
  rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (g.coeff k) * Polynomial.X ^ k) (d + 1)]
  exact (Polynomial.as_sum_range_C_mul_X_pow' g (Nat.lt_succ_of_le hdeg)).symm

theorem decodePolyMsg_none_natDegree {F : Type*} [Field F] (d : ℕ) :
    (decodePolyMsg d (none : BoundedPolyMsg F d)).natDegree = d + 1 := by
  simp [decodePolyMsg]

/-- The Sum-Check verifier expressed as a `PublicCoinVerifier` over the finite message type
`BoundedPolyMsg F d`. -/
noncomputable def sumcheckPublicCoinVerifier {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) :
    PublicCoinVerifier F (BoundedPolyMsg F d) n :=
  fun ms r =>
    let claimed : ∀ k : ℕ, k ≤ n → F := fun k hk =>
      match k, hk with
      | 0, _ => H
      | j + 1, hj => (decodePolyMsg d (ms ⟨j, hj⟩)).eval (r ⟨j, hj⟩)
    decide ((∀ i : Fin n,
        (decodePolyMsg d (ms i)).natDegree ≤ d ∧
        (decodePolyMsg d (ms i)).eval 0 + (decodePolyMsg d (ms i)).eval 1 =
          claimed i.1 (Nat.le_of_lt i.2)) ∧
      claimed n (le_refl n) = MvPolynomial.eval r P)

/-- Exact `n`-round optimal Sum-Check acceptance probability over all adaptive provers. -/
noncomputable def optSumCheckProb {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) : ℚ :=
  optAcceptProb (sumcheckPublicCoinVerifier P d H)

/-- Every adaptive Sum-Check prover's acceptance probability is bounded above by
`optSumCheckProb P d H`. -/
theorem sumcheckAcceptProb_le_optSumCheckProb {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) (prover : SumCheckProver F n) :
    sumcheckAcceptProb P d H prover ≤ optSumCheckProb P d H := by
  let encProver : PublicCoinProver F (BoundedPolyMsg F d) n :=
    fun i prev => encodePolyMsg d (prover i prev)
  have hfilt :
      (Finset.univ.filter fun r : Fin n → F => sumcheckAccepts P d H prover r = true) =
        (Finset.univ.filter fun r : Fin n → F =>
          sumcheckPublicCoinVerifier P d H (proverTranscript encProver r) r = true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold sumcheckAccepts sumcheckPublicCoinVerifier
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hall, hfinal⟩
      have hdec : ∀ i : Fin n,
          decodePolyMsg d (proverTranscript encProver r i) =
            prover i (prefixChallenges r i) := fun i =>
        decodePolyMsg_encodePolyMsg (hall i).1
      have hclaim : ∀ (k : ℕ) (hk : k ≤ n),
          (match k, hk with
            | 0, _ => H
            | j + 1, hj =>
              (decodePolyMsg d (proverTranscript encProver r ⟨j, hj⟩)).eval (r ⟨j, hj⟩)) =
            sumcheckClaimed H prover r k hk := by
        intro k hk
        cases k with
        | zero => rfl
        | succ j =>
          simp only [sumcheckClaimed]
          rw [hdec ⟨j, hk⟩]
      refine ⟨fun i => ?_, ?_⟩
      · rw [hdec i, hclaim i.1 (Nat.le_of_lt i.2)]
        exact hall i
      · rw [hclaim n (le_refl n)]
        exact hfinal
    · rintro ⟨hall, hfinal⟩
      have hdeg_orig : ∀ i : Fin n, (prover i (prefixChallenges r i)).natDegree ≤ d := by
        intro i
        by_contra hgt
        have hnone : proverTranscript encProver r i = none := by
          simp [proverTranscript, encProver, encodePolyMsg, hgt]
        have hle := (hall i).1
        rw [hnone, decodePolyMsg_none_natDegree] at hle
        omega
      have hdec : ∀ i : Fin n,
          decodePolyMsg d (proverTranscript encProver r i) =
            prover i (prefixChallenges r i) := fun i =>
        decodePolyMsg_encodePolyMsg (hdeg_orig i)
      have hclaim : ∀ (k : ℕ) (hk : k ≤ n),
          (match k, hk with
            | 0, _ => H
            | j + 1, hj =>
              (decodePolyMsg d (proverTranscript encProver r ⟨j, hj⟩)).eval (r ⟨j, hj⟩)) =
            sumcheckClaimed H prover r k hk := by
        intro k hk
        cases k with
        | zero => rfl
        | succ j =>
          simp only [sumcheckClaimed]
          rw [hdec ⟨j, hk⟩]
      refine ⟨fun i => ?_, ?_⟩
      · have hi := hall i
        rw [hdec i, hclaim i.1 (Nat.le_of_lt i.2)] at hi
        exact hi
      · rw [hclaim n (le_refl n)] at hfinal
        exact hfinal
  have heq : sumcheckAcceptProb P d H prover =
      acceptProb (sumcheckPublicCoinVerifier P d H) encProver := by
    unfold sumcheckAcceptProb acceptProb
    rw [hfilt]
  rw [heq]
  exact acceptProb_le_optAcceptProb (sumcheckPublicCoinVerifier P d H) encProver

/-- There exists an optimal adaptive Sum-Check prover achieving `optSumCheckProb P d H` exactly. -/
theorem exists_optimal_sumcheck_prover {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) (d : ℕ) (H : F) :
    ∃ prover : SumCheckProver F n, sumcheckAcceptProb P d H prover = optSumCheckProb P d H := by
  obtain ⟨optP, hoptP⟩ := exists_optimal_prover (sumcheckPublicCoinVerifier P d H)
  let scProver : SumCheckProver F n := fun i prev => decodePolyMsg d (optP i prev)
  refine ⟨scProver, ?_⟩
  unfold optSumCheckProb
  rw [← hoptP]
  have hfilt :
      (Finset.univ.filter fun r : Fin n → F => sumcheckAccepts P d H scProver r = true) =
        (Finset.univ.filter fun r : Fin n → F =>
          sumcheckPublicCoinVerifier P d H (proverTranscript optP r) r = true) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold sumcheckAccepts sumcheckPublicCoinVerifier
    simp only [decide_eq_true_eq]
    have hclaim : ∀ (k : ℕ) (hk : k ≤ n),
        sumcheckClaimed H scProver r k hk =
          match k, hk with
          | 0, _ => H
          | j + 1, hj => (decodePolyMsg d (proverTranscript optP r ⟨j, hj⟩)).eval (r ⟨j, hj⟩) := by
      intro k hk
      cases k with
      | zero => rfl
      | succ j => rfl
    simp_rw [hclaim]
    rfl
  unfold sumcheckAcceptProb acceptProb
  rw [hfilt]

/-- Characterization of `optSumCheckProb` for true claims: equals `1`. -/
theorem optSumCheckProb_eq_one_of_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (H : F)
    (hdeg : ∀ i : Fin n, P.degreeOf i ≤ d) (hH : H = boolCubeSum P) :
    optSumCheckProb P d H = 1 := by
  apply le_antisymm
  · obtain ⟨prover, hprover⟩ := exists_optimal_sumcheck_prover P d H
    rw [← hprover]
    unfold sumcheckAcceptProb
    have hF_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.2 Fintype.card_pos
    have hFn_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ n := pow_pos hF_pos n
    rw [div_le_one hFn_pos]
    have hle : (Finset.univ.filter fun r : Fin n → F =>
        sumcheckAccepts P d H prover r = true).card ≤ Fintype.card F ^ n := by
      calc
        (Finset.univ.filter fun r : Fin n → F =>
            sumcheckAccepts P d H prover r = true).card
            ≤ (Finset.univ : Finset (Fin n → F)).card := Finset.card_filter_le _ _
        _ = Fintype.card F ^ n := by simp
    exact_mod_cast hle
  · rw [← sumcheck_completeness P H hdeg hH]
    exact sumcheckAcceptProb_le_optSumCheckProb P d H (honestSumCheckProver P)

/-- Characterization of `optSumCheckProb` for false claims: at most `(n * d : ℚ) / |F|`. -/
theorem optSumCheckProb_le_of_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (H : F)
    (hdeg : ∀ i : Fin n, P.degreeOf i ≤ d) (hne : H ≠ boolCubeSum P) :
    optSumCheckProb P d H ≤ (n * d : ℚ) / Fintype.card F := by
  obtain ⟨prover, hprover⟩ := exists_optimal_sumcheck_prover P d H
  rw [← hprover]
  exact sumcheck_soundness P H hdeg hne prover

end ComplexityTheory
