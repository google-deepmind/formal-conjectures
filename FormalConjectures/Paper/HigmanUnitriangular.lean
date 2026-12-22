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
# Higman's Conjecture on Conjugacy Classes of Unitriangular Groups

For a positive integer $n$ and a finite field $\mathbb{F}_q$ of order $q$, let $U_n(\mathbb{F}_q)$
denote the group of $n \times n$ upper unitriangular matrices over $\mathbb{F}_q$ (upper triangular
matrices with $1$'s on the main diagonal). Let $k(U_n(\mathbb{F}_q))$ be the number of conjugacy
classes of $U_n(\mathbb{F}_q)$.

**Higman's conjecture** [Hi60] states that for every $n \ge 1$, there exists a polynomial
$P_n \in \mathbb{Z}[X]$ such that for every finite field $\mathbb{F}_q$,
$$k(U_n(\mathbb{F}_q)) = P_n(q).$$

For small $n$, the polynomials are $P_1(q) = 1$, $P_2(q) = q$, $P_3(q) = q^2 + q - 1$,
$P_4(q) = 2q^3 + q^2 - 2q$, and $P_5(q) = 5q^4 - 5q^2 + 1$.
Vera-López and Arregi [VLA03] verified the conjecture for $n \le 13$, and Pak and Soffer [PS15]
verified it for $n \le 16$ while presenting evidence suggesting it may fail for $n \ge 59$.
The conjecture remains open in general.

*References:*
- [Hi60] G. Higman, *Enumerating $p$-groups. I: Inequalities*, Proc. London Math. Soc. (3) 10
  (1960), 24–30.
- [VLA03] A. Vera-López and J. M. Arregi, *Conjugacy classes in unitriangular matrices*,
  Linear Algebra Appl. 370 (2003), 85–124.
- [PS15] I. Pak and A. Soffer, *On Higman's $k(U_n(\mathbb{F}_q))$ conjecture*,
  [arXiv:1507.00411](https://arxiv.org/abs/1507.00411) (2015).
-/

@[expose] public section

open Matrix Polynomial

namespace HigmanUnitriangular

/-- The subgroup $U_n(K)$ of $n \times n$ upper unitriangular matrices in $\mathrm{GL}_n(K)$:
matrices with $1$'s on the diagonal and $0$'s strictly below the diagonal. -/
def unitriangularSubgroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (Fin n) K) where
  carrier := {M | (∀ i, (M : Matrix (Fin n) (Fin n) K) i i = 1) ∧
    (∀ i j, j < i → (M : Matrix (Fin n) (Fin n) K) i j = 0)}
  mul_mem' {A B} hA hB := by
    refine ⟨fun i => ?_, fun i j hji => ?_⟩
    · change ∑ k : Fin n, (A : Matrix (Fin n) (Fin n) K) i k *
        (B : Matrix (Fin n) (Fin n) K) k i = 1
      rw [Finset.sum_eq_single i]
      · simp [hA.1 i, hB.1 i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · simp [hA.2 i k hlt]
        · simp [hB.2 k i hgt]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · change ∑ k : Fin n, (A : Matrix (Fin n) (Fin n) K) i k *
        (B : Matrix (Fin n) (Fin n) K) k j = 0
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · simp [hA.2 i k hki]
      · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
        simp [hB.2 k j hjk]
  one_mem' := ⟨fun i => by simp, fun i j hji => by
    change (1 : Matrix (Fin n) (Fin n) K) i j = 0
    simp [Matrix.one_apply_ne (ne_of_gt hji)]⟩
  inv_mem' {A} hA := by
    have hmul : (↑(A⁻¹) : Matrix (Fin n) (Fin n) K) * (↑A : Matrix (Fin n) (Fin n) K) = 1 := by
      simp
    have hbelow_nat : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → ∀ i : Fin n, j < i →
        (↑(A⁻¹) : Matrix (Fin n) (Fin n) K) i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hjm i hji
        have hij := congrFun (congrFun hmul i) j
        simp only [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hji)] at hij
        rw [Finset.sum_eq_single j] at hij
        · simpa [hA.1 j] using hij
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · rw [ih k.1 (hjm ▸ hlt) k rfl i (lt_trans hlt hji), zero_mul]
          · rw [hA.2 k j hgt, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    have hbelow : ∀ j : Fin n, ∀ i : Fin n, j < i →
        (↑(A⁻¹) : Matrix (Fin n) (Fin n) K) i j = 0 :=
      fun j => hbelow_nat j.1 j rfl
    refine ⟨fun i => ?_, fun i j hji => hbelow j i hji⟩
    have hii := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    rw [Finset.sum_eq_single i] at hii
    · simpa [hA.1 i] using hii
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hbelow k i hlt, zero_mul]
      · rw [hA.2 k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/--
**Higman's conjecture** [Hi60]: for every $n \ge 1$, there exists a polynomial $P \in \mathbb{Z}[X]$
such that for every finite field $K$, the number of conjugacy classes of the upper unitriangular
group $U_n(K)$ equals $P(|K|)$.
-/
@[category research open, AMS 20]
theorem higman_unitriangular_conjecture (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℤ[X], ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card (ConjClasses (unitriangularSubgroup n K)) : ℤ) = P.eval (Fintype.card K : ℤ) := by
  sorry

/-- For $n = 1$, $U_1(K)$ is the trivial group, so $k(U_1(K)) = 1$. -/
@[category test, AMS 20]
theorem higman_unitriangular_one :
    ∃ P : ℤ[X], ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card (ConjClasses (unitriangularSubgroup 1 K)) : ℤ) = P.eval (Fintype.card K : ℤ) := by
  refine ⟨1, fun K _ _ => ?_⟩
  have : Subsingleton (unitriangularSubgroup 1 K) := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    apply Units.ext
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    rw [a.2.1 0, b.2.1 0]
  have : Subsingleton (ConjClasses (unitriangularSubgroup 1 K)) :=
    ⟨fun x y => by
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b => rw [Subsingleton.elim a b]⟩
  simp [Nat.card_unique]

/-- Helper constructing the $2 \times 2$ upper unitriangular matrix with off-diagonal entry $a$. -/
private def ut2 {K : Type*} [CommRing K] (a : K) : unitriangularSubgroup 2 K :=
  ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
   ⟨fun i => by fin_cases i <;> simp, fun i j hji => by
      fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- For $n = 2$, $U_2(K) \cong (K, +)$ is abelian, so $k(U_2(K)) = |K|$ (polynomial $P_2(X) = X$). -/
@[category test, AMS 20]
theorem higman_unitriangular_two :
    ∃ P : ℤ[X], ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card (ConjClasses (unitriangularSubgroup 2 K)) : ℤ) = P.eval (Fintype.card K : ℤ) := by
  refine ⟨X, fun K _ _ => ?_⟩
  have hcomm : ∀ x y : unitriangularSubgroup 2 K, x * y = y * x := by
    intro x y
    apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x.2.1, y.2.1, x.2.2 1 0 (by decide),
        y.2.2 1 0 (by decide)]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x.2.1, y.2.1, add_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x.2.2 1 0 (by decide), y.2.2 1 0 (by decide)]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x.2.1, y.2.1, x.2.2 1 0 (by decide),
        y.2.2 1 0 (by decide)]
  have e1 : ConjClasses (unitriangularSubgroup 2 K) ≃ unitriangularSubgroup 2 K :=
    { toFun := Quot.lift id (fun a b hab => by
        obtain ⟨c, hc⟩ := isConj_iff.mp hab
        have h : c * a * c⁻¹ = a := by rw [hcomm c a, mul_inv_cancel_right]
        exact h.symm.trans hc)
      invFun := ConjClasses.mk
      left_inv := fun q => by induction q using Quotient.ind with | _ a => rfl
      right_inv := fun a => rfl }
  have e2 : unitriangularSubgroup 2 K ≃ K :=
    { toFun := fun g => (g.1 : Matrix (Fin 2) (Fin 2) K) 0 1
      invFun := ut2
      left_inv := fun g => by
        apply Subtype.ext; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j
        · exact (g.2.1 0).symm
        · rfl
        · exact (g.2.2 1 0 (by decide)).symm
        · exact (g.2.1 1).symm
      right_inv := fun a => rfl }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, eval_X]

/-- Helper constructing the $3 \times 3$ upper unitriangular matrix with entries $(a, b, c)$. -/
private def ut3 {K : Type*} [CommRing K] (a b c : K) : unitriangularSubgroup 3 K :=
  ⟨⟨!![1, a, c; 0, 1, b; 0, 0, 1], !![1, -a, a * b - c; 0, 1, -b; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring⟩,
   ⟨fun i => by fin_cases i <;> simp, fun i j hji => by
      fin_cases i <;> fin_cases j <;> simp_all⟩⟩

@[category API, AMS 20]
private lemma ut3_01 {K : Type*} [CommRing K] (a b c : K) :
    ((ut3 a b c).1 : Matrix (Fin 3) (Fin 3) K) 0 1 = a := rfl

@[category API, AMS 20]
private lemma ut3_12 {K : Type*} [CommRing K] (a b c : K) :
    ((ut3 a b c).1 : Matrix (Fin 3) (Fin 3) K) 1 2 = b := rfl

@[category API, AMS 20]
private lemma ut3_02 {K : Type*} [CommRing K] (a b c : K) :
    ((ut3 a b c).1 : Matrix (Fin 3) (Fin 3) K) 0 2 = c := rfl

@[category API, AMS 20]
private lemma ut3_eq {K : Type*} [CommRing K] (g : unitriangularSubgroup 3 K) :
    g = ut3 ((g.1 : Matrix (Fin 3) (Fin 3) K) 0 1)
            ((g.1 : Matrix (Fin 3) (Fin 3) K) 1 2)
            ((g.1 : Matrix (Fin 3) (Fin 3) K) 0 2) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j
  · exact g.2.1 0
  · rfl
  · rfl
  · exact g.2.2 1 0 (by decide)
  · exact g.2.1 1
  · rfl
  · exact g.2.2 2 0 (by decide)
  · exact g.2.2 2 1 (by decide)
  · exact g.2.1 2

@[category API, AMS 20]
private lemma ut3_mul {K : Type*} [CommRing K] (x y z a b c : K) :
    ut3 x y z * ut3 a b c = ut3 (x + a) (y + b) (z + c + x * b) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [ut3, Matrix.mul_apply, Fin.sum_univ_three]
  · ring
  · ring
  · ring

@[category API, AMS 20]
private lemma ut3_inv {K : Type*} [CommRing K] (x y z : K) :
    (ut3 x y z)⁻¹ = ut3 (-x) (-y) (x * y - z) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[category API, AMS 20]
private lemma ut3_conj {K : Type*} [CommRing K] (x y z a b c : K) :
    ut3 x y z * ut3 a b c * (ut3 x y z)⁻¹ = ut3 a b (c + x * b - a * y) := by
  rw [ut3_mul, ut3_inv, ut3_mul]
  congr 1 <;> ring

/-- For $n = 3$, the Heisenberg group $U_3(K)$ has $k(U_3(K)) = |K|^2 + |K| - 1$ conjugacy classes
(polynomial $P_3(X) = X^2 + X - 1$). -/
@[category test, AMS 20]
theorem higman_unitriangular_three :
    ∃ P : ℤ[X], ∀ (K : Type) [Field K] [Fintype K],
      (Nat.card (ConjClasses (unitriangularSubgroup 3 K)) : ℤ) = P.eval (Fintype.card K : ℤ) := by
  refine ⟨X ^ 2 + X - 1, fun K _ _ => ?_⟩
  classical
  let T := K ⊕ {p : K × K // p ≠ (0, 0)}
  let f : unitriangularSubgroup 3 K → T := fun g =>
    let a := (g.1 : Matrix (Fin 3) (Fin 3) K) 0 1
    let b := (g.1 : Matrix (Fin 3) (Fin 3) K) 1 2
    let c := (g.1 : Matrix (Fin 3) (Fin 3) K) 0 2
    if h : (a, b) = (0, 0) then Sum.inl c else Sum.inr ⟨(a, b), h⟩
  have hf_conj : ∀ g₁ g₂ : unitriangularSubgroup 3 K, IsConj g₁ g₂ → f g₁ = f g₂ := by
    intro g₁ g₂ hconj
    obtain ⟨h, hh⟩ := isConj_iff.mp hconj
    have hg₁ := ut3_eq g₁
    have hh_eq := ut3_eq h
    have hg₂ : g₂ = ut3 ((g₁.1 : Matrix (Fin 3) (Fin 3) K) 0 1)
        ((g₁.1 : Matrix (Fin 3) (Fin 3) K) 1 2)
        (((g₁.1 : Matrix (Fin 3) (Fin 3) K) 0 2) +
          ((h.1 : Matrix (Fin 3) (Fin 3) K) 0 1) * ((g₁.1 : Matrix (Fin 3) (Fin 3) K) 1 2) -
          ((g₁.1 : Matrix (Fin 3) (Fin 3) K) 0 1) * ((h.1 : Matrix (Fin 3) (Fin 3) K) 1 2)) := by
      rw [← hh]
      conv_lhs => rw [hg₁, hh_eq]
      exact ut3_conj _ _ _ _ _ _
    rw [hg₂]
    by_cases h0 : ((g₁.1 : Matrix (Fin 3) (Fin 3) K) 0 1,
        (g₁.1 : Matrix (Fin 3) (Fin 3) K) 1 2) = (0, 0)
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h0
      simp [f, ut3_01, ut3_12, ut3_02, ha, hb]
    · simp only [f, ut3_01, ut3_12, ut3_02]
      simp [h0]
  let toT : ConjClasses (unitriangularSubgroup 3 K) → T :=
    Quot.lift f (fun a b h => hf_conj a b h)
  let fromT : T → ConjClasses (unitriangularSubgroup 3 K) := fun t =>
    match t with
    | Sum.inl c => ConjClasses.mk (ut3 0 0 c)
    | Sum.inr ⟨(a, b), _⟩ => ConjClasses.mk (ut3 a b 0)
  have e : ConjClasses (unitriangularSubgroup 3 K) ≃ T :=
    { toFun := toT
      invFun := fromT
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ g =>
          dsimp [toT, fromT, f]
          set a := (g.1 : Matrix (Fin 3) (Fin 3) K) 0 1
          set b := (g.1 : Matrix (Fin 3) (Fin 3) K) 1 2
          set c := (g.1 : Matrix (Fin 3) (Fin 3) K) 0 2
          split_ifs with h0
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h0
            rw [ut3_eq g]
            simp only [a, b] at ha hb
            rw [ha, hb]
            rfl
          · apply ConjClasses.mk_eq_mk_iff_isConj.mpr
            rw [isConj_iff, ut3_eq g]
            by_cases hb : b = 0
            · have ha : a ≠ 0 := fun ha => h0 (Prod.ext ha hb)
              refine ⟨ut3 0 (-c * a⁻¹) 0, ?_⟩
              rw [ut3_conj]
              have hval : 0 + 0 * b - a * (-c * a⁻¹) = c := by
                field_simp [ha]
                ring
              rw [hval]
            · refine ⟨ut3 (c * b⁻¹) 0 0, ?_⟩
              rw [ut3_conj]
              have hval : 0 + (c * b⁻¹) * b - a * 0 = c := by
                field_simp [hb]
                ring
              rw [hval]
      right_inv := fun t => by
        rcases t with c | ⟨⟨a, b⟩, hab⟩
        · change f (ut3 0 0 c) = Sum.inl c
          simp [f, ut3_01, ut3_12, ut3_02]
        · change f (ut3 a b 0) = Sum.inr ⟨(a, b), hab⟩
          simp only [f, ut3_01, ut3_12, ut3_02]
          simp [hab] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcard : Fintype.card T = Fintype.card K + (Fintype.card K * Fintype.card K - 1) := by
    simp only [T, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_prod,
      Fintype.card_unique]
  rw [hcard]
  have hpos : 1 ≤ Fintype.card K * Fintype.card K := by
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    nlinarith
  have hcast : ((Fintype.card K + (Fintype.card K * Fintype.card K - 1) : ℕ) : ℤ) =
      (Fintype.card K : ℤ) + ((Fintype.card K : ℤ) * (Fintype.card K : ℤ) - 1) := by
    omega
  rw [hcast]
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
  ring

end HigmanUnitriangular
