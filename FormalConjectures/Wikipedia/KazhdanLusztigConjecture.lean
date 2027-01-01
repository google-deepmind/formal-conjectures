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
# Kazhdan–Lusztig Conjecture

Let $\mathfrak{g}$ be a finite-dimensional complex semisimple Lie algebra with Cartan subalgebra
$\mathfrak{h}$, root system $\Phi$, base $\Delta$, and Weyl group $W$. To any Coxeter system
$(W, S)$ one associates the Iwahori–Hecke algebra $\mathcal{H}(W)$ over $\mathbb{Z}[q, q^{-1}]$,
the Bruhat partial order $\le$ on $W$, the $R$-polynomials $R_{x, y}(q) \in \mathbb{Z}[q]$, and
the Kazhdan–Lusztig polynomials $P_{y, w}(q) \in \mathbb{Z}[q]$ (Kazhdan and Lusztig, 1979).

For each $w \in W$, let $w \cdot 0 = w(\rho) - \rho \in \mathfrak{h}^*$ denote the dot action of
$W$ on the zero weight, where $\rho = \frac{1}{2} \sum_{\alpha \in \Phi^+} \alpha$ is the half-sum
of the positive roots. Let $M(w \cdot 0)$ be the Verma module of highest weight $w \cdot 0$ and
$L(w \cdot 0)$ its unique simple quotient in the principal block of the BGG category $\mathcal{O}$.

The Kazhdan–Lusztig conjecture asserts that for all $w', w \in W$, the Jordan–Hölder composition
multiplicity of $L(w \cdot 0)$ in $M(w' \cdot 0)$ equals the evaluation of the Kazhdan–Lusztig
polynomial $P_{w', w}(q)$ at $q = 1$:
$$[M(w' \cdot 0) : L(w \cdot 0)] = P_{w', w}(1).$$
Equivalently, via the longest element $w_0 \in W$ (where $w_0 \cdot 0 = -2\rho$ and
$P_{w_0 x w_0, w_0 y w_0} = P_{x, y}$), the formal character of $L(w \cdot (-2\rho))$ is
$\sum_{y \le w} (-1)^{\ell(w) - \ell(y)} P_{y, w}(1) \operatorname{ch} M(y \cdot (-2\rho))$.

The conjecture was proved independently in 1981 by Beilinson and Bernstein (using $D$-module
localization on the flag variety) and by Brylinski and Kashiwara (using perverse sheaves and
intersection cohomology).

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Kazhdan%E2%80%93Lusztig_polynomial)
  (*Kazhdan–Lusztig polynomial*).
- D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. **53** (1979), 165–184. https://doi.org/10.1007/BF01390031
- A. Beilinson and J. Bernstein, *Localisation de $\mathfrak{g}$-modules*,
  C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 15–18.
- J.-L. Brylinski and M. Kashiwara, *Kazhdan–Lusztig conjecture and holonomic systems*,
  Invent. Math. **64** (1981), 387–410. https://doi.org/10.1007/BF01389132
- J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category $\mathcal{O}$*,
  Graduate Studies in Mathematics **94**, AMS (2008), Chapter 8.
- Y. Sun, *The Kazhdan–Lusztig Conjecture* (notes). https://yisun.io/notes/klconj.pdf
-/

@[expose] public section

namespace KazhdanLusztigConjecture

open Polynomial LaurentPolynomial

/-! ### Bruhat order on a Coxeter system -/

section Bruhat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- One step of the Bruhat graph: `y = x * t` for a reflection `t` with `ℓ(x) < ℓ(y)`. -/
def bruhatCover (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y

/-- The Bruhat partial order on a Coxeter system `cs`, defined as the reflexive-transitive closure
of `bruhatCover cs`. -/
def bruhatLE : W → W → Prop :=
  Relation.ReflTransGen (bruhatCover cs)

/-- The strict Bruhat order on a Coxeter system `cs`. -/
def bruhatLT (x y : W) : Prop :=
  bruhatLE cs x y ∧ x ≠ y

@[category API, AMS 5 20]
theorem bruhatLE_refl (x : W) : bruhatLE cs x x :=
  Relation.ReflTransGen.refl

@[category API, AMS 5 20]
theorem bruhatLE_trans {x y z : W} (hxy : bruhatLE cs x y) (hyz : bruhatLE cs y z) :
    bruhatLE cs x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Bruhat order respects Coxeter length. -/
@[category API, AMS 5 20]
theorem length_le_of_bruhatLE {x y : W} (h : bruhatLE cs x y) :
    cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, _, _, hlt⟩
    exact ih.trans hlt.le

/-- Strict Bruhat order strictly increases Coxeter length. -/
@[category API, AMS 5 20]
theorem length_lt_of_bruhatLT {x y : W} (h : bruhatLT cs x y) :
    cs.length x < cs.length y := by
  rcases h with ⟨hle, hne⟩
  cases hle using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest =>
    rcases hstep with ⟨_, _, _, hlt⟩
    exact lt_of_lt_of_le hlt (length_le_of_bruhatLE cs hrest)

/-- The Bruhat order is antisymmetric. -/
@[category API, AMS 5 20]
theorem bruhatLE_antisymm {x y : W} (hxy : bruhatLE cs x y) (hyx : bruhatLE cs y x) :
    x = y := by
  by_contra hne
  have h1 := length_lt_of_bruhatLT cs ⟨hxy, hne⟩
  have h2 := length_le_of_bruhatLE cs hyx
  omega

/-- The identity element is the minimum element in Bruhat order. -/
@[category API, AMS 5 20]
theorem one_bruhatLE (w : W) : bruhatLE cs 1 w := by
  suffices ∀ n (u : W), cs.length u = n → bruhatLE cs 1 u from this (cs.length w) w rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cs.length_eq_zero_iff.mp hu]
    exact bruhatLE_refl cs 1
  | succ k ih =>
    intro u hu
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, cs.length_one] at hu
      exact Nat.zero_ne_add_one k hu
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hu1
    have hlen : cs.length (u * cs.simple i) = k := by
      have := cs.isRightDescent_iff.mp hi
      omega
    refine bruhatLE_trans cs (ih (u * cs.simple i) hlen) ?_
    refine Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, ?_, ?_⟩
    · simp [mul_assoc]
    · omega

/-- Every simple reflection strictly covers the identity in Bruhat order. -/
@[category API, AMS 5 20]
theorem bruhatLT_one_simple (i : B) : bruhatLT cs 1 (cs.simple i) := by
  refine ⟨one_bruhatLE cs (cs.simple i), ?_⟩
  intro h
  have := congrArg cs.length h
  simp at this

end Bruhat

/-! ### Iwahori–Hecke algebra -/

section HeckeAlgebra

variable {B : Type*}

/-- Alternating product `T_i T_j T_i ⋯` of length `m` in the free `ℤ[T;T⁻¹]`-algebra on `B`. -/
noncomputable def alternatingWordFA (i j : B) : ℕ → FreeAlgebra ℤ[T;T⁻¹] B
  | 0 => 1
  | m + 1 => FreeAlgebra.ι ℤ[T;T⁻¹] i * alternatingWordFA j i m

/-- Defining relations of the Iwahori–Hecke algebra attached to `M : CoxeterMatrix B` over
`ℤ[T;T⁻¹]` (writing `q = T 1`): quadratic relations `T_i² = (q - 1) T_i + q` and homogeneous
braid relations `T_i T_j T_i ⋯ = T_j T_i T_j ⋯` of length `M i j` when `2 ≤ M i j`. -/
inductive HeckeRel (M : CoxeterMatrix B) :
    FreeAlgebra ℤ[T;T⁻¹] B → FreeAlgebra ℤ[T;T⁻¹] B → Prop
  | quad (i : B) :
      HeckeRel M
        (FreeAlgebra.ι ℤ[T;T⁻¹] i * FreeAlgebra.ι ℤ[T;T⁻¹] i)
        (((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) - 1) • FreeAlgebra.ι ℤ[T;T⁻¹] i +
          (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1)
  | braid (i j : B) (h : 2 ≤ M i j) :
      HeckeRel M (alternatingWordFA i j (M i j)) (alternatingWordFA j i (M i j))

/-- The Iwahori–Hecke algebra $\mathcal{H}(M)$ over $\mathbb{Z}[q, q^{-1}]$ associated to a
Coxeter matrix `M : CoxeterMatrix B`. -/
abbrev HeckeAlgebra (M : CoxeterMatrix B) : Type _ :=
  RingQuot (HeckeRel M)

/-- The canonical simple generator $T_i \in \mathcal{H}(M)$. -/
noncomputable def heckeGen (M : CoxeterMatrix B) (i : B) : HeckeAlgebra M :=
  RingQuot.mkAlgHom ℤ[T;T⁻¹] (HeckeRel M) (FreeAlgebra.ι ℤ[T;T⁻¹] i)

/-- The quadratic Hecke relation $T_i^2 = (q - 1) T_i + q$. -/
@[category API, AMS 5 17 20]
theorem heckeGen_sq (M : CoxeterMatrix B) (i : B) :
    heckeGen M i * heckeGen M i =
      ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) - 1) • heckeGen M i +
        (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • 1 := by
  have h := RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (HeckeRel.quad (M := M) i)
  simpa [heckeGen, map_mul, map_add, map_smul, map_one] using h

/-- Explicit inverse formula $T_i (q^{-1} T_i + (q^{-1} - 1)) = 1$ in $\mathcal{H}(M)$. -/
@[category API, AMS 5 17 20]
theorem heckeGen_mul_inv (M : CoxeterMatrix B) (i : B) :
    heckeGen M i *
      ((LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • heckeGen M i +
        ((LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) - 1) • (1 : HeckeAlgebra M)) = 1 := by
  rw [mul_add, Algebra.mul_smul_comm, heckeGen_sq, Algebra.mul_smul_comm, mul_one,
    smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul]
  have hT : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have hcoeff :
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * (LaurentPolynomial.T 1 - 1) +
        (LaurentPolynomial.T (-1) - 1) = 0 := by
    rw [mul_sub, hT, mul_one]
    ring
  rw [hcoeff, zero_smul, zero_add, hT, one_smul]

end HeckeAlgebra

/-! ### Kazhdan–Lusztig $R$-polynomials and $P$-polynomials -/

section KLPolynomials

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open scoped Classical in
/-- The Kazhdan–Lusztig $R$-polynomial $R_{x, y}(q) \in \mathbb{Z}[q]$ defined recursively on
$\ell(y)$: $R_{y, y} = 1$, $R_{x, y} = 0$ if $x \not\le y$, and for a left descent $s_i$ of $y$,
$R_{x, y} = R_{s_i x, s_i y}$ if $s_i x < x$ and
$R_{x, y} = q R_{s_i x, s_i y} + (q - 1) R_{x, s_i y}$ if $s_i x > x$. -/
noncomputable def rPoly (x y : W) : ℤ[X] :=
  if hxy : x = y then 1
  else if hle : bruhatLE cs x y then
    have hy1 : y ≠ 1 := by
      intro hy
      subst hy
      exact hxy (bruhatLE_antisymm cs hle (one_bruhatLE cs x))
    let i := (cs.exists_leftDescent_of_ne_one hy1).choose
    have hi : cs.IsLeftDescent y i := (cs.exists_leftDescent_of_ne_one hy1).choose_spec
    if cs.IsLeftDescent x i then
      rPoly (cs.simple i * x) (cs.simple i * y)
    else
      Polynomial.X * rPoly (cs.simple i * x) (cs.simple i * y) +
        (Polynomial.X - 1) * rPoly x (cs.simple i * y)
  else 0
termination_by cs.length y
decreasing_by all_goals exact hi

@[category API, AMS 5 20]
theorem rPoly_self (x : W) : rPoly cs x x = 1 := by
  rw [rPoly]
  simp

@[category API, AMS 5 20]
theorem rPoly_of_not_bruhatLE {x y : W} (h : ¬ bruhatLE cs x y) : rPoly cs x y = 0 := by
  have hne : x ≠ y := by
    rintro rfl
    exact h (bruhatLE_refl cs x)
  rw [rPoly]
  simp [hne, h]

/-- For every simple reflection $s_i$, $R_{1, s_i}(q) = q - 1$. -/
@[category API, AMS 5 20]
theorem rPoly_one_simple (i : B) : rPoly cs 1 (cs.simple i) = Polynomial.X - 1 := by
  have hlt := bruhatLT_one_simple cs i
  rw [rPoly]
  simp only [hlt.2, ↓reduceDIte, hlt.1]
  have hy1 : cs.simple i ≠ 1 := hlt.2.symm
  set j := (cs.exists_leftDescent_of_ne_one hy1).choose
  have hj : cs.IsLeftDescent (cs.simple i) j :=
    (cs.exists_leftDescent_of_ne_one hy1).choose_spec
  have hnot : ¬ cs.IsLeftDescent 1 j := cs.not_isLeftDescent_one j
  have hlen0 : cs.length (cs.simple j * cs.simple i) = 0 := by
    have h1 := cs.isLeftDescent_iff.mp hj
    rw [cs.length_simple] at h1
    omega
  have hmul1 : cs.simple j * cs.simple i = 1 := cs.length_eq_zero_iff.mp hlen0
  have hnotle : ¬ bruhatLE cs (cs.simple j) 1 := by
    intro hle
    have := length_le_of_bruhatLE cs hle
    simp at this
  simp [hnot, hmul1, rPoly_of_not_bruhatLE cs hnotle, rPoly_self]

open scoped Classical in
/-- The Kazhdan–Lusztig polynomial $P_{x, w}(q) \in \mathbb{Z}[q]$ for a finite Coxeter system
`cs`, defined recursively on $\ell(w) - \ell(x)$ via the bar-invariance relation
$q^{\ell(w) - \ell(x)} P_{x, w}(q^{-1}) - P_{x, w}(q) = \sum_{x < y \le w} R_{x, y}(q) P_{y, w}(q)$
and the degree bound $\deg P_{x, w} \le (\ell(w) - \ell(x) - 1) / 2$ for $x < w$. -/
noncomputable def klPoly [Finite W] (x w : W) : ℤ[X] :=
  if x = w then 1
  else if bruhatLE cs x w then
    letI := Fintype.ofFinite W
    let F : ℤ[X] :=
      (Finset.univ.filter fun y => bruhatLT cs x y ∧ bruhatLE cs y w).attach.sum
        fun y => rPoly cs x y.1 * klPoly y.1 w
    Finset.sum (Finset.range ((cs.length w - cs.length x + 1) / 2))
      fun k => Polynomial.monomial k (-(F.coeff k))
  else 0
termination_by cs.length w - cs.length x
decreasing_by
  have hy := (Finset.mem_filter.mp y.2).2
  have h1 := length_lt_of_bruhatLT cs hy.1
  have h2 := length_le_of_bruhatLE cs hy.2
  omega

@[category API, AMS 5 20]
theorem klPoly_self [Finite W] (w : W) : klPoly cs w w = 1 := by
  rw [klPoly]
  simp

@[category API, AMS 5 20]
theorem klPoly_of_not_bruhatLE [Finite W] {x w : W} (h : ¬ bruhatLE cs x w) :
    klPoly cs x w = 0 := by
  have hne : x ≠ w := by
    rintro rfl
    exact h (bruhatLE_refl cs x)
  rw [klPoly]
  simp [hne, h]

/-- For $x < w$ in Bruhat order, every coefficient of $P_{x, w}(q)$ at degree
$k \ge (\ell(w) - \ell(x)) / 2$ vanishes, i.e. $\deg P_{x, w} \le (\ell(w) - \ell(x) - 1) / 2$. -/
@[category API, AMS 5 20]
theorem klPoly_coeff_eq_zero_of_le [Finite W] {x w : W} (h : bruhatLT cs x w) {k : ℕ}
    (hk : cs.length w - cs.length x ≤ 2 * k) :
    (klPoly cs x w).coeff k = 0 := by
  rw [klPoly]
  simp only [h.2, ↓reduceIte, h.1]
  rw [← Polynomial.lcoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have hne : j ≠ k := by omega
  simp [Polynomial.coeff_monomial, hne]

/-- For every simple reflection $s_i$ in a finite Coxeter system, $P_{1, s_i}(q) = 1$. -/
@[category API, AMS 5 20]
theorem klPoly_one_simple [Finite W] (i : B) : klPoly cs 1 (cs.simple i) = 1 := by
  classical
  have hlt := bruhatLT_one_simple cs i
  rw [klPoly]
  simp only [hlt.2, ↓reduceIte, hlt.1, cs.length_simple, cs.length_one]
  let _ := Fintype.ofFinite W
  have hfilt :
      Finset.univ.filter (fun y => bruhatLT cs 1 y ∧ bruhatLE cs y (cs.simple i)) =
        {cs.simple i} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hy1, hy2⟩
      have hl1 : 0 < cs.length y := by
        simpa [cs.length_one] using length_lt_of_bruhatLT cs hy1
      by_contra hne
      have hlt2 := length_lt_of_bruhatLT cs ⟨hy2, hne⟩
      rw [cs.length_simple] at hlt2
      omega
    · rintro rfl
      exact ⟨hlt, bruhatLE_refl cs _⟩
  have hsum :
      (Finset.univ.filter fun y => bruhatLT cs 1 y ∧ bruhatLE cs y (cs.simple i)).attach.sum
        (fun y => rPoly cs 1 y.1 * klPoly cs y.1 (cs.simple i)) = Polynomial.X - 1 := by
    rw [Finset.sum_attach _ (fun y => rPoly cs 1 y * klPoly cs y (cs.simple i)),
      hfilt, Finset.sum_singleton, rPoly_one_simple, klPoly_self, mul_one]
  simp only [hsum]
  norm_num [Finset.sum_range_one]

/-- In type $A_1$, $P_{s_0, 1}(q) = 0$ and $P_{1, s_0}(q) = 1$. -/
@[category test, AMS 5 20]
theorem klPoly_A1_test
    (cs : CoxeterSystem (CoxeterMatrix.A 1) (Equiv.Perm (Fin 2))) :
    klPoly cs 1 (cs.simple 0) = 1 ∧
      klPoly cs (cs.simple 0) (cs.simple 0) = 1 ∧
      klPoly cs (cs.simple 0) 1 = 0 := by
  refine ⟨klPoly_one_simple cs 0, klPoly_self cs _, klPoly_of_not_bruhatLE cs ?_⟩
  intro hle
  have hlen := length_le_of_bruhatLE cs hle
  simp at hlen

/-- In type $A_2$, for any Coxeter system on $S_3$, $P_{1, s_0}(q) = 1$, $P_{1, s_1}(q) = 1$,
and $P_{s_0, s_0 s_1}(q) = 1$ whenever $\ell(s_0 s_1) = 2$. -/
@[category test, AMS 5 20]
theorem klPoly_A2_test
    (cs : CoxeterSystem (CoxeterMatrix.A 2) (Equiv.Perm (Fin 3)))
    (hlen : cs.length (cs.simple 0 * cs.simple 1) = 2) :
    klPoly cs 1 (cs.simple 0) = 1 ∧
      klPoly cs 1 (cs.simple 1) = 1 ∧
      klPoly cs (cs.simple 0) (cs.simple 0 * cs.simple 1) = 1 := by
  classical
  refine ⟨klPoly_one_simple cs 0, klPoly_one_simple cs 1, ?_⟩
  set s0 := cs.simple 0
  set s1 := cs.simple 1
  set w := s0 * s1
  have hs0_len : cs.length s0 = 1 := cs.length_simple 0
  have hcov : bruhatCover cs s0 w :=
    ⟨s1, cs.isReflection_simple 1, rfl, by rw [hs0_len, hlen]; omega⟩
  have hle : bruhatLE cs s0 w := Relation.ReflTransGen.single hcov
  have hne : s0 ≠ w := by
    intro h
    have := congrArg cs.length h
    rw [hs0_len, hlen] at this
    omega
  have hlt : bruhatLT cs s0 w := ⟨hle, hne⟩
  let _ := Fintype.ofFinite (Equiv.Perm (Fin 3))
  have hfilt :
      Finset.univ.filter (fun y => bruhatLT cs s0 y ∧ bruhatLE cs y w) = {w} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hy1, hy2⟩
      have hl1 : 1 < cs.length y := by
        rw [← hs0_len]
        exact length_lt_of_bruhatLT cs hy1
      by_contra hynw
      have hl2 := length_lt_of_bruhatLT cs ⟨hy2, hynw⟩
      rw [hlen] at hl2
      omega
    · rintro rfl
      exact ⟨hlt, bruhatLE_refl cs w⟩
  have hR : rPoly cs s0 w = Polynomial.X - 1 := by
    rw [rPoly]
    simp only [hne, ↓reduceDIte, hle]
    have hw1 : w ≠ 1 := by
      intro h
      rw [h, cs.length_one] at hlen
      omega
    set j := (cs.exists_leftDescent_of_ne_one hw1).choose
    have hj : cs.IsLeftDescent w j := (cs.exists_leftDescent_of_ne_one hw1).choose_spec
    have hj0 : j = 0 := by
      by_contra hne0
      have hj1 : j = 1 := by omega
      rw [hj1] at hj
      have hl1 : cs.length (s1 * w) = 1 := by
        have h := cs.isLeftDescent_iff.mp hj
        change cs.length (s1 * w) + 1 = cs.length w at h
        omega
      obtain ⟨k, hk⟩ := cs.length_eq_one_iff.mp hl1
      have hpow3 : (s1 * s0) ^ 3 = 1 := by
        have hM : CoxeterMatrix.A 2 1 0 = 3 := by decide
        have hrel := cs.simple_mul_simple_pow 1 0
        rw [hM] at hrel
        exact hrel
      fin_cases k
      · have hk0 : s1 * w = s0 := hk
        have hsq : (s1 * s0) ^ 2 = 1 := by
          calc (s1 * s0) ^ 2 = (s1 * w) * s0 := by simp [sq, w, mul_assoc]
            _ = s0 * s0 := by rw [hk0]
            _ = 1 := by simp [s0]
        have hs10 : s1 * s0 = 1 := by
          calc s1 * s0 = (s1 * s0) ^ 3 * ((s1 * s0) ^ 2)⁻¹ := by group
            _ = 1 * 1⁻¹ := by rw [hpow3, hsq]
            _ = 1 := by simp
        have hws : w = 1 := by
          have : s0 = s1 := by
            calc s0 = s1 * (s1 * s0) := by simp [s1, ← mul_assoc]
              _ = s1 := by rw [hs10, mul_one]
          simp [w, this, s1]
        exact hw1 hws
      · have hk1 : s1 * w = s1 := hk
        have hws : w = 1 := by
          calc w = s1 * (s1 * w) := by simp [s1, ← mul_assoc]
            _ = s1 * s1 := by rw [hk1]
            _ = 1 := by simp [s1]
        exact hw1 hws
    have hdesc : cs.IsLeftDescent s0 j := by
      rw [hj0]
      simp [CoxeterSystem.IsLeftDescent, s0]
    have hs0w : cs.simple j * w = s1 := by
      rw [hj0]
      simp [w, s0, ← mul_assoc]
    have hs0s0 : cs.simple j * s0 = 1 := by
      rw [hj0]
      simp [s0]
    simpa [hdesc, hs0w, hs0s0] using rPoly_one_simple cs 1
  rw [klPoly]
  simp only [hne, ↓reduceIte, hle, hlen, hs0_len]
  have hsum :
      (Finset.univ.filter fun y => bruhatLT cs s0 y ∧ bruhatLE cs y w).attach.sum
        (fun y => rPoly cs s0 y.1 * klPoly cs y.1 w) = Polynomial.X - 1 := by
    rw [Finset.sum_attach _ (fun y => rPoly cs s0 y * klPoly cs y w),
      hfilt, Finset.sum_singleton, hR, klPoly_self, mul_one]
  simp only [hsum]
  norm_num [Finset.sum_range_one]

end KLPolynomials

/-! ### Verma modules, simple quotients, and Jordan–Hölder multiplicity -/

section CategoryO

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L]

/-- The Weyl group of a finite-dimensional complex semisimple Lie algebra is finite. -/
@[category API, AMS 17 20]
theorem weylGroup_finite (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    Finite (LieAlgebra.IsKilling.rootSystem H).weylGroup := by
  let Φ := LieAlgebra.IsKilling.rootSystem H
  refine Finite.of_injective Φ.weylGroupToPerm ?_
  intro g₁ g₂ h
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective Φ
  apply LinearEquiv.ext
  intro v
  have hv : v ∈ Submodule.span ℂ (Set.range Φ.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top (P := Φ)]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨α, rfl⟩
    have hα := congrFun (congrArg DFunLike.coe h) α
    have h1 := RootPairing.weylGroup_apply_root Φ g₁ α
    have h2 := RootPairing.weylGroup_apply_root Φ g₂ α
    change g₁ • Φ.root α = g₂ • Φ.root α
    rw [h1, h2, hα]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, map_smul, hx]

open scoped Classical in
/-- The half-sum of the positive roots $\rho = \frac{1}{2} \sum_{\alpha \in \Phi^+} \alpha$
associated to a Cartan subalgebra `H` and base `b` of its root system. -/
noncomputable def rho (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) : Module.Dual ℂ H :=
  (1 / 2 : ℂ) •
    Finset.sum (H.root.attach.filter fun α => b.IsPos α)
      fun α => (LieAlgebra.IsKilling.rootSystem H).root α

/-- The dot action $w \cdot \mu = w(\mu + \rho) - \rho$ of the Weyl group on $\mathfrak{h}^*$. -/
noncomputable def dotAction (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (w : (LieAlgebra.IsKilling.rootSystem H).weylGroup)
    (μ : Module.Dual ℂ H) : Module.Dual ℂ H :=
  w • (μ + rho H b) - rho H b

@[category API, AMS 17 20]
theorem dotAction_one (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (μ : Module.Dual ℂ H) :
    dotAction H b 1 μ = μ := by
  simp [dotAction]

@[category API, AMS 17 20]
theorem dotAction_mul (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (w₁ w₂ : (LieAlgebra.IsKilling.rootSystem H).weylGroup) (μ : Module.Dual ℂ H) :
    dotAction H b (w₁ * w₂) μ = dotAction H b w₁ (dotAction H b w₂ μ) := by
  simp [dotAction, mul_smul]

/-- The defining left ideal $I_\mu \subseteq U(\mathfrak{g})$ of the Verma module $M(\mu)$,
generated by all positive root vectors $x \in \mathfrak{g}_\alpha$ ($\alpha \in \Phi^+$) and
all elements $h - \mu(h) \cdot 1$ ($h \in \mathfrak{h}$). -/
noncomputable def vermaIdeal (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (μ : Module.Dual ℂ H) :
    Submodule (UniversalEnvelopingAlgebra ℂ L) (UniversalEnvelopingAlgebra ℂ L) :=
  Submodule.span (UniversalEnvelopingAlgebra ℂ L)
    ({u | ∃ (α : H.root) (x : L), b.IsPos α ∧ x ∈ LieAlgebra.rootSpace H α.1 ∧
        u = UniversalEnvelopingAlgebra.ι ℂ x} ∪
     {u | ∃ h : H,
        u = UniversalEnvelopingAlgebra.ι ℂ (h : L) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (μ h)})

/-- The Verma module $M(\mu) = U(\mathfrak{g}) / I_\mu$ of highest weight $\mu \in \mathfrak{h}^*$.
-/
abbrev VermaModule (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (μ : Module.Dual ℂ H) : Type _ :=
  UniversalEnvelopingAlgebra ℂ L ⧸ vermaIdeal H b μ

/-- The supremum of all proper submodules of an `R`-module `M`. For a Verma module $M(\mu)$, this
is its unique maximal proper $U(\mathfrak{g})$-submodule. -/
noncomputable def maxProperSubmodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Submodule R M :=
  sSup {N : Submodule R M | N ≠ ⊤}

/-- The simple highest-weight module $L(\mu)$, defined as the quotient of the Verma module
$M(\mu)$ by its unique maximal proper submodule. -/
abbrev SimpleHighestWeight (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) (μ : Module.Dual ℂ H) : Type _ :=
  VermaModule H b μ ⧸
    maxProperSubmodule (UniversalEnvelopingAlgebra ℂ L) (VermaModule H b μ)

open scoped Classical in
/-- The multiplicity of an `R`-module `S` as a subquotient factor in a Jordan–Hölder composition
series `s` of `M`. -/
noncomputable def compositionMultiplicity (R M S : Type*) [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]
    (s : CompositionSeries (Submodule R M)) : ℕ :=
  (Finset.univ.filter fun i : Fin s.length =>
    Nonempty ((s (Fin.succ i) ⧸ (s (Fin.castSucc i)).comap (s (Fin.succ i)).subtype) ≃ₗ[R] S)).card

/-- By the Jordan–Hölder theorem, `compositionMultiplicity` is independent of the choice of
composition series with given endpoints. -/
@[category API, AMS 16 17]
theorem compositionMultiplicity_eq_of_head_eq_of_last_eq
    (R M S : Type*) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]
    {s₁ s₂ : CompositionSeries (Submodule R M)}
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    compositionMultiplicity R M S s₁ = compositionMultiplicity R M S s₂ := by
  classical
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  unfold compositionMultiplicity
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨f⟩ := hi
    exact ⟨(JordanHolderLattice.Iso.linearEquiv (he i)).symm.trans f⟩
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨f⟩ := hj
    have h := he (e.symm j)
    rw [e.apply_symm_apply] at h
    exact ⟨(JordanHolderLattice.Iso.linearEquiv h).trans f⟩

end CategoryO

/-! ### The Kazhdan–Lusztig Conjecture -/

/-- **Kazhdan–Lusztig Conjecture** (Kazhdan–Lusztig 1979; proved independently by
Beilinson–Bernstein 1981 and Brylinski–Kashiwara 1981):

Let $\mathfrak{g}$ be a finite-dimensional complex semisimple Lie algebra with Cartan subalgebra
$\mathfrak{h}$, root system $\Phi$, base $\Delta$, and Weyl group $W$ viewed as a Coxeter system
generated by the simple reflections of $\Delta$. For any $w', w \in W$, the Verma module
$M(w' \cdot 0)$ admits a Jordan–Hölder composition series as a $U(\mathfrak{g})$-module, and for
every such composition series the multiplicity $[M(w' \cdot 0) : L(w \cdot 0)]$ of the simple
highest-weight module $L(w \cdot 0)$ equals the Kazhdan–Lusztig polynomial $P_{w', w}(q)$
evaluated at $q = 1$. -/
@[category research solved, AMS 5 17 20]
theorem kazhdan_lusztig_conjecture
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base)
    (M : CoxeterMatrix b.support)
    (cs : CoxeterSystem M (LieAlgebra.IsKilling.rootSystem H).weylGroup)
    (hcs : ∀ α : b.support, cs.simple α = RootPairing.weylGroup.ofIdx _ α.1)
    (w' w : (LieAlgebra.IsKilling.rootSystem H).weylGroup) :
    letI := weylGroup_finite H
    (∃ s : CompositionSeries (Submodule (UniversalEnvelopingAlgebra ℂ L)
        (VermaModule H b (dotAction H b w' 0))), s.head = ⊥ ∧ s.last = ⊤) ∧
    ∀ s : CompositionSeries (Submodule (UniversalEnvelopingAlgebra ℂ L)
        (VermaModule H b (dotAction H b w' 0))),
      s.head = ⊥ → s.last = ⊤ →
      (compositionMultiplicity (UniversalEnvelopingAlgebra ℂ L)
        (VermaModule H b (dotAction H b w' 0))
        (SimpleHighestWeight H b (dotAction H b w 0)) s : ℤ) =
      (klPoly cs w' w).eval 1 := by
  sorry

end KazhdanLusztigConjecture
