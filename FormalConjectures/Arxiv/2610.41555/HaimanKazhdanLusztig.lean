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
# Haiman's Conjecture and the Kazhdan–Lusztig Conjecture

To any Coxeter system $(W, S)$ one associates the Iwahori–Hecke algebra $\mathcal{H}(W)$ over
$\mathbb{Z}[q, q^{-1}]$, the Bruhat partial order $\le$ on $W$, the $R$-polynomials
$R_{x, y}(q) \in \mathbb{Z}[q]$, the Kazhdan–Lusztig polynomials $P_{y, w}(q) \in \mathbb{Z}[q]$,
and the rescaled Kazhdan–Lusztig basis elements
$K_w = q^{\ell(w)/2} C'_w = \sum_{x \le w} P_{x, w}(q) T_x \in \mathcal{H}(W)$
(Kazhdan and Lusztig, 1979).

## Haiman's Conjecture (open)

For the symmetric group $S_n$ with Hecke algebra $\mathcal{H}_n = \mathcal{H}(S_n)$, the
monomial characters $\phi^\lambda_q$ ($\lambda \vdash n$) are the $\mathbb{Z}[q, q^{-1}]$-linear
traces on $\mathcal{H}_n$ corresponding under the Frobenius characteristic to the monomial
symmetric functions $m_\lambda$; equivalently, $\phi^\lambda_q$ is uniquely characterized among
traces on $\mathcal{H}_n$ by its values
$\phi^\lambda_q(K_{w_0(\mu)}) = \delta_{\lambda, \mu} \sum_{v \in S_\mu} q^{\ell(v)}$ on the
parabolic Kazhdan–Lusztig sums of Young subgroups $S_\mu \le S_n$.

**Haiman's conjecture** (Haiman 1993, Conjecture 2.1; McNulty `arXiv:2610.41555`, Conjecture 1.1)
asserts that for every partition $\lambda \vdash n$ and every permutation $w \in S_n$, the
Laurent polynomial
$$c_{\lambda, w}(q) = \phi^\lambda_q(K_w) = \sum_{v \le w} P_{v, w}(q) \phi^\lambda_q(T_v)$$
is a polynomial in $q$ with non-negative integer coefficients that are symmetric and unimodal
about $q^{\ell(w)/2}$. At $q = 1$ (Conjecture 1.2 of `arXiv:2610.41555`), this specializes to
$c_{\lambda, w}(1) = \sum_{v \le w} P_{v, w}(1) \phi^\lambda(v) \ge 0$, meaning that every
monomial immanant is a non-negative integer combination of Kazhdan–Lusztig immanants (implying
Stembridge's monomial immanant conjecture on totally non-negative matrices). Haiman verified the
conjecture for $n \le 7$; McNulty (2026) verified it for $n \le 10$ and proved it for all hook
shapes $\lambda = (a, 1^{n-a})$, leaving the general conjecture open.

## Kazhdan–Lusztig Conjecture (solved)

Alongside Haiman's open conjecture, this file formalizes the foundational **Kazhdan–Lusztig
conjecture** built on the same Bruhat order and `klPoly` definitions. Let $\mathfrak{g}$ be a
finite-dimensional complex semisimple Lie algebra with Cartan subalgebra $\mathfrak{h}$, root
system $\Phi$, base $\Delta$, and Weyl group $W$. For $w \in W$, let
$w \cdot 0 = w(\rho) - \rho \in \mathfrak{h}^*$ denote the dot action, $M(w \cdot 0)$ the Verma
module, and $L(w \cdot 0)$ its unique simple quotient in BGG category $\mathcal{O}$. The
Kazhdan–Lusztig conjecture asserts that $[M(w' \cdot 0) : L(w \cdot 0)] = P_{w', w}(1)$ for all
$w', w \in W$, proved independently in 1981 by Beilinson–Bernstein and Brylinski–Kashiwara.

*References:*
- M. Haiman, *Hecke algebra characters and immanant conjectures*,
  J. Amer. Math. Soc. **6** (1993), 569–595 (Conjecture 2.1).
- K. McNulty, *Haiman's conjecture for $n \le 10$: Kazhdan–Lusztig positivity of monomial
  immanants*, [arXiv:2610.41555](https://arxiv.org/abs/2610.41555) (Conjectures 1.1 and 1.2).
- K. McNulty, *A proof of Haiman's conjecture for hook shapes*,
  [arXiv:2612.11330](https://arxiv.org/abs/2612.11330) (Conjecture 1.1).
- D. Kazhdan and G. Lusztig, *Representations of Coxeter groups and Hecke algebras*,
  Invent. Math. **53** (1979), 165–184. https://doi.org/10.1007/BF01390031
- A. Beilinson and J. Bernstein, *Localisation de $\mathfrak{g}$-modules*,
  C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 15–18.
- J.-L. Brylinski and M. Kashiwara, *Kazhdan–Lusztig conjecture and holonomic systems*,
  Invent. Math. **64** (1981), 387–410. https://doi.org/10.1007/BF01389272
- J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category $\mathcal{O}$*,
  Graduate Studies in Mathematics **94**, AMS (2008), Chapter 8.
- [Wikipedia](https://en.wikipedia.org/wiki/Kazhdan%E2%80%93Lusztig_polynomial)
  (*Kazhdan–Lusztig polynomial*).
- Y. Sun, *The Kazhdan–Lusztig Conjecture* (notes). https://yisun.io/notes/klconj.pdf
-/

@[expose] public section

namespace Arxiv.«2610.41555»

open Polynomial LaurentPolynomial

/- ### Bruhat order on a Coxeter system -/

section Bruhat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- One step of the Bruhat graph: `y = x * t` for a reflection `t` with `ℓ(x) < ℓ(y)`. -/
def BruhatCover (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y

/-- The Bruhat partial order on a Coxeter system `cs`, defined as the reflexive-transitive closure
of `BruhatCover cs`. -/
def BruhatLE : W → W → Prop :=
  Relation.ReflTransGen (BruhatCover cs)

/-- The strict Bruhat order on a Coxeter system `cs`. -/
def BruhatLT (x y : W) : Prop :=
  BruhatLE cs x y ∧ x ≠ y

@[category API, AMS 5 20]
theorem bruhatLE_refl (x : W) : BruhatLE cs x x :=
  Relation.ReflTransGen.refl

@[category API, AMS 5 20]
theorem bruhatLE_trans {x y z : W} (hxy : BruhatLE cs x y) (hyz : BruhatLE cs y z) :
    BruhatLE cs x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Bruhat order respects Coxeter length. -/
@[category API, AMS 5 20]
theorem length_le_of_bruhatLE {x y : W} (h : BruhatLE cs x y) :
    cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, _, _, hlt⟩
    exact ih.trans hlt.le

/-- Strict Bruhat order strictly increases Coxeter length. -/
@[category API, AMS 5 20]
theorem length_lt_of_bruhatLT {x y : W} (h : BruhatLT cs x y) :
    cs.length x < cs.length y := by
  rcases h with ⟨hle, hne⟩
  cases hle using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest =>
    rcases hstep with ⟨_, _, _, hlt⟩
    exact lt_of_lt_of_le hlt (length_le_of_bruhatLE cs hrest)

/-- The Bruhat order is antisymmetric. -/
@[category API, AMS 5 20]
theorem bruhatLE_antisymm {x y : W} (hxy : BruhatLE cs x y) (hyx : BruhatLE cs y x) :
    x = y := by
  by_contra hne
  have h1 := length_lt_of_bruhatLT cs ⟨hxy, hne⟩
  have h2 := length_le_of_bruhatLE cs hyx
  omega

/-- The identity element is the minimum element in Bruhat order. -/
@[category API, AMS 5 20]
theorem one_bruhatLE (w : W) : BruhatLE cs 1 w := by
  induction h : cs.length w generalizing w with
  | zero => rw [cs.length_eq_zero_iff.mp h]; exact bruhatLE_refl cs 1
  | succ k ih =>
    have hw : w ≠ 1 := by rintro rfl; simp at h
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
    have hlen := cs.isRightDescent_iff.mp hi
    exact bruhatLE_trans cs (ih (w * cs.simple i) (by omega))
      (Relation.ReflTransGen.single
        ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], by omega⟩)

/-- Every simple reflection strictly covers the identity in Bruhat order. -/
@[category API, AMS 5 20]
theorem bruhatLT_one_simple (i : B) : BruhatLT cs 1 (cs.simple i) :=
  ⟨Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, by simp, by simp⟩,
    fun h => by simpa using congrArg cs.length h⟩

end Bruhat

/- ### Iwahori–Hecke algebra -/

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

/- ### Kazhdan–Lusztig $R$-polynomials, $P$-polynomials, and basis elements -/

section KLPolynomials

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open scoped Classical in
/-- The Kazhdan–Lusztig $R$-polynomial $R_{x, y}(q) \in \mathbb{Z}[q]$ defined recursively on
$\ell(y)$: $R_{y, y} = 1$, $R_{x, y} = 0$ if $x \not\le y$, and for a left descent $s_i$ of $y$,
$R_{x, y} = R_{s_i x, s_i y}$ if $s_i x < x$ and
$R_{x, y} = q R_{s_i x, s_i y} + (q - 1) R_{x, s_i y}$ if $s_i x > x$. -/
noncomputable def rPoly (x y : W) : ℤ[X] :=
  if x = y then 1
  else if hy1 : y = 1 then 0
  else if BruhatLE cs x y then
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
  rw [rPoly]; simp

@[category API, AMS 5 20]
theorem rPoly_of_not_bruhatLE {x y : W} (h : ¬ BruhatLE cs x y) : rPoly cs x y = 0 := by
  have hne : x ≠ y := fun hxy => h (hxy ▸ bruhatLE_refl cs x)
  rw [rPoly]; simp [hne, h]

/-- For every simple reflection $s_i$, $R_{1, s_i}(q) = q - 1$. -/
@[category API, AMS 5 20]
theorem rPoly_one_simple (i : B) : rPoly cs 1 (cs.simple i) = Polynomial.X - 1 := by
  have hlt := bruhatLT_one_simple cs i
  rw [rPoly]; simp only [hlt.2, hlt.2.symm, ↓reduceDIte, hlt.1, ↓reduceIte]
  set j := (cs.exists_leftDescent_of_ne_one hlt.2.symm).choose
  have hj : cs.IsLeftDescent (cs.simple i) j :=
    (cs.exists_leftDescent_of_ne_one hlt.2.symm).choose_spec
  have hmul1 : cs.simple j * cs.simple i = 1 := cs.length_eq_zero_iff.mp <| by
    have h1 := cs.isLeftDescent_iff.mp hj; rw [cs.length_simple] at h1; omega
  have hnotle : ¬ BruhatLE cs (cs.simple j) 1 := fun h => by
    have := length_le_of_bruhatLE cs h; simp at this
  simp [cs.not_isLeftDescent_one j, hmul1, rPoly_of_not_bruhatLE cs hnotle, rPoly_self]

open scoped Classical in
/-- The Kazhdan–Lusztig polynomial $P_{x, w}(q) \in \mathbb{Z}[q]$ for a finite Coxeter system
`cs`, defined recursively on $\ell(w) - \ell(x)$ via the bar-invariance relation
$q^{\ell(w) - \ell(x)} P_{x, w}(q^{-1}) - P_{x, w}(q) = \sum_{x < y \le w} R_{x, y}(q) P_{y, w}(q)$
and the degree bound $\deg P_{x, w} \le (\ell(w) - \ell(x) - 1) / 2$ for $x < w$. -/
noncomputable def klPoly [Finite W] (x w : W) : ℤ[X] :=
  if x = w then 1
  else if BruhatLE cs x w then
    letI := Fintype.ofFinite W
    let F : ℤ[X] :=
      ∑ y ∈ (Finset.univ.filter fun y => BruhatLT cs x y ∧ BruhatLE cs y w).attach,
        rPoly cs x y.1 * klPoly y.1 w
    ∑ k ∈ Finset.range ((cs.length w - cs.length x + 1) / 2),
      Polynomial.monomial k (-(F.coeff k))
  else 0
termination_by cs.length w - cs.length x
decreasing_by
  have hy := (Finset.mem_filter.mp y.2).2
  have h1 := length_lt_of_bruhatLT cs hy.1
  have h2 := length_le_of_bruhatLE cs hy.2
  omega

@[category API, AMS 5 20]
theorem klPoly_self [Finite W] (w : W) : klPoly cs w w = 1 := by
  rw [klPoly]; simp

@[category API, AMS 5 20]
theorem klPoly_of_not_bruhatLE [Finite W] {x w : W} (h : ¬ BruhatLE cs x w) :
    klPoly cs x w = 0 := by
  have hne : x ≠ w := fun hxw => h (hxw ▸ bruhatLE_refl cs x)
  rw [klPoly]; simp [hne, h]

/-- For $x < w$ in Bruhat order, every coefficient of $P_{x, w}(q)$ at degree
$k \ge (\ell(w) - \ell(x)) / 2$ vanishes, i.e. $\deg P_{x, w} \le (\ell(w) - \ell(x) - 1) / 2$. -/
@[category API, AMS 5 20]
theorem klPoly_coeff_eq_zero_of_le [Finite W] {x w : W} (h : BruhatLT cs x w) {k : ℕ}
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
  sorry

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

open scoped Classical in
/-- The standard basis element $T_w \in \mathcal{H}(M)$, defined recursively on $\ell(w)$ by
$T_1 = 1$ and $T_w = T_i T_{s_i w}$ for a left descent $s_i$ of $w$. By Matsumoto's theorem and
the braid relations in $\mathcal{H}(M)$, $T_w = T_{i_1} \cdots T_{i_r}$ for every reduced
expression $w = s_{i_1} \cdots s_{i_r}$. -/
noncomputable def heckeBasis (w : W) : HeckeAlgebra M :=
  if hw : w = 1 then 1
  else
    let i := (cs.exists_leftDescent_of_ne_one hw).choose
    heckeGen M i * heckeBasis (cs.simple i * w)
termination_by cs.length w
decreasing_by exact (cs.exists_leftDescent_of_ne_one hw).choose_spec

@[category API, AMS 5 20]
theorem heckeBasis_one : heckeBasis cs 1 = 1 := by
  rw [heckeBasis]; simp

/-- For every simple reflection $s_i$, $T_{s_i}$ equals the canonical generator `heckeGen M i`. -/
@[category API, AMS 5 20]
theorem heckeBasis_simple (i : B) : heckeBasis cs (cs.simple i) = heckeGen M i := by
  sorry

open scoped Classical in
/-- The rescaled Kazhdan–Lusztig basis element
$K_w = q^{\ell(w)/2} C'_w = \sum_{x \le w} P_{x, w}(q) T_x \in \mathcal{H}(M)$ for a finite
Coxeter system `cs`. (Terms with $x \not\le w$ vanish because `klPoly cs x w = 0`.) -/
noncomputable def klBasis [Finite W] (w : W) : HeckeAlgebra M :=
  letI := Fintype.ofFinite W
  ∑ x : W, Polynomial.toLaurent (klPoly cs x w) • heckeBasis cs x

@[category API, AMS 5 20]
theorem klBasis_one [Finite W] : klBasis cs 1 = 1 := by
  let _ := Fintype.ofFinite W
  unfold klBasis
  rw [Finset.sum_eq_single 1]
  · simp [klPoly_self, heckeBasis_one]
  · intro x _ hx
    have hnotle : ¬ BruhatLE cs x 1 := fun h => by
      have hlen := length_le_of_bruhatLE cs h
      exact hx (cs.length_eq_zero_iff.mp (by simpa using hlen))
    simp [klPoly_of_not_bruhatLE cs hnotle]
  · intro h; exact absurd (Finset.mem_univ 1) h

end KLPolynomials

/- ### Haiman's Conjecture on Kazhdan–Lusztig positivity of monomial characters -/

section HaimanConjecture

/-- Index of the consecutive block of sizes given by `l` containing `k`. -/
def blockIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: rest, k => if k < a then 0 else 1 + blockIndex rest (k - a)

/-- The Young subgroup $S_\mu \le S_n$ preserving the consecutive blocks of `Fin n` whose sizes
are the parts of `μ` sorted in weakly decreasing order. -/
def youngSubgroup {n : ℕ} (μ : Nat.Partition n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n,
    blockIndex (μ.parts.sort (· ≥ ·)) (σ i).1 = blockIndex (μ.parts.sort (· ≥ ·)) i.1}
  mul_mem' := fun {σ τ} hσ hτ i => by rw [Equiv.Perm.mul_apply, hσ (τ i), hτ i]
  one_mem' := fun _ => rfl
  inv_mem' := fun {σ} hσ i => by simpa using (hσ (σ⁻¹ i)).symm

/-- A trace on the Iwahori–Hecke algebra $\mathcal{H}(M)$: a $\mathbb{Z}[q, q^{-1}]$-linear map
$\tau : \mathcal{H}(M) \to \mathbb{Z}[q, q^{-1}]$ satisfying $\tau(a b) = \tau(b a)$ for all
$a, b \in \mathcal{H}(M)$. -/
def IsHeckeTrace {B : Type*} (M : CoxeterMatrix B)
    (τ : HeckeAlgebra M →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) : Prop :=
  ∀ a b : HeckeAlgebra M, τ (a * b) = τ (b * a)

open scoped Classical in
/-- Characterization of the Hecke algebra monomial character $\phi^\lambda_q$ for a partition
$\lambda \vdash n$: it is the unique $\mathbb{Z}[q, q^{-1}]$-linear trace on $\mathcal{H}(S_n)$
whose value on each parabolic Kazhdan–Lusztig sum $K_{w_0(\mu)} = \sum_{v \in S_\mu} T_v$ equals
the Poincaré polynomial $[\mu]_q! = \sum_{v \in S_\mu} q^{\ell(v)}$ when $\mu = \lambda$ and $0$
otherwise. -/
def IsHeckeMonomialCharacter {n : ℕ}
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n)))
    (lam : Nat.Partition n)
    (τ : HeckeAlgebra (CoxeterMatrix.A (n - 1)) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) : Prop :=
  IsHeckeTrace (CoxeterMatrix.A (n - 1)) τ ∧
  ∀ μ : Nat.Partition n,
    τ (∑ v ∈ Finset.univ.filter (· ∈ youngSubgroup μ), heckeBasis cs v) =
      if μ = lam then
        ∑ v ∈ Finset.univ.filter (· ∈ youngSubgroup μ),
          (LaurentPolynomial.T (cs.length v : ℤ) : ℤ[T;T⁻¹])
      else 0

/-- A class function on $S_n$: a function constant on conjugacy classes. -/
def IsClassFunction {n : ℕ} (φ : Equiv.Perm (Fin n) → ℤ) : Prop :=
  ∀ τ σ : Equiv.Perm (Fin n), φ (τ * σ * τ⁻¹) = φ σ

open scoped Classical in
/-- Characterization of the monomial virtual character $\phi^\lambda : S_n \to \mathbb{Z}$ for a
partition $\lambda \vdash n$: it is the unique class function dual to the induced trivial (Young)
characters $\eta^\mu = \operatorname{Ind}_{S_\mu}^{S_n} 1$, equivalently satisfying
$\sum_{\sigma \in S_\mu} \phi^\lambda(\sigma) = |S_\mu| \cdot \delta_{\lambda, \mu}$ for every
partition $\mu \vdash n$. -/
def IsMonomialCharacter {n : ℕ} (lam : Nat.Partition n)
    (φ : Equiv.Perm (Fin n) → ℤ) : Prop :=
  IsClassFunction φ ∧
  ∀ μ : Nat.Partition n,
    ∑ σ ∈ Finset.univ.filter (· ∈ youngSubgroup μ), φ σ =
      if μ = lam then ((Finset.univ.filter (· ∈ youngSubgroup μ)).card : ℤ) else 0

open scoped Classical in
/-- For $n = 2$, the sign character $\operatorname{sgn} : S_2 \to \mathbb{Z}$ is the monomial
character $\phi^{(1, 1)}$ associated to the all-ones partition $(1, 1) \vdash 2$. -/
@[category test, AMS 5 20]
theorem isMonomialCharacter_sign_two :
    IsMonomialCharacter ⟨{1, 1}, by decide, by decide⟩
      (fun σ : Equiv.Perm (Fin 2) => (Equiv.Perm.sign σ : ℤ)) := by
  refine ⟨fun τ σ => congrArg Units.val ?_, fun μ => ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign τ), mul_assoc,
      mul_inv_cancel, mul_one]
  · have hcoe : (μ.parts.sort (· ≥ ·) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
    have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := by rw [← Multiset.sum_coe, hcoe, μ.parts_sum]
    have hpos : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun x hx =>
      μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    match hs : μ.parts.sort (· ≥ ·) with
    | [] => simp [hs] at hsum
    | [a] =>
      simp [hs] at hsum; subst hsum
      have hne : μ ≠ ⟨{1, 1}, by decide, by decide⟩ := fun h => by
        have hp := congrArg Nat.Partition.parts h
        rw [← hcoe, hs] at hp
        exact absurd hp (by decide)
      have hfilt : Finset.univ.filter (· ∈ youngSubgroup μ) = Finset.univ := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i; change blockIndex (μ.parts.sort (· ≥ ·)) (σ i).1 =
          blockIndex (μ.parts.sort (· ≥ ·)) i.1
        rw [hs]; fin_cases i <;> (generalize σ _ = x; fin_cases x <;> simp [blockIndex])
      rw [hfilt]; simp only [hne, ↓reduceIte]
      have hneg : ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) =
          ∑ σ : Equiv.Perm (Fin 2), -(Equiv.Perm.sign σ : ℤ) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap (0 : Fin 2) 1))]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
      rw [Finset.sum_neg_distrib] at hneg
      change ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) = 0
      omega
    | [a, b] =>
      have ha := hpos a (by simp [hs]); have hb := hpos b (by simp [hs])
      simp [hs] at hsum; obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
      have hμ : μ = ⟨{1, 1}, by decide, by decide⟩ := by
        apply Nat.Partition.ext; rw [← hcoe, hs]; rfl
      have hfilt : Finset.univ.filter (· ∈ youngSubgroup μ) = {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ (youngSubgroup μ).one_mem⟩
        ext i
        have hi : blockIndex [1, 1] (σ i).1 = blockIndex [1, 1] i.1 := by simpa [hs] using h i
        generalize σ i = x at hi ⊢
        fin_cases i <;> fin_cases x <;> simp [blockIndex] at hi ⊢
      rw [hfilt]; simp [hμ]
    | a :: b :: c :: rest =>
      have ha := hpos a (by simp [hs]); have hb := hpos b (by simp [hs])
      have hc := hpos c (by simp [hs]); simp [hs] at hsum; omega

/-- **Haiman's Conjecture** (Haiman 1993, Conjecture 2.1; McNulty `arXiv:2610.41555`,
Conjecture 1.1; `arXiv:2612.11330`, Conjecture 1.1):

For every $n \in \mathbb{N}$, every partition $\lambda \vdash n$, and every permutation
$w \in S_n$, the monomial character $\phi^\lambda_q$ of the Iwahori–Hecke algebra
$\mathcal{H}(S_n)$ exists as a $\mathbb{Z}[q, q^{-1}]$-linear trace, and its evaluation
$c_{\lambda, w}(q) = \phi^\lambda_q(K_w) = \sum_{x \le w} P_{x, w}(q) \phi^\lambda_q(T_x)$
at the rescaled Kazhdan–Lusztig basis element $K_w = q^{\ell(w)/2} C'_w$ is a polynomial in $q$
with non-negative integer coefficients that are symmetric and unimodal about $q^{\ell(w)/2}$.

Verified computationally for $n \le 7$ by Haiman (1993) and for $n \le 10$ by McNulty (2026),
and proved for all hook shapes $\lambda = (a, 1^{n-a})$ by McNulty (2026); open in general. -/
@[category research open, AMS 5 20]
theorem haiman_conjecture (n : ℕ)
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n)))
    (hcs : ∀ i : Fin (n - 1),
      cs.simple i = Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
    (lam : Nat.Partition n) (w : Equiv.Perm (Fin n)) :
    (∃ τ : HeckeAlgebra (CoxeterMatrix.A (n - 1)) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      IsHeckeMonomialCharacter cs lam τ) ∧
    ∀ τ : HeckeAlgebra (CoxeterMatrix.A (n - 1)) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      IsHeckeMonomialCharacter cs lam τ →
      let c : ℤ[T;T⁻¹] := τ (klBasis cs w)
      (∀ k : ℤ, k < 0 → c.coeff k = 0) ∧
      (∀ k : ℤ, 0 ≤ c.coeff k) ∧
      (∀ k : ℤ, c.coeff ((cs.length w : ℤ) - k) = c.coeff k) ∧
      (∀ k : ℤ, 2 * (k + 1) ≤ (cs.length w : ℤ) → c.coeff k ≤ c.coeff (k + 1)) := by
  sorry

/-- **Haiman's Conjecture at $q = 1$** (Haiman 1993, Conjecture 2.1 at $q = 1$; McNulty
`arXiv:2610.41555`, Conjecture 1.2):

For every $n \in \mathbb{N}$, every partition $\lambda \vdash n$, and every permutation
$w \in S_n$, the monomial virtual character $\phi^\lambda$ of $S_n$ satisfies
$$c_{\lambda, w} = \sum_{v \le w} P_{v, w}(1) \phi^\lambda(v) \ge 0.$$
Equivalently (by Rhoades–Skandera 2006), every monomial immanant $\operatorname{Imm}_\lambda$ is
a non-negative integer linear combination of Kazhdan–Lusztig immanants, which implies
Stembridge's monomial immanant conjecture on totally non-negative matrices. -/
@[category research open, AMS 5 20]
theorem haiman_conjecture.variants.q_eq_one (n : ℕ)
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) (Equiv.Perm (Fin n)))
    (hcs : ∀ i : Fin (n - 1),
      cs.simple i = Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
    (lam : Nat.Partition n) (w : Equiv.Perm (Fin n)) :
    (∃ φ : Equiv.Perm (Fin n) → ℤ, IsMonomialCharacter lam φ) ∧
    ∀ φ : Equiv.Perm (Fin n) → ℤ, IsMonomialCharacter lam φ →
      0 ≤ ∑ v : Equiv.Perm (Fin n), (klPoly cs v w).eval 1 * φ v := by
  sorry

end HaimanConjecture

/- ### Verma modules, simple quotients, and Jordan–Hölder multiplicity -/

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
    ∑ α ∈ H.root.attach.filter fun α => b.IsPos α,
      (LieAlgebra.IsKilling.rootSystem H).root α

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

/- ### The Kazhdan–Lusztig Conjecture -/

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

end Arxiv.«2610.41555»
