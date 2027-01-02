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
# Connes' embedding problem

In his 1976 paper classifying injective factors, Alain Connes asked whether every type
$\mathrm{II}_1$ factor $M$ acting on a separable Hilbert space embeds (via a trace-preserving
unital $*$-homomorphism) into the tracial ultrapower $R^\omega$ of the hyperfinite type
$\mathrm{II}_1$ factor $R$ with respect to a free ultrafilter $\omega$ on $\mathbb{N}$.

By a theorem of Murray and von Neumann, the hyperfinite (approximately finite-dimensional) type
$\mathrm{II}_1$ factor $R$ on a separable Hilbert space is unique up to $*$-isomorphism. Moreover,
for a separable type $\mathrm{II}_1$ factor $M$ with its unique faithful normal tracial state
$\tau$, embeddability into $R^\omega$ is independent of the choice of free ultrafilter $\omega$ and
is equivalent to the existence of finite-dimensional matricial microstates: every finite tuple of
self-adjoint contractions in $M$ has its $*$-moments approximated arbitrarily closely by the
normalized traces of a tuple of self-adjoint matrix contractions in $M_d(\mathbb{C})$.

In January 2020, Ji, Natarajan, Vidick, Wright, and Yuen proved $\mathrm{MIP}^* = \mathrm{RE}$,
refuting Tsirelson's problem and Kirchberg's QWEP conjecture, and thereby resolving Connes'
embedding problem in the **negative**: there exist type $\mathrm{II}_1$ factors on a separable
Hilbert space that do not embed into $R^\omega$.

The failure of Connes' embedding problem directly motivates several closely related **open**
questions about characterizations of the hyperfinite factor $R$ via tracial ultrapower embeddings.
By a theorem of Jung (2007), $R$ has the **Jung property**: every trace-preserving embedding
$R \to R^\omega$ is unitarily conjugate in $R^\omega$ to the diagonal embedding. Atkinson and
Kunnawalkam Elayavalli (2021) and Atkinson, Goldbring, and Kunnawalkam Elayavalli (2022) proved
that $R$ is the unique $R^\omega$-embeddable separable type $\mathrm{II}_1$ factor with the Jung
property, and likewise the unique $R^\omega$-embeddable separable **self-tracially stable** type
$\mathrm{II}_1$ factor. Since non-embeddable type $\mathrm{II}_1$ factors exist, it remains open
whether every separable type $\mathrm{II}_1$ factor with the Jung property—or more generally every
self-tracially stable separable type $\mathrm{II}_1$ factor—must be hyperfinite.

*References:*
- [Wikipedia: Connes embedding problem](https://en.wikipedia.org/wiki/Connes_embedding_problem)
- A. Connes, *Classification of injective factors. Cases $\mathrm{II}_1$, $\mathrm{II}_\infty$,
  $\mathrm{III}_\lambda$, $\lambda \neq 1$*, Ann. of Math. (2) **104** (1976), 73–115.
- Z. Ji, A. Natarajan, T. Vidick, J. Wright, and H. Yuen, *$\mathrm{MIP}^* = \mathrm{RE}$*,
  [arXiv:2001.04383](https://arxiv.org/abs/2001.04383).
- V. Capraro and M. Lupini, *Introduction to Sofic and Hyperlinear Groups and Connes' Embedding
  Conjecture*, Lecture Notes in Math. **2136**, Springer, 2015.
  [arXiv:1309.2034](https://arxiv.org/abs/1309.2034).
- N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*, Jpn. J. Math. **8**
  (2013), 147–183. [arXiv:1212.1700](https://arxiv.org/abs/1212.1700).
- I. Goldbring, *The Connes Embedding Problem: A guided tour*, Bull. Amer. Math. Soc. (N.S.)
  **59** (2022), 503–560. [arXiv:2109.12682](https://arxiv.org/abs/2109.12682).
- K. Jung, *Amenability, tubularity, and embeddings into $\mathcal{R}^\omega$*, Math. Ann.
  **338** (2007), 241–248. [arXiv:math/0506108](https://arxiv.org/abs/math/0506108).
- S. Atkinson and S. Kunnawalkam Elayavalli, *On ultraproduct embeddings and amenability for
  tracial von Neumann algebras*, Int. Math. Res. Not. IMRN (2021), 2882–2918.
  [arXiv:1907.03359](https://arxiv.org/abs/1907.03359).
- S. Atkinson, I. Goldbring, and S. Kunnawalkam Elayavalli, *Factorial relative commutants and the
  generalized Jung property for $\mathrm{II}_1$ factors*, Adv. Math. **396** (2022), 108107.
  [arXiv:2004.02293](https://arxiv.org/abs/2004.02293).
- I. Goldbring, *Non-embeddable $\mathrm{II}_1$ factors resembling the hyperfinite $\mathrm{II}_1$
  factor*, J. Noncommut. Geom. **17** (2023), 233–239.
  [arXiv:2101.10467](https://arxiv.org/abs/2101.10467).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace ConnesEmbeddingProblem

section VonNeumannAlgebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full algebra $B(H)$ of all bounded linear operators on $H$, viewed as a
`VonNeumannAlgebra`. -/
noncomputable def fullAlgebra (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer Set.univ) = Set.univ
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.subset_centralizer_centralizer (Set.mem_univ _)⟩

/-- A concrete von Neumann algebra $M \subseteq B(H)$ is a **factor** if $H$ is nontrivial and
its center $M \cap M'$ consists solely of scalar multiples of the identity operator. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial H ∧ ∀ x, x ∈ M → x ∈ M.commutant → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- A **faithful normal tracial state** on a concrete von Neumann algebra $M \subseteq B(H)$.

By Takesaki (Ch. II, Thm. 2.6) and Kadison–Ringrose (Thm. 7.1.12), a positive linear functional on
a concrete von Neumann algebra $M \subseteq B(H)$ is normal (ultraweakly continuous) if and only
if it is represented as a countable sum of vector functionals
$x \mapsto \sum_{n=0}^\infty \langle \xi_n, x \xi_n \rangle$ with
$\sum_{n=0}^\infty \|\xi_n\|^2 < \infty$. This representation automatically implies positivity
and norm contractivity. -/
structure FaithfulNormalTracialState (M : VonNeumannAlgebra H) where
  /-- The underlying $\mathbb{C}$-linear functional $M \to \mathbb{C}$. -/
  toLinearMap : M.toStarSubalgebra →ₗ[ℂ] ℂ
  /-- Normalization $\tau(1) = 1$. -/
  map_one' : toLinearMap 1 = 1
  /-- Traciality $\tau(xy) = \tau(yx)$. -/
  map_mul_comm' : ∀ x y : M.toStarSubalgebra, toLinearMap (x * y) = toLinearMap (y * x)
  /-- Normality and positivity: $\tau$ is a convergent countable sum of vector functionals. -/
  normal' : ∃ ξ : ℕ → H, Summable (fun n => ‖ξ n‖ ^ 2) ∧
    ∀ x : M.toStarSubalgebra, toLinearMap x = ∑' n, ⟪ξ n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ
  /-- Faithfulness: $\tau(x^* x) = 0 \implies x = 0$. -/
  faithful' : ∀ x : M.toStarSubalgebra, toLinearMap (star x * x) = 0 → x = 0

instance {M : VonNeumannAlgebra H} :
    FunLike (FaithfulNormalTracialState M) M.toStarSubalgebra ℂ where
  coe τ := τ.toLinearMap
  coe_injective τ₁ τ₂ h := by
    cases τ₁; cases τ₂
    congr
    exact DFunLike.coe_injective h

@[category API, AMS 46]
theorem FaithfulNormalTracialState.coe_toLinearMap {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    τ.toLinearMap x = τ x :=
  rfl

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_one {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) : τ 1 = 1 :=
  τ.map_one'

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_zero {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) : τ 0 = 0 :=
  τ.toLinearMap.map_zero

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_add {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x y : M.toStarSubalgebra) :
    τ (x + y) = τ x + τ y :=
  τ.toLinearMap.map_add x y

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_sub {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x y : M.toStarSubalgebra) :
    τ (x - y) = τ x - τ y :=
  τ.toLinearMap.map_sub x y

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_smul {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (c : ℂ) (x : M.toStarSubalgebra) :
    τ (c • x) = c * τ x :=
  τ.toLinearMap.map_smul c x

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_mul_comm {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x y : M.toStarSubalgebra) :
    τ (x * y) = τ (y * x) :=
  τ.map_mul_comm' x y

@[category API, AMS 46]
theorem FaithfulNormalTracialState.faithful {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) {x : M.toStarSubalgebra}
    (hx : τ (star x * x) = 0) : x = 0 :=
  τ.faithful' x hx

omit [CompleteSpace H] in
@[category API, AMS 46]
lemma summable_inner_apply {ξ : ℕ → H} (hξ : Summable (fun n => ‖ξ n‖ ^ 2))
    (T : H →L[ℂ] H) : Summable (fun n => ⟪ξ n, T (ξ n)⟫_ℂ) := by
  refine Summable.of_norm_bounded (hξ.mul_left ‖T‖) fun n => ?_
  calc ‖⟪ξ n, T (ξ n)⟫_ℂ‖
      ≤ ‖ξ n‖ * ‖T (ξ n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ n‖ * (‖T‖ * ‖ξ n‖) := by gcongr; exact T.le_opNorm _
    _ = ‖T‖ * ‖ξ n‖ ^ 2 := by ring

omit [CompleteSpace H] in
@[category API, AMS 46]
lemma summable_norm_apply_sq {ξ : ℕ → H} (hξ : Summable (fun n => ‖ξ n‖ ^ 2))
    (T : H →L[ℂ] H) : Summable (fun n => ‖T (ξ n)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (hξ.mul_left (‖T‖ ^ 2))
  calc ‖T (ξ n)‖ ^ 2 ≤ (‖T‖ * ‖ξ n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    _ = ‖T‖ ^ 2 * ‖ξ n‖ ^ 2 := mul_pow _ _ 2

@[category API, AMS 46]
lemma inner_star_mul_self (T : H →L[ℂ] H) (v : H) :
    ⟪v, (star T * T) v⟫_ℂ = (‖T v‖ ^ 2 : ℝ) := by
  change ⟪v, (ContinuousLinearMap.adjoint T) (T v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

@[category API, AMS 46]
lemma tsum_norm_sq_eq_one_of_normal {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) {ξ : ℕ → H}
    (hτ : ∀ x : M.toStarSubalgebra, τ x = ∑' n, ⟪ξ n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ) :
    ∑' n, ‖ξ n‖ ^ 2 = 1 := by
  have h1 : (1 : ℂ) = ((∑' n, ‖ξ n‖ ^ 2 : ℝ) : ℂ) := by
    have := hτ 1
    rw [τ.map_one] at this
    rw [Complex.ofReal_tsum]
    simpa [inner_self_eq_norm_sq_to_K] using this
  exact_mod_cast h1.symm

@[category API, AMS 46]
theorem FaithfulNormalTracialState.norm_apply_le {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    ‖τ x‖ ≤ ‖(x : H →L[ℂ] H)‖ := by
  obtain ⟨ξ, hξ, hτ⟩ := τ.normal'
  have hτ' : ∀ z : M.toStarSubalgebra, τ z = ∑' n, ⟪ξ n, (z : H →L[ℂ] H) (ξ n)⟫_ℂ := hτ
  rw [hτ' x]
  calc ‖∑' n, ⟪ξ n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ‖
      ≤ ∑' n, ‖⟪ξ n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ‖ :=
        norm_tsum_le_tsum_norm (summable_inner_apply hξ _).norm
    _ ≤ ∑' n, ‖(x : H →L[ℂ] H)‖ * ‖ξ n‖ ^ 2 :=
        Summable.tsum_le_tsum (fun n => by
          calc ‖⟪ξ n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ‖ ≤ ‖ξ n‖ * ‖(x : H →L[ℂ] H) (ξ n)‖ :=
                norm_inner_le_norm _ _
            _ ≤ ‖ξ n‖ * (‖(x : H →L[ℂ] H)‖ * ‖ξ n‖) := by gcongr; exact (x : H →L[ℂ] H).le_opNorm _
            _ = ‖(x : H →L[ℂ] H)‖ * ‖ξ n‖ ^ 2 := by ring)
          (summable_inner_apply hξ _).norm (hξ.mul_left _)
    _ = ‖(x : H →L[ℂ] H)‖ := by rw [tsum_mul_left, tsum_norm_sq_eq_one_of_normal τ hτ', mul_one]

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_star_mul_self_ofReal {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    ∃ r : ℝ, 0 ≤ r ∧ τ (star x * x) = (r : ℂ) := by
  obtain ⟨ξ, _, hτ⟩ := τ.normal'
  refine ⟨∑' n, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2, tsum_nonneg fun _ => sq_nonneg _, ?_⟩
  change τ.toLinearMap (star x * x) = _
  rw [hτ (star x * x), Complex.ofReal_tsum]
  exact tsum_congr fun n => inner_star_mul_self (x : H →L[ℂ] H) (ξ n)

@[category API, AMS 46]
theorem FaithfulNormalTracialState.re_map_star_mul_self_nonneg {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    0 ≤ (τ (star x * x)).re := by
  obtain ⟨r, hr, h⟩ := τ.map_star_mul_self_ofReal x
  simpa [h] using hr

@[category API, AMS 46]
theorem FaithfulNormalTracialState.im_map_star_mul_self {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    (τ (star x * x)).im = 0 := by
  obtain ⟨r, _, h⟩ := τ.map_star_mul_self_ofReal x
  simp [h]

@[category API, AMS 46]
theorem FaithfulNormalTracialState.re_map_star_mul_self_mul_le {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (y x : M.toStarSubalgebra) :
    (τ (star (y * x) * (y * x))).re ≤
      ‖(y : H →L[ℂ] H)‖ ^ 2 * (τ (star x * x)).re := by
  obtain ⟨ξ, hξ, hτ⟩ := τ.normal'
  have hτ' : ∀ z : M.toStarSubalgebra, τ z = ∑' n, ⟪ξ n, (z : H →L[ℂ] H) (ξ n)⟫_ℂ := hτ
  have hre : ∀ z : M.toStarSubalgebra,
      (τ (star z * z)).re = ∑' n, ‖(z : H →L[ℂ] H) (ξ n)‖ ^ 2 := by
    intro z
    have h1 : τ (star z * z) = ((∑' n, ‖(z : H →L[ℂ] H) (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hτ' (star z * z), Complex.ofReal_tsum]
      congr 1; ext n; exact inner_star_mul_self _ _
    simp [h1]
  rw [hre (y * x), hre x, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_)
    (summable_norm_apply_sq hξ _) ((summable_norm_apply_sq hξ _).mul_left _)
  calc ‖((y * x : M.toStarSubalgebra) : H →L[ℂ] H) (ξ n)‖ ^ 2
      = ‖(y : H →L[ℂ] H) ((x : H →L[ℂ] H) (ξ n))‖ ^ 2 := rfl
    _ ≤ (‖(y : H →L[ℂ] H)‖ * ‖(x : H →L[ℂ] H) (ξ n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((y : H →L[ℂ] H).le_opNorm _) 2
    _ = ‖(y : H →L[ℂ] H)‖ ^ 2 * ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2 := mul_pow _ _ 2

@[category API, AMS 46]
theorem FaithfulNormalTracialState.re_map_star_mul_self_add_le {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x y : M.toStarSubalgebra) :
    (τ (star (x + y) * (x + y))).re ≤
      2 * ((τ (star x * x)).re + (τ (star y * y)).re) := by
  have h1 : star (x + y) * (x + y) + star (x - y) * (x - y) =
      (2 : ℂ) • (star x * x + star y * y) := by
    simp only [star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul, two_smul]
    abel
  have h2 := congrArg (fun z => (τ z).re) h1
  simp only [τ.map_add, τ.map_smul, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at h2
  have h3 := τ.re_map_star_mul_self_nonneg (x - y)
  linarith

@[category API, AMS 46]
theorem FaithfulNormalTracialState.map_star {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    τ (star x) = star (τ x) := by
  obtain ⟨ξ, _, hτ⟩ := τ.normal'
  change τ.toLinearMap (star x) = star (τ.toLinearMap x)
  rw [hτ (star x), hτ x, Complex.star_def, RCLike.conj_tsum]
  exact tsum_congr fun n => by
    change ⟪ξ n, (ContinuousLinearMap.adjoint (x : H →L[ℂ] H)) (ξ n)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

@[category API, AMS 46]
theorem FaithfulNormalTracialState.norm_apply_sq_le {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (x : M.toStarSubalgebra) :
    ‖τ x‖ ^ 2 ≤ (τ (star x * x)).re := by
  set c := τ x
  have h0 := τ.re_map_star_mul_self_nonneg (x - c • 1)
  have hexp : star (x - c • 1) * (x - c • 1) =
      star x * x - c • star x - star c • x + (star c * c) • 1 := by
    simp only [star_sub, star_smul, star_one, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_sub, smul_smul, mul_comm c (star c)]
    abel
  change 0 ≤ (τ.toLinearMap (star (x - c • 1) * (x - c • 1))).re at h0
  rw [hexp, τ.toLinearMap.map_add, τ.toLinearMap.map_sub, τ.toLinearMap.map_sub,
    τ.toLinearMap.map_smul, τ.toLinearMap.map_smul, τ.toLinearMap.map_smul, τ.map_one'] at h0
  have hs : τ.toLinearMap (star x) = star c := τ.map_star x
  have hnorm : star c * c = (‖c‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsimp : τ.toLinearMap (star x * x) - c • star c - star c • c + (star c * c) • (1 : ℂ) =
      τ.toLinearMap (star x * x) - (‖c‖ ^ 2 : ℝ) := by
    simp only [smul_eq_mul, mul_one]; rw [mul_comm c (star c), hnorm]; ring
  rw [hs, show τ.toLinearMap x = c from rfl, hsimp, Complex.sub_re, Complex.ofReal_re] at h0
  exact sub_nonneg.mp h0

/-- A concrete von Neumann algebra $M \subseteq B(H)$ is a **type $\mathrm{II}_1$ factor** if it
is an infinite-dimensional factor admitting a faithful normal tracial state.

By the Murray–von Neumann classification of factors, a factor admits a tracial state if and only
if it is finite (properly infinite factors contain two isometries with orthogonal ranges, which
precludes any tracial state), and a finite factor is either of type $\mathrm{I}_n$
(finite-dimensional) or of type $\mathrm{II}_1$ (infinite-dimensional, with a unique tracial state
that is automatically faithful and normal). -/
def IsTypeII1Factor (M : VonNeumannAlgebra H) : Prop :=
  IsFactor M ∧ ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧
    Nonempty (FaithfulNormalTracialState M)

/-- A concrete von Neumann algebra $M \subseteq B(H)$ is **hyperfinite** (approximately
finite-dimensional) if it is generated as a von Neumann algebra (i.e., equals the double
commutant) by an increasing sequence of finite-dimensional unital $*$-subalgebras of $B(H)$.

By Murray and von Neumann (1943), all hyperfinite type $\mathrm{II}_1$ factors acting on separable
Hilbert spaces are $*$-isomorphic to the unique hyperfinite $\mathrm{II}_1$ factor $R$. -/
def IsHyperfinite (M : VonNeumannAlgebra H) : Prop :=
  ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H),
    Monotone A ∧
    (∀ n, FiniteDimensional ℂ (A n)) ∧
    Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) = (M : Set (H →L[ℂ] H))

/-- Every finite-dimensional von Neumann algebra is hyperfinite. -/
@[category API, AMS 46]
theorem IsHyperfinite.of_finiteDimensional {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M.toStarSubalgebra] : IsHyperfinite M := by
  refine ⟨fun _ => M.toStarSubalgebra, monotone_const, fun _ => inferInstance, ?_⟩
  rw [Set.iUnion_const, VonNeumannAlgebra.coe_toStarSubalgebra, M.centralizer_centralizer]

end VonNeumannAlgebras

section TracialUltrapower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unital $*$-algebra $\ell^\infty(\mathbb{N}, M)$ of uniformly norm-bounded sequences in a
von Neumann algebra $M \subseteq B(H)$. -/
def BoundedSeq (M : VonNeumannAlgebra H) : StarSubalgebra ℂ (ℕ → M.toStarSubalgebra) where
  carrier := { x | ∃ C : ℝ, ∀ n, ‖(x n : H →L[ℂ] H)‖ ≤ C }
  mul_mem' {x y} hx hy := by
    obtain ⟨Cx, hCx⟩ := hx
    obtain ⟨Cy, hCy⟩ := hy
    refine ⟨max Cx 0 * max Cy 0, fun n => ?_⟩
    calc ‖((x n * y n : M.toStarSubalgebra) : H →L[ℂ] H)‖
        ≤ ‖(x n : H →L[ℂ] H)‖ * ‖(y n : H →L[ℂ] H)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max Cx 0 * max Cy 0 := by
          gcongr
          · exact (hCx n).trans (le_max_left _ _)
          · exact (hCy n).trans (le_max_left _ _)
  one_mem' := ⟨‖(1 : H →L[ℂ] H)‖, fun _ => le_rfl⟩
  add_mem' {x y} hx hy := by
    obtain ⟨Cx, hCx⟩ := hx
    obtain ⟨Cy, hCy⟩ := hy
    refine ⟨Cx + Cy, fun n => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hCx n) (hCy n))
  zero_mem' := ⟨0, fun _ => by simp⟩
  algebraMap_mem' c := ⟨‖c • (1 : H →L[ℂ] H)‖, fun _ => le_rfl⟩
  star_mem' {x} hx := by
    obtain ⟨C, hC⟩ := hx
    refine ⟨C, fun n => ?_⟩
    have : ‖(star (x n) : H →L[ℂ] H)‖ = ‖(x n : H →L[ℂ] H)‖ := by
      change ‖ContinuousLinearMap.adjoint (x n : H →L[ℂ] H)‖ = _
      exact ContinuousLinearMap.adjoint.norm_map _
    exact this.le.trans (hC n)

/-- The set of sequences in $\ell^\infty(\mathbb{N}, M)$ whose $L^2$-norm vanishes along the
ultrafilter $\omega$: $I_\omega = \{ x \in \ell^\infty(\mathbb{N}, M) \mid
\lim_{n \to \omega} \tau(x_n^* x_n) = 0 \}$. -/
def tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : Set (BoundedSeq M) :=
  { x | Tendsto (fun n => τ (star (x.1 n) * x.1 n)) (ω : Filter ℕ) (𝓝 0) }

@[category API, AMS 46]
lemma tracialNullSet_iff_re {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (x : BoundedSeq M) :
    x ∈ tracialNullSet τ ω ↔
      Tendsto (fun n => (τ (star (x.1 n) * x.1 n)).re) (ω : Filter ℕ) (𝓝 0) := by
  change Tendsto (fun n => τ (star (x.1 n) * x.1 n)) (ω : Filter ℕ) (𝓝 0) ↔ _
  constructor
  · intro h
    have hc := Complex.continuous_re.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, Complex.zero_re] using hc
  · intro h
    have hEq : (fun n => τ (star (x.1 n) * x.1 n)) =
        fun n => ((τ (star (x.1 n) * x.1 n)).re : ℂ) := by
      ext n
      apply Complex.ext
      · simp
      · simp [τ.im_map_star_mul_self]
    rw [hEq]
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, Complex.ofReal_zero] using hc

@[category API, AMS 46]
lemma zero_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : (0 : BoundedSeq M) ∈ tracialNullSet τ ω := by
  change Tendsto (fun _ => τ (star 0 * 0)) (ω : Filter ℕ) (𝓝 0)
  rw [star_zero, mul_zero, τ.map_zero]
  exact tendsto_const_nhds

@[category API, AMS 46]
lemma neg_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) {x : BoundedSeq M} (hx : x ∈ tracialNullSet τ ω) :
    -x ∈ tracialNullSet τ ω := by
  change Tendsto (fun n => τ (star (-x.1 n) * (-x.1 n))) (ω : Filter ℕ) (𝓝 0)
  have hEq : (fun n => τ (star (-x.1 n) * (-x.1 n))) =
      fun n => τ (star (x.1 n) * x.1 n) := by
    ext n
    rw [star_neg, neg_mul, mul_neg, neg_neg]
  rw [hEq]
  exact hx

@[category API, AMS 46]
lemma star_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) {x : BoundedSeq M} (hx : x ∈ tracialNullSet τ ω) :
    star x ∈ tracialNullSet τ ω := by
  change Tendsto (fun n => τ (star (star (x.1 n)) * star (x.1 n))) (ω : Filter ℕ) (𝓝 0)
  have hEq : (fun n => τ (star (star (x.1 n)) * star (x.1 n))) =
      fun n => τ (star (x.1 n) * x.1 n) := by
    ext n
    rw [star_star, τ.map_mul_comm]
  rw [hEq]
  exact hx

@[category API, AMS 46]
lemma add_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) {x y : BoundedSeq M}
    (hx : x ∈ tracialNullSet τ ω) (hy : y ∈ tracialNullSet τ ω) :
    x + y ∈ tracialNullSet τ ω := by
  rw [tracialNullSet_iff_re] at hx hy ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hx.add hy).const_mul 2)
    (fun n => τ.re_map_star_mul_self_nonneg _)
    (fun n => τ.re_map_star_mul_self_add_le _ _)

@[category API, AMS 46]
lemma smul_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (c : ℂ) {x : BoundedSeq M} (hx : x ∈ tracialNullSet τ ω) :
    c • x ∈ tracialNullSet τ ω := by
  change Tendsto (fun n => τ (star (c • x.1 n) * (c • x.1 n))) (ω : Filter ℕ) (𝓝 0)
  have hEq : (fun n => τ (star (c • x.1 n) * (c • x.1 n))) =
      fun n => (star c * c) * τ (star (x.1 n) * x.1 n) := by
    ext n
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, τ.map_smul]
  rw [hEq]
  have hc := hx.const_mul (star c * c)
  simpa only [mul_zero] using hc

@[category API, AMS 46]
lemma mul_left_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (y : BoundedSeq M) {x : BoundedSeq M} (hx : x ∈ tracialNullSet τ ω) :
    y * x ∈ tracialNullSet τ ω := by
  rw [tracialNullSet_iff_re] at hx ⊢
  obtain ⟨C, hC⟩ := y.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hx.const_mul ((max C 0) ^ 2))
    (fun n => τ.re_map_star_mul_self_nonneg _) (fun n => ?_)
  refine (τ.re_map_star_mul_self_mul_le (y.1 n) (x.1 n)).trans ?_
  gcongr
  · exact τ.re_map_star_mul_self_nonneg _
  · exact (hC n).trans (le_max_left _ _)

@[category API, AMS 46]
lemma mul_right_mem_tracialNullSet {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) {x : BoundedSeq M} (y : BoundedSeq M) (hx : x ∈ tracialNullSet τ ω) :
    x * y ∈ tracialNullSet τ ω := by
  have h := star_mem_tracialNullSet τ ω (mul_left_mem_tracialNullSet τ ω (star y)
    (star_mem_tracialNullSet τ ω hx))
  rwa [star_mul, star_star, star_star] at h

/-- The ring congruence on $\ell^\infty(\mathbb{N}, M)$ associated with the tracial null ideal
$I_\omega$. -/
def tracialRingCon {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : RingCon (BoundedSeq M) where
  r x y := x - y ∈ tracialNullSet τ ω
  iseqv :=
    { refl := fun x => by simpa using zero_mem_tracialNullSet τ ω
      symm := fun h => by
        have := neg_mem_tracialNullSet τ ω h
        rwa [neg_sub] at this
      trans := fun {x y z} hxy hyz => by
        have h := add_mem_tracialNullSet τ ω hxy hyz
        rwa [sub_add_sub_cancel] at h }
  add' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    have h := add_mem_tracialNullSet τ ω h₁ h₂
    convert h using 1
    abel
  mul' {x₁ y₁ x₂ y₂} h₁ h₂ := by
    have h := add_mem_tracialNullSet τ ω
      (mul_right_mem_tracialNullSet τ ω x₂ h₁)
      (mul_left_mem_tracialNullSet τ ω y₁ h₂)
    convert h using 1
    simp only [sub_mul, mul_sub]
    abel

/-- The **tracial ultrapower** $M^\omega = \ell^\infty(\mathbb{N}, M) / I_\omega$ of a concrete
von Neumann algebra $M$ equipped with a faithful normal tracial state $\tau$ along an ultrafilter
$\omega$ on $\mathbb{N}$. -/
abbrev TracialUltrapower (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : Type _ :=
  (tracialRingCon τ ω).Quotient

/-- The canonical quotient ring homomorphism $\ell^\infty(\mathbb{N}, M) \to M^\omega$. -/
noncomputable def ultrapowerMk {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : BoundedSeq M →+* TracialUltrapower M τ ω :=
  (tracialRingCon τ ω).mk'

@[category API, AMS 46]
lemma ultrapowerMk_surjective {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : Function.Surjective (ultrapowerMk τ ω) :=
  Quot.mk_surjective

@[category API, AMS 46]
lemma ultrapowerMk_eq_iff {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a b : BoundedSeq M) :
    ultrapowerMk τ ω a = ultrapowerMk τ ω b ↔ a - b ∈ tracialNullSet τ ω :=
  (tracialRingCon τ ω).eq

@[category API, AMS 46]
lemma ultrapowerMk_add {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a b : BoundedSeq M) :
    ultrapowerMk τ ω (a + b) = ultrapowerMk τ ω a + ultrapowerMk τ ω b :=
  rfl

@[category API, AMS 46]
lemma ultrapowerMk_mul {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a b : BoundedSeq M) :
    ultrapowerMk τ ω (a * b) = ultrapowerMk τ ω a * ultrapowerMk τ ω b :=
  rfl

@[category API, AMS 46]
lemma ultrapowerMk_zero {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : ultrapowerMk τ ω 0 = 0 :=
  rfl

@[category API, AMS 46]
lemma ultrapowerMk_one {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : ultrapowerMk τ ω 1 = 1 :=
  rfl

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : SMul ℂ (TracialUltrapower M τ ω) where
  smul c x := Quotient.liftOn x (fun a => ultrapowerMk τ ω (c • a)) fun a b hab => by
    rw [ultrapowerMk_eq_iff, ← smul_sub]
    exact smul_mem_tracialNullSet τ ω c hab

@[category API, AMS 46]
lemma ultrapowerMk_smul {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (c : ℂ) (a : BoundedSeq M) :
    c • ultrapowerMk τ ω a = ultrapowerMk τ ω (c • a) :=
  rfl

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : Module ℂ (TracialUltrapower M τ ω) where
  one_smul x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (one_smul ℂ a)
  mul_smul c₁ c₂ x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (mul_smul c₁ c₂ a)
  smul_zero c :=
    congrArg (ultrapowerMk τ ω) (smul_zero c)
  smul_add c x y := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
    exact congrArg (ultrapowerMk τ ω) (smul_add c a b)
  add_smul c₁ c₂ x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (add_smul c₁ c₂ a)
  zero_smul x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (zero_smul ℂ a)

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : Algebra ℂ (TracialUltrapower M τ ω) :=
  Algebra.ofModule
    (fun c x y => by
      obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
      obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
      exact congrArg (ultrapowerMk τ ω) (smul_mul_assoc c a b))
    (fun c x y => by
      obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
      obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
      exact congrArg (ultrapowerMk τ ω) (mul_smul_comm c a b))

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : Star (TracialUltrapower M τ ω) where
  star x := Quotient.liftOn x (fun a => ultrapowerMk τ ω (star a)) fun a b hab => by
    rw [ultrapowerMk_eq_iff]
    have hsub : star a - star b = star (a - b) :=
      Subtype.ext (funext fun n => (star_sub (a.1 n) (b.1 n)).symm)
    rw [hsub]
    exact star_mem_tracialNullSet τ ω hab

@[category API, AMS 46]
lemma ultrapowerMk_star {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a : BoundedSeq M) :
    star (ultrapowerMk τ ω a) = ultrapowerMk τ ω (star a) :=
  rfl

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : StarRing (TracialUltrapower M τ ω) where
  star_involutive x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (star_star a)
  star_mul x y := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
    exact congrArg (ultrapowerMk τ ω) (star_mul a b)
  star_add x y := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
    exact congrArg (ultrapowerMk τ ω) (star_add a b)

noncomputable instance {M : VonNeumannAlgebra H} {τ : FaithfulNormalTracialState M}
    {ω : Ultrafilter ℕ} : StarModule ℂ (TracialUltrapower M τ ω) where
  star_smul c x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    exact congrArg (ultrapowerMk τ ω) (star_smul c a)

/-- For every uniformly bounded sequence $x \in \ell^\infty(\mathbb{N}, M)$, the complex sequence
$n \mapsto \tau(x_n)$ converges along any ultrafilter $\omega$ on $\mathbb{N}$. -/
@[category API, AMS 46]
lemma tendsto_trace_limUnder {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (x : BoundedSeq M) :
    Tendsto (fun n => τ (x.1 n)) (ω : Filter ℕ)
      (𝓝 (limUnder (ω : Filter ℕ) (fun n => τ (x.1 n)))) := by
  obtain ⟨C, hC⟩ := x.2
  have hmem : Metric.closedBall (0 : ℂ) (max C 0) ∈ (ω.map (fun n => τ (x.1 n)) : Filter ℂ) := by
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    refine Filter.mem_of_superset Filter.univ_mem fun n _ => ?_
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (τ.norm_apply_le _).trans ((hC n).trans (le_max_left _ _))
  obtain ⟨L, _, hL⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _)
    (ω.map (fun n => τ (x.1 n))) (Filter.le_principal_iff.mpr hmem)
  have ht : Tendsto (fun n => τ (x.1 n)) (ω : Filter ℕ) (𝓝 L) := hL
  rwa [ht.limUnder_eq]

/-- The underlying function of the induced tracial state on $M^\omega$. -/
noncomputable def ultrapowerTraceFun {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (x : TracialUltrapower M τ ω) : ℂ :=
  Quotient.liftOn x (fun a => limUnder (ω : Filter ℕ) (fun n => τ (a.1 n))) fun a b hab => by
    have hab' : a - b ∈ tracialNullSet τ ω := hab
    have hha := tendsto_trace_limUnder τ ω a
    have hhb := tendsto_trace_limUnder τ ω b
    have hsub : Tendsto (fun n => τ (a.1 n) - τ (b.1 n)) (ω : Filter ℕ) (𝓝 0) := by
      have hre : Tendsto (fun n => (τ (star (a.1 n - b.1 n) * (a.1 n - b.1 n))).re)
          (ω : Filter ℕ) (𝓝 0) := (tracialNullSet_iff_re τ ω (a - b)).mp hab'
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun n => ‖τ (a.1 n - b.1 n)‖ ^ 2) (ω : Filter ℕ) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hre
          (fun _ => sq_nonneg _) (fun n => τ.norm_apply_sq_le _)
      have hsqrt : Tendsto (fun n => Real.sqrt (‖τ (a.1 n - b.1 n)‖ ^ 2)) (ω : Filter ℕ)
          (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      simpa [Real.sqrt_sq (norm_nonneg _), τ.map_sub] using hsqrt
    have hdiff : Tendsto (fun n => τ (a.1 n) - τ (b.1 n)) (ω : Filter ℕ)
        (𝓝 (limUnder (ω : Filter ℕ) (fun n => τ (a.1 n)) -
          limUnder (ω : Filter ℕ) (fun n => τ (b.1 n)))) :=
      hha.sub hhb
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hsub)

@[category API, AMS 46]
lemma ultrapowerTraceFun_mk {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a : BoundedSeq M) :
    ultrapowerTraceFun τ ω (ultrapowerMk τ ω a) = limUnder (ω : Filter ℕ) (fun n => τ (a.1 n)) :=
  rfl

/-- The induced tracial state $\tau_\omega([x]) = \lim_{n \to \omega} \tau(x_n)$ on the tracial
ultrapower $M^\omega$. -/
noncomputable def ultrapowerTrace {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : TracialUltrapower M τ ω →ₗ[ℂ] ℂ where
  toFun := ultrapowerTraceFun τ ω
  map_add' x y := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
    rw [← ultrapowerMk_add τ ω a b, ultrapowerTraceFun_mk, ultrapowerTraceFun_mk,
      ultrapowerTraceFun_mk]
    have h := (tendsto_trace_limUnder τ ω a).add (tendsto_trace_limUnder τ ω b)
    have hEq : (fun n => τ ((a + b).1 n)) = fun n => τ (a.1 n) + τ (b.1 n) := by
      ext n; exact τ.map_add (a.1 n) (b.1 n)
    rw [hEq]
    exact h.limUnder_eq
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
    rw [ultrapowerMk_smul τ ω c a, ultrapowerTraceFun_mk, ultrapowerTraceFun_mk, RingHom.id_apply,
      smul_eq_mul]
    have h := (tendsto_trace_limUnder τ ω a).const_mul c
    have hEq : (fun n => τ ((c • a).1 n)) = fun n => c * τ (a.1 n) := by
      ext n; exact τ.map_smul c (a.1 n)
    rw [hEq]
    exact h.limUnder_eq

@[category API, AMS 46]
theorem ultrapowerTrace_mk {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (a : BoundedSeq M) :
    ultrapowerTrace τ ω (ultrapowerMk τ ω a) = limUnder (ω : Filter ℕ) (fun n => τ (a.1 n)) :=
  rfl

@[category API, AMS 46]
theorem ultrapowerTrace_one {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : ultrapowerTrace τ ω 1 = 1 := by
  rw [← ultrapowerMk_one τ ω, ultrapowerTrace_mk]
  have h : (fun n : ℕ => τ ((1 : BoundedSeq M).1 n)) = fun _ => (1 : ℂ) := by
    ext _; exact τ.map_one
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

@[category API, AMS 46]
theorem ultrapowerTrace_mul_comm {M : VonNeumannAlgebra H} (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (x y : TracialUltrapower M τ ω) :
    ultrapowerTrace τ ω (x * y) = ultrapowerTrace τ ω (y * x) := by
  obtain ⟨a, rfl⟩ := ultrapowerMk_surjective τ ω x
  obtain ⟨b, rfl⟩ := ultrapowerMk_surjective τ ω y
  rw [← ultrapowerMk_mul τ ω a b, ← ultrapowerMk_mul τ ω b a, ultrapowerTrace_mk,
    ultrapowerTrace_mk]
  have h : (fun n => τ ((a * b).1 n)) = fun n => τ ((b * a).1 n) := by
    ext n; exact τ.map_mul_comm (a.1 n) (b.1 n)
  rw [h]

/-- A von Neumann algebra $(M, \tau_M)$ **embeds trace-preservingly** into the tracial ultrapower
$(R^\omega, \tau_\omega)$ if there exists a unital $*$-algebra homomorphism
$\varphi : M \to R^\omega$ with $\tau_\omega(\varphi(x)) = \tau_M(x)$ for all $x \in M$.

Any such homomorphism is automatically injective (by faithfulness of $\tau_M$), contractive, and
normal (since it is $\|\cdot\|_2$-isometric). -/
def EmbedsIntoUltrapower
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M : VonNeumannAlgebra H₁) (τM : FaithfulNormalTracialState M)
    (R : VonNeumannAlgebra H₂) (τR : FaithfulNormalTracialState R)
    (ω : Ultrafilter ℕ) : Prop :=
  ∃ φ : M.toStarSubalgebra →⋆ₐ[ℂ] TracialUltrapower R τR ω,
    ∀ x : M.toStarSubalgebra, ultrapowerTrace τR ω (φ x) = τM x

/-- Any trace-preserving unital $*$-homomorphism into a tracial ultrapower is injective. -/
@[category API, AMS 46]
theorem injective_of_ultrapowerTrace_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {τM : FaithfulNormalTracialState M}
    {R : VonNeumannAlgebra H₂} {τR : FaithfulNormalTracialState R}
    {ω : Ultrafilter ℕ}
    (φ : M.toStarSubalgebra →⋆ₐ[ℂ] TracialUltrapower R τR ω)
    (hφ : ∀ x, ultrapowerTrace τR ω (φ x) = τM x) :
    Function.Injective φ := by
  intro x y hxy
  have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h0 : τM (star (x - y) * (x - y)) = 0 := by
    rw [← hφ, map_mul, map_star, hsub, mul_zero, map_zero]
  exact sub_eq_zero.mp (τM.faithful h0)

/-- The constant sequence in $\ell^\infty(\mathbb{N}, M)$ at $x \in M$. -/
def constBoundedSeq {M : VonNeumannAlgebra H} (x : M.toStarSubalgebra) : BoundedSeq M :=
  ⟨fun _ => x, ⟨‖(x : H →L[ℂ] H)‖, fun _ => le_rfl⟩⟩

/-- The canonical diagonal (constant sequence) unital $*$-homomorphism $M \to M^\omega$. -/
noncomputable def diagEmbedding (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : M.toStarSubalgebra →⋆ₐ[ℂ] TracialUltrapower M τ ω where
  toFun x := ultrapowerMk τ ω (constBoundedSeq x)
  map_one' := ultrapowerMk_one τ ω
  map_mul' x y := ultrapowerMk_mul τ ω (constBoundedSeq x) (constBoundedSeq y)
  map_zero' := ultrapowerMk_zero τ ω
  map_add' x y := ultrapowerMk_add τ ω (constBoundedSeq x) (constBoundedSeq y)
  commutes' c := by
    show ultrapowerMk τ ω (constBoundedSeq (algebraMap ℂ M.toStarSubalgebra c)) =
      algebraMap ℂ (TracialUltrapower M τ ω) c
    rw [Algebra.algebraMap_eq_smul_one (A := TracialUltrapower M τ ω),
      ← ultrapowerMk_one τ ω, ultrapowerMk_smul]
    congr 1
  map_star' _ := by
    rw [ultrapowerMk_star]
    rfl

/-- The diagonal embedding $M \to M^\omega$ preserves the trace. -/
@[category API, AMS 46]
theorem ultrapowerTrace_diagEmbedding (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) (x : M.toStarSubalgebra) :
    ultrapowerTrace τ ω (diagEmbedding M τ ω x) = τ x := by
  change ultrapowerTrace τ ω (ultrapowerMk τ ω (constBoundedSeq x)) = τ x
  rw [ultrapowerTrace_mk]
  change limUnder (ω : Filter ℕ) (fun _ => τ x) = τ x
  exact tendsto_const_nhds.limUnder_eq

/-- Every tracial von Neumann algebra $(M, \tau)$ embeds into its own tracial ultrapower $M^\omega$
via the diagonal (constant sequence) embedding. -/
@[category API, AMS 46]
theorem embedsIntoUltrapower_self (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : EmbedsIntoUltrapower M τ M τ ω :=
  ⟨diagEmbedding M τ ω, ultrapowerTrace_diagEmbedding M τ ω⟩

/-- A tracial von Neumann algebra $(M, \tau)$ has the **Jung property** (with respect to an
ultrafilter $\omega$ on $\mathbb{N}$) if every trace-preserving unital $*$-homomorphism
$\varphi : M \to M^\omega$ is unitarily conjugate in $M^\omega$ to the canonical diagonal
embedding `diagEmbedding M τ ω`.

By Jung (2007), the hyperfinite type $\mathrm{II}_1$ factor $R$ has the Jung property, and by
Atkinson–Kunnawalkam Elayavalli (2021) (see also Atkinson–Goldbring–Kunnawalkam Elayavalli,
*Adv. Math.* **396** (2022), Theorem 3.1.3), $R$ is the unique $R^\omega$-embeddable separable
type $\mathrm{II}_1$ factor with this property. -/
def HasJungProperty (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : Prop :=
  ∀ φ : M.toStarSubalgebra →⋆ₐ[ℂ] TracialUltrapower M τ ω,
    (∀ x, ultrapowerTrace τ ω (φ x) = τ x) →
    ∃ u : TracialUltrapower M τ ω,
      star u * u = 1 ∧ u * star u = 1 ∧
      ∀ x, φ x = u * diagEmbedding M τ ω x * star u

/-- A tracial von Neumann algebra $(M, \tau)$ is **self-tracially stable** (with respect to an
ultrafilter $\omega$ on $\mathbb{N}$) if every trace-preserving unital $*$-homomorphism
$\varphi : M \to M^\omega$ lifts to a sequence of trace-preserving unital $*$-endomorphisms
$\pi_n : M \to M$ such that $\varphi(x) = [(\pi_n(x))_n]_\omega$ for all $x \in M$.

Every type $\mathrm{II}_1$ factor with the Jung property is self-tracially stable (Proposition
3.3.14 of [arXiv:2004.02293](https://arxiv.org/abs/2004.02293)), and $R$ is the unique
$R^\omega$-embeddable separable self-tracially stable type $\mathrm{II}_1$ factor (Theorem 2.4 of
[arXiv:1907.03359](https://arxiv.org/abs/1907.03359)). -/
def IsSelfTraciallyStable (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M)
    (ω : Ultrafilter ℕ) : Prop :=
  ∀ φ : M.toStarSubalgebra →⋆ₐ[ℂ] TracialUltrapower M τ ω,
    (∀ x, ultrapowerTrace τ ω (φ x) = τ x) →
    ∃ π : ℕ → (M.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra),
      (∀ n x, τ (π n x) = τ x) ∧
      ∀ x : M.toStarSubalgebra,
        ∃ hx : (fun n => π n x) ∈ BoundedSeq M,
          φ x = ultrapowerMk τ ω ⟨fun n => π n x, hx⟩

end TracialUltrapower

section MatricialMicrostates

open scoped Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized tracial state $\operatorname{tr}_d(A) = \frac{1}{d}\operatorname{Tr}(A)$ on
$d \times d$ complex matrices. -/
noncomputable def normalizedTrace (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (d : ℂ)⁻¹ * A.trace

/-- A tracial von Neumann algebra $(M, \tau)$ has **finite-dimensional matricial microstates** if
every finite tuple of self-adjoint contractions $x_1, \dots, x_m \in M$ has all its noncommutative
moments up to degree $D$ approximated within $\varepsilon$ by the normalized traces of a tuple of
self-adjoint matrix contractions $A_1, \dots, A_m \in M_d(\mathbb{C})$ (with respect to the $L^2$
operator norm).

For a separable tracial von Neumann algebra $(M, \tau)$, this property is equivalent to admitting a
trace-preserving embedding into $R^\omega$ for some (equivalently, every) free ultrafilter $\omega$
on $\mathbb{N}$. -/
def HasMatricialMicrostates (M : VonNeumannAlgebra H) (τ : FaithfulNormalTracialState M) : Prop :=
  ∀ (m D : ℕ) (x : Fin m → M.toStarSubalgebra),
    (∀ i, IsSelfAdjoint (x i)) →
    (∀ i, ‖(x i : H →L[ℂ] H)‖ ≤ 1) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (d : ℕ) (_ : 0 < d) (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
        (∀ i, IsSelfAdjoint (A i)) ∧
        (∀ i, ‖A i‖ ≤ 1) ∧
        ∀ w : List (Fin m), w.length ≤ D →
          ‖τ (w.map x).prod - normalizedTrace d (w.map A).prod‖ < ε

end MatricialMicrostates

section Conjecture

/-- The **Connes embedding statement**: for every hyperfinite type $\mathrm{II}_1$ factor $R$ on
a separable Hilbert space, every free (non-principal) ultrafilter $\omega$ on $\mathbb{N}$, and
every type $\mathrm{II}_1$ factor $M$ on a separable Hilbert space (equipped with their unique
faithful normal tracial states), $M$ embeds trace-preservingly into $R^\omega$. -/
def ConnesEmbeddingProperty : Prop :=
  ∀ (H_R : Type) [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
    [TopologicalSpace.SeparableSpace H_R] (R : VonNeumannAlgebra H_R),
    IsTypeII1Factor R → IsHyperfinite R →
    ∀ (τR : FaithfulNormalTracialState R) (ω : Ultrafilter ℕ),
      (ω : Filter ℕ) ≤ cofinite →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H),
        IsTypeII1Factor M →
        ∀ (τM : FaithfulNormalTracialState M),
          EmbedsIntoUltrapower M τM R τR ω

/--
**Connes' embedding problem (1976) — disproved.**

Does every type $\mathrm{II}_1$ factor on a separable Hilbert space embed (via a trace-preserving
unital $*$-homomorphism) into the tracial ultrapower $R^\omega$ of the hyperfinite type
$\mathrm{II}_1$ factor $R$ along a free ultrafilter $\omega$ on $\mathbb{N}$?

This was resolved in the **negative** by Ji, Natarajan, Vidick, Wright, and Yuen (2020) via
$\mathrm{MIP}^* = \mathrm{RE}$ ([arXiv:2001.04383](https://arxiv.org/abs/2001.04383)).
-/
@[category research solved, question, AMS 46 81]
theorem connes_embedding_problem : ¬ ConnesEmbeddingProperty := by
  sorry

/--
**Connes' embedding problem (matricial microstate formulation) — disproved.**

Does every type $\mathrm{II}_1$ factor on a separable Hilbert space admit finite-dimensional
matricial microstates approximating all noncommutative $*$-moments of every finite tuple of
self-adjoint contractions?

Equivalent to `connes_embedding_problem` (see [arXiv:1309.2034](https://arxiv.org/abs/1309.2034)
and [arXiv:1212.1700](https://arxiv.org/abs/1212.1700)) and likewise resolved in the **negative**
via $\mathrm{MIP}^* = \mathrm{RE}$ ([arXiv:2001.04383](https://arxiv.org/abs/2001.04383)).
-/
@[category research solved, question, AMS 46 81]
theorem connes_embedding_problem.variants.matricial_microstates :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H),
      IsTypeII1Factor M →
      ∀ (τM : FaithfulNormalTracialState M), HasMatricialMicrostates M τM := by
  sorry

/--
**Uniqueness of the hyperfinite $\mathrm{II}_1$ factor among Jung factors (open).**

Is every type $\mathrm{II}_1$ factor $M$ on a separable Hilbert space with the Jung property
(every trace-preserving embedding $M \to M^\omega$ is unitarily conjugate to the diagonal
embedding) necessarily hyperfinite?

By Atkinson–Kunnawalkam Elayavalli ([arXiv:1907.03359](https://arxiv.org/abs/1907.03359)) and
Atkinson–Goldbring–Kunnawalkam Elayavalli (Theorem 3.1.3 of
[arXiv:2004.02293](https://arxiv.org/abs/2004.02293)), the hyperfinite factor $R$ is the unique
$R^\omega$-embeddable separable type $\mathrm{II}_1$ factor with the Jung property. Following the
negative solution of Connes' embedding problem, this question is equivalent to Question 3.3.12 of
[arXiv:2004.02293](https://arxiv.org/abs/2004.02293) (does there exist a non-embeddable separable
type $\mathrm{II}_1$ factor with the Jung property?); see also
[arXiv:2101.10467](https://arxiv.org/abs/2101.10467).
-/
@[category research open, question, AMS 46]
theorem jung_property_implies_isHyperfinite :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H)
      (τM : FaithfulNormalTracialState M),
      IsTypeII1Factor M →
      (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite → HasJungProperty M τM ω) →
      IsHyperfinite M := by
  sorry

/--
**Uniqueness of the hyperfinite $\mathrm{II}_1$ factor among self-tracially stable factors
(open).**

Is every self-tracially stable type $\mathrm{II}_1$ factor $M$ on a separable Hilbert space
necessarily hyperfinite?

By Theorem 2.4 of Atkinson–Kunnawalkam Elayavalli
([arXiv:1907.03359](https://arxiv.org/abs/1907.03359)), $R$ is the unique $R^\omega$-embeddable
separable self-tracially stable type $\mathrm{II}_1$ factor. Following the negative solution of
Connes' embedding problem, this asks whether any non-embeddable self-tracially stable separable
type $\mathrm{II}_1$ factor exists; see Section 3.3 of
[arXiv:2004.02293](https://arxiv.org/abs/2004.02293) and
[arXiv:2101.10467](https://arxiv.org/abs/2101.10467).
-/
@[category research open, question, AMS 46]
theorem selfTraciallyStable_implies_isHyperfinite :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H)
      (τM : FaithfulNormalTracialState M),
      IsTypeII1Factor M →
      (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite → IsSelfTraciallyStable M τM ω) →
      IsHyperfinite M := by
  sorry

end Conjecture

section Tests

/-- There exists a free (non-principal) ultrafilter on $\mathbb{N}$, namely
`Filter.hyperfilter ℕ`. -/
@[category test, AMS 46]
theorem exists_free_ultrafilter : ∃ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ cofinite :=
  ⟨hyperfilter ℕ, hyperfilter_le_cofinite⟩

/-- The one-dimensional algebra $B(\mathbb{C}) \cong \mathbb{C}$ is a factor. -/
@[category test, AMS 46]
theorem fullAlgebra_complex_isFactor : IsFactor (fullAlgebra ℂ) := by
  refine ⟨inferInstance, fun x _ _ => ⟨x 1, ?_⟩⟩
  ext
  simp

/-- The one-dimensional algebra $B(\mathbb{C})$ is hyperfinite. -/
@[category test, AMS 46]
theorem fullAlgebra_complex_isHyperfinite : IsHyperfinite (fullAlgebra ℂ) := by
  have : FiniteDimensional ℂ (fullAlgebra ℂ).toStarSubalgebra :=
    Submodule.finiteDimensional_of_le (le_top : (fullAlgebra ℂ).toStarSubalgebra.toSubmodule ≤ ⊤)
  exact IsHyperfinite.of_finiteDimensional

/-- The one-dimensional algebra $B(\mathbb{C})$ is finite-dimensional, hence not a type
$\mathrm{II}_1$ factor. -/
@[category test, AMS 46]
theorem fullAlgebra_complex_not_isTypeII1Factor : ¬ IsTypeII1Factor (fullAlgebra ℂ) := by
  have : FiniteDimensional ℂ (fullAlgebra ℂ).toStarSubalgebra :=
    Submodule.finiteDimensional_of_le (le_top : (fullAlgebra ℂ).toStarSubalgebra.toSubmodule ≤ ⊤)
  exact fun h => h.2.1 this

/-- The normalized trace on $B(\mathbb{C}^n) \cong M_n(\mathbb{C})$ ($n \ge 1$) is a faithful
normal tracial state. -/
noncomputable def fullAlgebraEuclideanTrace (n : ℕ) (hn : 0 < n) :
    FaithfulNormalTracialState (fullAlgebra (EuclideanSpace ℂ (Fin n))) where
  toLinearMap :=
    ((n : ℂ)⁻¹ • (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap).comp
      (fullAlgebra (EuclideanSpace ℂ (Fin n))).toStarSubalgebra.toSubalgebra.val.toLinearMap
  map_one' := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Matrix.trace_one, inv_mul_cancel₀ hn0]
  map_mul_comm' S T := by
    change (n : ℂ)⁻¹ * ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (S.1 * T.1)).trace =
      (n : ℂ)⁻¹ * ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (T.1 * S.1)).trace
    simp only [map_mul]; rw [Matrix.trace_mul_comm]
  normal' := by
    let b := EuclideanSpace.basisFun (Fin n) ℂ
    let ξ : ℕ → EuclideanSpace ℂ (Fin n) := fun k =>
      if h : k < n then ((Real.sqrt (n : ℝ)⁻¹ : ℝ) : ℂ) • b ⟨k, h⟩ else 0
    refine ⟨ξ, summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
      simp [ξ, Finset.mem_range.not.mp hk], fun T => ?_⟩
    rw [tsum_eq_sum (s := Finset.range n) fun k hk => by simp [ξ, Finset.mem_range.not.mp hk],
      Finset.sum_range]
    have hterm : ∀ i : Fin n, ⟪ξ i, T.1 (ξ i)⟫_ℂ = (n : ℂ)⁻¹ * ⟪b i, T.1 (b i)⟫_ℂ := fun i => by
      simp only [ξ, Fin.is_lt, ↓reduceDIte, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.ofReal_inv,
        Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n)), Complex.ofReal_natCast]
    simp_rw [hterm, ← Finset.mul_sum]
    set A := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T.1
    change (n : ℂ)⁻¹ * ∑ i : Fin n, A i i = _; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hTA : T.1 = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A :=
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply T.1).symm
    rw [hTA]; simp [b, EuclideanSpace.basisFun_apply, Matrix.mulVec_single, PiLp.inner_apply]
  faithful' T hT := by
    let e := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm; set A := e T.1
    have h1 : (n : ℂ)⁻¹ * (Aᴴ * A).trace = 0 := by
      have hm : e (star T.1 * T.1) = e (star T.1) * e T.1 := e.map_mul' (star T.1) T.1
      have hs : e (star T.1) = star (e T.1) := e.map_star' T.1
      change (n : ℂ)⁻¹ * (e (star T.1 * T.1)).trace = 0 at hT; rwa [hm, hs] at hT
    have hre : ∑ i : Fin n, ∑ j : Fin n, ‖A j i‖ ^ 2 = 0 := by
      have h2 := congrArg Complex.re
        ((mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')))
      simpa only [Matrix.trace, Matrix.diag, Complex.zero_re, Complex.re_sum, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re] using h2
    have hA : A = 0 := by
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        sq_nonneg _).mp hre i (Finset.mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        sq_nonneg _).mp hi j (Finset.mem_univ _)))
    exact Subtype.ext (e.injective (by simpa [A] using hA))

/-- For every $n \ge 1$, the full matrix algebra $B(\mathbb{C}^n) \cong M_n(\mathbb{C})$ has
finite-dimensional matricial microstates (witnessed immediately in dimension $d = n$). -/
@[category test, AMS 46]
theorem fullAlgebra_euclidean_hasMatricialMicrostates (n : ℕ) (hn : 0 < n) :
    HasMatricialMicrostates (fullAlgebra (EuclideanSpace ℂ (Fin n)))
      (fullAlgebraEuclideanTrace n hn) := by
  intro m D x hsa hnorm ε hε
  let e := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm
  have hmul : ∀ X Y, e (X * Y) = e X * e Y := fun X Y => e.map_mul' X Y
  have hstar : ∀ X, e (star X) = star (e X) := fun X => e.map_star' X
  have hone : e 1 = 1 := e.toAlgEquiv.map_one
  let A : Fin m → Matrix (Fin n) (Fin n) ℂ := fun i => e (x i).1
  refine ⟨n, hn, A, fun i => ?_, fun i => ?_, fun w _ => ?_⟩
  · change star (e (x i).1) = e (x i).1
    rw [← hstar]
    exact congrArg e (congrArg Subtype.val (hsa i))
  · open scoped Matrix.Norms.L2Operator in
    rw [Matrix.cstar_norm_def]
    simpa [A, e] using hnorm i
  · have hprod : ∀ l : List (Fin m), e ((l.map x).prod).1 = (l.map A).prod := by
      intro l
      induction l with
      | nil => exact hone
      | cons i ws ih =>
        simp only [List.map_cons, List.prod_cons]
        change e ((x i).1 * ((ws.map x).prod).1) = e (x i).1 * (ws.map A).prod
        rw [hmul, ih]
    have hval : (fullAlgebraEuclideanTrace n hn) (w.map x).prod =
        normalizedTrace n (e ((w.map x).prod).1) := by
      rw [← FaithfulNormalTracialState.coe_toLinearMap]
      simp only [fullAlgebraEuclideanTrace, LinearMap.comp_apply, LinearMap.smul_apply,
        Matrix.traceLinearMap_apply, AlgEquiv.toLinearMap_apply,
        StarAlgEquiv.coe_toAlgEquiv, smul_eq_mul, normalizedTrace, e]
      rfl
    rw [hval, hprod w, sub_self, norm_zero]
    exact hε

/-- Every unital $*$-homomorphism out of $B(\mathbb{C}) \cong \mathbb{C}$ into its tracial
ultrapower coincides with the diagonal embedding, so $B(\mathbb{C})$ has the Jung property. -/
@[category test, AMS 46]
theorem fullAlgebra_complex_hasJungProperty (τ : FaithfulNormalTracialState (fullAlgebra ℂ))
    (ω : Ultrafilter ℕ) : HasJungProperty (fullAlgebra ℂ) τ ω := by
  intro φ _
  refine ⟨1, by simp, by simp, fun x => ?_⟩
  have hx : x = (x.1 1) • (1 : (fullAlgebra ℂ).toStarSubalgebra) := by
    apply Subtype.ext; ext; simp
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp [map_smul]

/-- The one-dimensional algebra $B(\mathbb{C}) \cong \mathbb{C}$ is self-tracially stable
(witnessed by the constant sequence of identity endomorphisms). -/
@[category test, AMS 46]
theorem fullAlgebra_complex_isSelfTraciallyStable (τ : FaithfulNormalTracialState (fullAlgebra ℂ))
    (ω : Ultrafilter ℕ) : IsSelfTraciallyStable (fullAlgebra ℂ) τ ω := by
  intro φ _
  refine ⟨fun _ => StarAlgHom.id ℂ _, fun _ _ => rfl, fun x => ?_⟩
  refine ⟨⟨‖(x : ℂ →L[ℂ] ℂ)‖, fun _ => le_rfl⟩, ?_⟩
  have hx : x = (x.1 1) • (1 : (fullAlgebra ℂ).toStarSubalgebra) := by
    apply Subtype.ext; ext; simp
  calc φ x = φ ((x.1 1) • 1) := by rw [← hx]
    _ = diagEmbedding (fullAlgebra ℂ) τ ω ((x.1 1) • 1) := by simp [map_smul]
    _ = diagEmbedding (fullAlgebra ℂ) τ ω x := by rw [← hx]
    _ = ultrapowerMk τ ω ⟨fun _ => x, _⟩ := rfl

end Tests

end ConnesEmbeddingProblem
