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
# Nagata's conjecture on curves

Let $p_1, \dots, p_r$ be very general points of the plane and let $m_1, \dots, m_r$ be positive
integers. **Nagata's conjecture on curves** (1959) asserts that for $r > 9$, every plane curve $C$
passing through each $p_i$ with multiplicity at least $m_i$ satisfies
$$\deg C > \frac{1}{\sqrt{r}} \sum_{i=1}^r m_i.$$

Nagata introduced the conjecture in connection with his counterexample to Hilbert's fourteenth
problem. He proved it when $r$ is a perfect square; the remaining cases are open.

We work in the affine plane $\mathbb{C}^2$, which does not change the problem: a curve in
$\mathbb{P}^2$ and its affine part have the same degree, and multiplicities at points of the
affine plane agree. A plane curve is represented by a nonzero polynomial
$f \in \mathbb{C}[x, y]$, and "$C$ passes through $p$ with multiplicity at least $m$" means
that $f$ lies in the $m$-th power of the maximal ideal of $p$. "Very general" means: outside a
countable union of proper Zariski-closed subsets of the configuration space $(\mathbb{C}^2)^r$
(the exceptional sets may depend on $r$ and on the multiplicities).

*References:*
- M. Nagata, *On the 14-th problem of Hilbert*, Amer. J. Math. 81 (1959), 766–772.
- B. Harbourne, *On Nagata's conjecture*, J. Algebra 236 (2001), 692–702,
  [arXiv:math/9909093](https://arxiv.org/abs/math/9909093).
- [Wikipedia, Nagata's conjecture on curves](https://en.wikipedia.org/wiki/Nagata%27s_conjecture_on_curves)
-/

@[expose] public section

open MvPolynomial

namespace NagataConjectureOnCurves

/-- Ordered configurations of `r` points of the affine plane `ℂ²`. -/
abbrev Config (r : ℕ) := Fin r → Fin 2 → ℂ

/-- The maximal ideal `(x - p₀, y - p₁)` of the point `p` in `ℂ[x, y]`. -/
noncomputable def pointIdeal (p : Fin 2 → ℂ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span (Set.range fun i ↦ X i - C (p i))

/-- `f` vanishes to order at least `m` at `p`, i.e. `f ∈ 𝔪_p ^ m`. -/
def VanishesToOrder (f : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) (m : ℕ) : Prop :=
  f ∈ pointIdeal p ^ m

/-- A Zariski-closed subset of the configuration space `(ℂ²)^r`: the common zero locus of a set of
polynomials in the `2r` coordinates. -/
def IsZariskiClosed {r : ℕ} (S : Set (Config r)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin r × Fin 2) ℂ),
    S = {c | ∀ g ∈ T, eval (fun q : Fin r × Fin 2 ↦ c q.1 q.2) g = 0}

/--
**Nagata's conjecture on curves.** Let `r > 9` and let `m₁, …, m_r` be positive integers. For very
general points `p₁, …, p_r ∈ ℂ²`, every nonzero `f ∈ ℂ[x, y]` vanishing to order at least `mᵢ` at
`pᵢ` for each `i` satisfies `∑ mᵢ < √r · deg f`.
-/
@[category research open, AMS 14]
theorem nagata_conjecture_on_curves (r : ℕ) (hr : 9 < r) (m : Fin r → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ bad : ℕ → Set (Config r),
      (∀ k, IsZariskiClosed (bad k) ∧ bad k ≠ Set.univ) ∧
      (∃ c : Config r, ∀ k, c ∉ bad k) ∧
      ∀ c : Config r, (∀ k, c ∉ bad k) →
        ∀ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 → (∀ i, VanishesToOrder f (c i) (m i)) →
          (∑ i, (m i : ℝ)) < Real.sqrt r * f.totalDegree := by
  sorry

/-! ### Sanity checks -/

/-- Every polynomial vanishes to order at least `0` everywhere. -/
@[category test, AMS 14]
theorem vanishesToOrder_zero (f : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    VanishesToOrder f p 0 := by
  simp [VanishesToOrder]

/-- The coordinate function `x` vanishes to order at least `1` at the origin. -/
@[category test, AMS 14]
theorem vanishesToOrder_X_origin : VanishesToOrder (X 0 : MvPolynomial (Fin 2) ℂ) (fun _ ↦ 0) 1 := by
  unfold VanishesToOrder pointIdeal
  rw [pow_one]
  have : (X 0 : MvPolynomial (Fin 2) ℂ) - C ((fun _ ↦ 0 : Fin 2 → ℂ) 0) = X 0 := by simp
  rw [← this]
  exact Ideal.subset_span ⟨0, rfl⟩

/-- A nonzero constant does not vanish at any point, so it vanishes to order at least `1`
nowhere. -/
@[category test, AMS 14]
theorem not_vanishesToOrder_one (p : Fin 2 → ℂ) :
    ¬ VanishesToOrder (1 : MvPolynomial (Fin 2) ℂ) p 1 := by
  unfold VanishesToOrder pointIdeal
  rw [pow_one]
  intro h
  have hle : pointIdeal p ≤ RingHom.ker (eval p) := by
    rw [pointIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  have := hle h
  simp at this

/-- The whole configuration space is Zariski closed. -/
@[category test, AMS 14]
theorem isZariskiClosed_univ (r : ℕ) : IsZariskiClosed (Set.univ : Set (Config r)) :=
  ⟨∅, by simp⟩

/-- The empty set is Zariski closed. -/
@[category test, AMS 14]
theorem isZariskiClosed_empty (r : ℕ) : IsZariskiClosed (∅ : Set (Config r)) := by
  refine ⟨{1}, ?_⟩
  ext c
  simp

/-- If `f` vanishes to order at least `a` at `p` and `g` to order at least `b`, then `f * g`
vanishes to order at least `a + b` at `p`. -/
@[category API, AMS 14]
lemma VanishesToOrder.mul {f g : MvPolynomial (Fin 2) ℂ} {p : Fin 2 → ℂ} {a b : ℕ}
    (hf : VanishesToOrder f p a) (hg : VanishesToOrder g p b) :
    VanishesToOrder (f * g) p (a + b) := by
  unfold VanishesToOrder at *
  rw [pow_add]
  exact Ideal.mul_mem_mul hf hg

/-- The coordinate function `x` vanishes to order at least `k` at the origin, for every `k`:
`(x)^k ∈ 𝔪_0 ^ k`. -/
@[category test, AMS 14]
theorem vanishesToOrder_X_pow_origin (k : ℕ) :
    VanishesToOrder ((X 0 : MvPolynomial (Fin 2) ℂ) ^ k) (fun _ ↦ 0) k := by
  induction k with
  | zero => exact vanishesToOrder_zero _ _
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul vanishesToOrder_X_origin

/-- The polynomial `x ^ k` has total degree `k`. -/
@[category test, AMS 14]
theorem totalDegree_X_pow (k : ℕ) : ((X 0 : MvPolynomial (Fin 2) ℂ) ^ k).totalDegree = k := by
  exact MvPolynomial.totalDegree_X_pow 0 k

end NagataConjectureOnCurves
