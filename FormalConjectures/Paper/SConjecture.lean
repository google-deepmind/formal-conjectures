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
# The Latała–Oleszkiewicz S-Conjecture

Let $\gamma_n$ denote the standard $n$-dimensional Gaussian probability measure on $\mathbb{R}^n$.
For a closed, centrally symmetric, convex set $K \subseteq \mathbb{R}^n$ and a symmetric slab
(strip) $S = \{x \in \mathbb{R}^n : |x_1| \le a\}$ of equal Gaussian measure
$\gamma_n(K) = \gamma_n(S)$, the **S-conjecture** asserts that dilatations of $K$ have at least
as much Gaussian measure as dilatations of the strip $S$:
$$\gamma_n(t K) \ge \gamma_n(t S) \qquad \text{for all } t \ge 1,$$
and equivalently $\gamma_n(t K) \le \gamma_n(t S)$ for all $0 < t \le 1$.

The conjecture was formulated by Kwapień and Sawa and studied systematically by Latała and
Oleszkiewicz [LO99], who proved it for Euclidean balls and established the related Gaussian correlation inequality
for a symmetric strip and any symmetric convex set. The general $n$-dimensional conjecture
remains open.

*References:*
- [LO99] R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. **27** (1999), no. 4, 1922–1938.
  [doi:10.1214/aop/1022874821](https://doi.org/10.1214/aop/1022874821)
- [LO05] R. Latała and K. Oleszkiewicz, *Small ball probability estimates in terms of width*,
  Studia Math. **169** (2005), no. 3, 305–314.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace SConjecture

/-- The standard $n$-dimensional Gaussian probability measure $\gamma_n$ on $\mathbb{R}^n$. -/
noncomputable def stdGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- The symmetric slab (strip) $\{x \in \mathbb{R}^n : |x_0| \le a\}$ of half-width $a$. -/
def symmStrip (n : ℕ) (hn : 0 < n) (a : ℝ) : Set (Fin n → ℝ) :=
  {x | |x ⟨0, hn⟩| ≤ a}

/--
**Latała–Oleszkiewicz S-Conjecture (dilatation form)** [LO99]:
Let $K \subseteq \mathbb{R}^n$ ($n \ge 1$) be a nonempty, closed, centrally symmetric, convex set,
and let $S = \{x \in \mathbb{R}^n : |x_0| \le a\}$ ($a \ge 0$) be a symmetric strip with
$\gamma_n(K) = \gamma_n(S)$. Then for every $t \ge 1$,
$$\gamma_n(t K) \ge \gamma_n(t S).$$
-/
@[category research open, AMS 28 52 60]
theorem s_conjecture (n : ℕ) (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (a : ℝ) (ha : 0 ≤ a)
    (heq : stdGaussian n K = stdGaussian n (symmStrip n hn a))
    (t : ℝ) (ht : 1 ≤ t) :
    stdGaussian n (t • symmStrip n hn a) ≤ stdGaussian n (t • K) := by
  sorry

/--
**Latała–Oleszkiewicz S-Conjecture (contraction form)** [LO99]:
Under the same hypotheses, for every $0 < t \le 1$,
$$\gamma_n(t K) \le \gamma_n(t S).$$
-/
@[category research open, AMS 28 52 60]
theorem s_conjecture.variants.contraction (n : ℕ) (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (a : ℝ) (ha : 0 ≤ a)
    (heq : stdGaussian n K = stdGaussian n (symmStrip n hn a))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    stdGaussian n (t • K) ≤ stdGaussian n (t • symmStrip n hn a) := by
  sorry

/-- The standard $n$-dimensional Gaussian measure of a symmetric strip of half-width $a$ equals
the $1$-dimensional standard Gaussian measure of $[-a, a]$. -/
@[category API, AMS 28 60]
theorem stdGaussian_symmStrip (n : ℕ) (hn : 0 < n) (a : ℝ) :
    stdGaussian n (symmStrip n hn a) = gaussianReal 0 1 (Set.Icc (-a) a) := by
  have hset : symmStrip n hn a =
      Set.univ.pi (fun i : Fin n => if i = ⟨0, hn⟩ then Set.Icc (-a) a else Set.univ) := by
    ext x
    simp only [symmStrip, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hx i
      split_ifs with hi
      · subst hi
        exact abs_le.mp hx
      · trivial
    · intro hx
      have h0 := hx ⟨0, hn⟩
      simp only [↓reduceIte] at h0
      exact abs_le.mpr h0
  rw [hset, stdGaussian, Measure.pi_pi]
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Scaling a symmetric strip of half-width $a$ by $t > 0$ yields the symmetric strip of
half-width $t a$. -/
@[category API, AMS 28 52]
theorem smul_symmStrip (n : ℕ) (hn : 0 < n) (a t : ℝ) (ht : 0 < t) :
    t • symmStrip n hn a = symmStrip n hn (t * a) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [symmStrip, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hy ht.le
  · intro hx
    refine ⟨t⁻¹ • x, ?_, by simp [ht.ne']⟩
    simp only [symmStrip, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * |x ⟨0, hn⟩| ≤ t⁻¹ * (t * a) :=
          mul_le_mul_of_nonneg_left hx (inv_pos.mpr ht).le
      _ = a := by field_simp [ht.ne']

/-- Sanity check: at $t = 1$, the S-conjecture holds with equality. -/
@[category test, AMS 28 52 60]
theorem s_conjecture_t_one (n : ℕ) (hn : 0 < n) (K : Set (Fin n → ℝ)) (a : ℝ)
    (heq : stdGaussian n K = stdGaussian n (symmStrip n hn a)) :
    stdGaussian n ((1 : ℝ) • symmStrip n hn a) ≤ stdGaussian n ((1 : ℝ) • K) := by
  simp [heq]

/-- Sanity check: when $K$ is itself a symmetric strip, the S-conjecture holds with equality. -/
@[category test, AMS 28 52 60]
theorem s_conjecture_strip (n : ℕ) (hn : 0 < n) (a t : ℝ) :
    stdGaussian n (t • symmStrip n hn a) ≤ stdGaussian n (t • symmStrip n hn a) :=
  le_rfl

/-- Sanity check: if $K$ is convex and contains $0$, then $t \mapsto \gamma_n(t K)$ is monotone
non-decreasing for $0 < s \le t$. -/
@[category test, AMS 28 52 60]
theorem stdGaussian_smul_mono (n : ℕ) (K : Set (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ K)
    (hK_conv : Convex ℝ K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    stdGaussian n (s • K) ≤ stdGaussian n (t • K) := by
  apply measure_mono
  rintro x ⟨y, hy, rfl⟩
  have ht : 0 < t := hs.trans_le hst
  refine ⟨(s / t) • y, ?_, ?_⟩
  · have h1 : 0 ≤ s / t := div_nonneg hs.le ht.le
    have h2 : s / t ≤ 1 := (div_le_one ht).mpr hst
    have hcomb := hK_conv h0 hy (sub_nonneg.mpr h2) h1 (by ring)
    simpa using hcomb
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ s ht.ne']

end SConjecture
