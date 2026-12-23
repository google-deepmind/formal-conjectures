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
# The Kawaguchi--Silverman conjecture

Let $X$ be a smooth projective variety over $\overline{\mathbb{Q}}$, and let $f : X \to X$ be a
surjective morphism. Fix an ample divisor $H$ and a logarithmic Weil height $h_H$. The first
dynamical degree is
$$\lambda_1(f) = \lim_{n \to \infty} \deg_H(f^n)^{1/n}.$$
The arithmetic degree of a point $P$ is
$$\alpha_f(P) = \lim_{n \to \infty} h_H^+(f^n(P))^{1/n},$$
where $h_H^+ = \max(1, h_H)$, provided the limit exists. For morphisms the limit exists.

The Kawaguchi--Silverman conjecture asserts that if the forward orbit of $P$ is Zariski dense in
$X$, then $\alpha_f(P) = \lambda_1(f)$. The original 2016 conjecture also asked that the arithmetic
degree exist, be an algebraic integer, and take only finitely many values. Lesieutre and Satriano
disproved the finiteness and algebraicity claims for rational maps. The equality
$\alpha_f(P) = \lambda_1(f)$ for Zariski-dense orbits remains open, including for surjective
morphisms. It is known for polarized endomorphisms, for surfaces, and for several further classes.
Song, Xie and Yang proved it for surjective endomorphisms with $\lambda_1(f) > \lambda_2(f)$.

*References:*
- [KS16] S. Kawaguchi and J. H. Silverman, *On the dynamical and arithmetic degrees of rational
  self-maps of algebraic varieties*, J. Reine Angew. Math. **713** (2016), 21–48.
- [LS21] J. Lesieutre and M. Satriano, *A rational map with infinitely many points of distinct
  arithmetic degrees*, Ergodic Theory Dynam. Systems **41** (2021).
- [SXY25] J. Song, J. Xie and S. Yang, *Arithmetic degrees are cohomological Lyapunov
  multipliers*, 2025. arXiv:2507.17643.
- [Mat26] Y. Matsuzawa, *Recent advances on the Kawaguchi--Silverman conjecture*, Simons
  Symposia, Springer, 2026.
-/

@[expose] public section

open Filter Topology

namespace KawaguchiSilvermanConjecture

/-- The truncated height $h^+ = \max(1, h)$. -/
noncomputable def hPlus (h : ℝ) : ℝ :=
  max 1 h

/-- The arithmetic degree of `P` is `α` when $h^+(f^n(P))^{1/n}$ tends to `α`. -/
def HasArithmeticDegree {X : Type} (h : X → ℝ) (f : X → X) (P : X) (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ => hPlus (h (f^[n] P)) ^ ((1 : ℝ) / n)) atTop (𝓝 α)

/-- The first dynamical degree is `δ` when $\deg(f^n)^{1/n}$ tends to `δ`. -/
def HasDynamicalDegree (degSeq : ℕ → ℝ) (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => degSeq n ^ ((1 : ℝ) / n)) atTop (𝓝 δ)

/-- The forward orbit of `P` is Zariski dense. -/
def HasZariskiDenseOrbit {X : Type} [TopologicalSpace X] (f : X → X) (P : X) : Prop :=
  Dense (Set.range fun n : ℕ => f^[n] P)

/-- Dynamical data of a smooth projective variety over $\overline{\mathbb{Q}}$ with a surjective
self-morphism, an ample Weil height, and a first dynamical degree. -/
structure ProjectiveDynamicalSystem where
  /-- Algebraic points of the variety. -/
  X : Type
  /-- The Zariski topology. -/
  topology : TopologicalSpace X
  /-- An ample logarithmic Weil height. -/
  height : X → ℝ
  /-- A surjective self-morphism. -/
  map : X → X
  /-- The degree sequence $\deg_H(f^n)$. -/
  degreeSeq : ℕ → ℝ
  /-- The first dynamical degree $\lambda_1(f)$. -/
  dynamicalDegree : ℝ
  surjective : Function.Surjective map
  dynamicalDegree_ge_one : 1 ≤ dynamicalDegree
  hasDynamicalDegree : HasDynamicalDegree degreeSeq dynamicalDegree

/-- A constant at least $1$ has $n$-th roots tending to $1$. -/
@[category API, AMS 11 37]
lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log c * ((1 : ℝ) / n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hdiv
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log c * ((1 : ℝ) / n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  refine Tendsto.congr' ?_ hexp
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hc, div_eq_mul_inv]

/-- Truncated heights are at least $1$. -/
@[category test, AMS 11 37]
theorem hPlus_ge_one (h : ℝ) : 1 ≤ hPlus h :=
  le_max_left _ _

/-- The identity map has arithmetic degree $1$ at every point. -/
@[category test, AMS 11 37]
theorem hasArithmeticDegree_id {X : Type} (h : X → ℝ) (P : X) :
    HasArithmeticDegree h id P 1 := by
  have hc : 0 < hPlus (h P) := lt_of_lt_of_le zero_lt_one (hPlus_ge_one _)
  simpa [HasArithmeticDegree, Function.iterate_id] using tendsto_const_rpow_inv hc

/-- A preperiodic point has arithmetic degree $1$. -/
@[category test, AMS 11 37]
theorem hasArithmeticDegree_preperiodic {X : Type} (h : X → ℝ) (f : X → X) (P : X)
    (hfin : (Set.range fun n : ℕ => f^[n] P).Finite) :
    HasArithmeticDegree h f P 1 := by
  let s : Set ℝ := Set.range fun n : ℕ => hPlus (h (f^[n] P))
  have hs : s.Finite := by
    have himage := hfin.image fun Q => hPlus (h Q)
    convert himage
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨f^[n] P, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  let M := sSup s
  have hM : ∀ n : ℕ, hPlus (h (f^[n] P)) ≤ M := fun n =>
    le_csSup hs.bddAbove ⟨n, rfl⟩
  have hM1 : 1 ≤ M := (hPlus_ge_one _).trans (hM 0)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hupper : Tendsto (fun n : ℕ => M ^ ((1 : ℝ) / n)) atTop (𝓝 1) :=
    tendsto_const_rpow_inv hMpos
  have hlower : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 ≤ (1 : ℝ) / n := by positivity
    simpa using Real.rpow_le_rpow (by norm_num) (hPlus_ge_one _) hn0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 ≤ (1 : ℝ) / n := by positivity
    exact Real.rpow_le_rpow (le_trans (by norm_num) (hPlus_ge_one _)) (hM n) hn0

/-- If the height is multiplied by $d \ge 1$ at each step and $h(P) > 0$, the arithmetic degree
is $d$. This is the polarized case of the conjecture. -/
@[category test, AMS 11 37]
theorem hasArithmeticDegree_polarized {X : Type} (h : X → ℝ) (f : X → X) (P : X) {d : ℝ}
    (hd : 1 ≤ d) (hP : 0 < h P) (hf : ∀ x, h (f x) = d * h x) :
    HasArithmeticDegree h f P d := by
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  have hiter : ∀ n : ℕ, h (f^[n] P) = d ^ n * h P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hf, ih, pow_succ]
      ring
  by_cases hsmall : d = 1 ∧ h P < 1
  · have hconst : ∀ n : ℕ, hPlus (h (f^[n] P)) = 1 := by
      intro n
      have : h (f^[n] P) = h P := by simp [hiter n, hsmall.1]
      rw [hPlus, this, max_eq_left hsmall.2.le]
    have hone : HasArithmeticDegree h f P 1 := by
      simp [HasArithmeticDegree, hconst]
    simpa [hsmall.1] using hone
  · have hroot : Tendsto (fun n : ℕ => d * h P ^ ((1 : ℝ) / n)) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_rpow_inv hP)
    have hge : ∀ᶠ n : ℕ in atTop, 1 ≤ d ^ n * h P := by
      rcases eq_or_lt_of_le hd with hd1 | hd1
      · have hP1 : 1 ≤ h P := by
          contrapose! hsmall
          exact ⟨hd1.symm, hsmall⟩
        filter_upwards with n
        simpa [hd1.symm] using hP1
      · exact ((tendsto_pow_atTop_atTop_of_one_lt hd1).atTop_mul_const hP).eventually
          (eventually_ge_atTop 1)
    refine Tendsto.congr' ?_ hroot
    filter_upwards [eventually_ge_atTop 1, hge] with n hn hge'
    have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
    have hplus : hPlus (h (f^[n] P)) = d ^ n * h P := by
      rw [hPlus, hiter, max_eq_right hge']
    rw [hplus, Real.mul_rpow (pow_nonneg hd0 n) hP.le, ← Real.rpow_natCast d n,
      ← Real.rpow_mul hd0, mul_one_div_cancel hnpos, Real.rpow_one]

/-- If $\deg(f^n) = d^n$ with $d \ge 1$, the dynamical degree is $d$. -/
@[category test, AMS 11 37]
theorem hasDynamicalDegree_pow {d : ℝ} (hd : 1 ≤ d) :
    HasDynamicalDegree (fun n : ℕ => d ^ n) d := by
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
  rw [← Real.rpow_natCast d n, ← Real.rpow_mul hd0, mul_one_div_cancel hnpos, Real.rpow_one]

/--
The Kawaguchi--Silverman conjecture. For a smooth projective variety over $\overline{\mathbb{Q}}$
and a surjective self-morphism, every point with Zariski-dense forward orbit has arithmetic
degree equal to the first dynamical degree.
-/
@[category research open, AMS 11 14 37]
theorem kawaguchi_silverman_conjecture (S : ProjectiveDynamicalSystem) (P : S.X)
    (hdense : @HasZariskiDenseOrbit S.X S.topology S.map P) :
    HasArithmeticDegree S.height S.map P S.dynamicalDegree := by
  sorry

end KawaguchiSilvermanConjecture
