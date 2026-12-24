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
# Poonen's Conjecture on Rational Periodic Points of Quadratic Polynomials

For $c \in \mathbb{Q}$, consider the quadratic polynomial $f_c(z) = z^2 + c$ acting on
$\mathbb{Q}$. A point $z \in \mathbb{Q}$ is *periodic* of minimal period $N \ge 1$ if
$f_c^{[N]}(z) = z$ and $f_c^{[k]}(z) \ne z$ for all $1 \le k < N$, and *preperiodic* if its
forward orbit $\{f_c^{[n]}(z) : n \in \mathbb{N}\}$ is finite.

**Poonen's Conjecture** [Poo98, Conjecture 1] asserts that for every $c \in \mathbb{Q}$,
$f_c$ has no rational periodic point of minimal period strictly greater than $3$.
Rational periodic points of minimal periods $1$, $2$, and $3$ all occur (for example,
$(c, z) = (0, 0)$, $(-1, 0)$, and $(-29/16, -1/4)$, respectively). Minimal periods $4$ and $5$
were ruled out by Morton [Mor98] and Flynn–Poonen–Schaefer [FPS97], and period $6$ was ruled
out conditionally on the Birch and Swinnerton-Dyer conjecture by Stoll [Sto08]; the general
conjecture remains open.

Poonen [Poo98, Theorem 3 & Corollary 1] also showed that Conjecture 1 implies that for every
$c \in \mathbb{Q}$, $f_c$ has at most $8$ finite rational preperiodic points (i.e., at most $9$
in $\mathbb{P}^1(\mathbb{Q})$ including $\infty$), with equality attained for instance at
$c = -29/16$ and $c = -21/16$.

*References:*
- [Poo98] B. Poonen, *The classification of rational preperiodic points of quadratic
  polynomials over $\mathbb{Q}$: a refined conjecture*, Math. Z. 228 (1998), 11–29.
  <https://doi.org/10.1007/PL00004405>
- [FPS97] E. V. Flynn, B. Poonen, and E. F. Schaefer, *Cycles of quadratic polynomials and
  rational points on a genus-2 curve*, Duke Math. J. 90 (1997), 435–463.
- [Mor98] P. Morton, *Arithmetic properties of periodic points of quadratic maps, II*,
  Acta Arith. 87 (1998), 89–102.
- [Sto08] M. Stoll, *Rational 6-cycles under iteration of quadratic polynomials*,
  LMS J. Comput. Math. 11 (2008), 367–380.
-/

@[expose] public section

namespace PoonenQuadraticPeriodicPoints

/-- The quadratic polynomial map $f_c(z) = z^2 + c$ on $\mathbb{Q}$. -/
def quadMap (c z : ℚ) : ℚ := z ^ 2 + c

/-- A point $z \in \mathbb{Q}$ is *preperiodic* under $f_c$ if its forward orbit
$\{f_c^{[n]}(z) : n \in \mathbb{N}\}$ is finite. -/
def IsPreperiodic (c z : ℚ) : Prop :=
  (Set.range fun n : ℕ => (quadMap c)^[n] z).Finite

/--
**Poonen's Conjecture** [Poo98, Conjecture 1]:
For every $c \in \mathbb{Q}$, the quadratic polynomial $f_c(z) = z^2 + c$ has no rational
periodic point of minimal period strictly greater than $3$.
(Recall that `Function.minimalPeriod` returns `0` for non-periodic points.)
-/
@[category research open, AMS 11 37]
theorem poonen_conjecture (c z : ℚ) :
    Function.minimalPeriod (quadMap c) z ≤ 3 := by
  sorry

/--
**Poonen's Conjecture (Preperiodic Bound)** [Poo98, Corollary 1]:
For every $c \in \mathbb{Q}$, the quadratic polynomial $f_c(z) = z^2 + c$ has at most $8$ finite
rational preperiodic points (equivalently, at most $9$ rational preperiodic points in
$\mathbb{P}^1(\mathbb{Q})$ including $\infty$).
-/
@[category research open, AMS 11 37]
theorem poonen_conjecture.variants.preperiodic_bound (c : ℚ) :
    {z : ℚ | IsPreperiodic c z}.encard ≤ 8 := by
  sorry

/-- Period $1$ occurs: $z = 0$ is a fixed point of $f_0(z) = z^2$. -/
@[category test, AMS 11 37]
theorem minimalPeriod_zero_zero :
    Function.minimalPeriod (quadMap 0) 0 = 1 := by
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
  simp [Function.IsFixedPt, quadMap]

/-- Period $2$ occurs: $0 \mapsto -1 \mapsto 0$ under $f_{-1}(z) = z^2 - 1$. -/
@[category test, AMS 11 37]
theorem minimalPeriod_neg_one_zero :
    Function.minimalPeriod (quadMap (-1)) 0 = 2 := by
  have hper : Function.IsPeriodicPt (quadMap (-1)) 2 0 := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, quadMap]
  have hdvd : Function.minimalPeriod (quadMap (-1)) 0 ∣ 2 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (quadMap (-1)) 0 :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨2, by decide, hper⟩)
  have hne1 : Function.minimalPeriod (quadMap (-1)) 0 ≠ 1 := by
    intro h
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    simp [Function.IsFixedPt, quadMap] at h
  have hle : Function.minimalPeriod (quadMap (-1)) 0 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Period $3$ occurs: $-1/4 \mapsto -7/4 \mapsto 5/4 \mapsto -1/4$ under
$f_{-29/16}(z) = z^2 - 29/16$, showing that the bound $3$ in Poonen's conjecture is sharp. -/
@[category test, AMS 11 37]
theorem minimalPeriod_neg_29_div_16 :
    Function.minimalPeriod (quadMap (-29 / 16)) (-1 / 4) = 3 := by
  have hper : Function.IsPeriodicPt (quadMap (-29 / 16)) 3 (-1 / 4) := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_zero_apply, quadMap]
    norm_num
  have hdvd : Function.minimalPeriod (quadMap (-29 / 16)) (-1 / 4) ∣ 3 := hper.minimalPeriod_dvd
  have hne1 : Function.minimalPeriod (quadMap (-29 / 16)) (-1 / 4) ≠ 1 := by
    intro h
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    simp only [Function.IsFixedPt, quadMap] at h
    norm_num at h
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact absurd h1 hne1
  · exact h3

/-- For $c = 0$, every iterate satisfies $f_0^{[n]}(z) = z^{2^n}$. -/
@[category API, AMS 11 37]
theorem iterate_quadMap_zero (n : ℕ) (z : ℚ) :
    (quadMap 0)^[n] z = z ^ (2 ^ n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, quadMap, add_zero, ← pow_mul, ← pow_succ']

/-- For $c = 0$, every rational periodic point of $f_0(z) = z^2$ is a fixed point
(so its minimal period is at most $1$). -/
@[category test, AMS 11 37]
theorem minimalPeriod_zero_le_one (z : ℚ) :
    Function.minimalPeriod (quadMap 0) z ≤ 1 := by
  by_cases hper : z ∈ Function.periodicPts (quadMap 0)
  · rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hpt⟩
    have hpow : z ^ (2 ^ n) = z := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, iterate_quadMap_zero] using hpt
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have hfix : quadMap 0 z = z := by
      have hz_abs : |z| = 0 ∨ |z| = 1 := by
        have h1 : |z| ^ (2 ^ n) = |z| := by
          rw [← abs_pow, hpow]
        by_cases h0 : |z| = 0
        · exact Or.inl h0
        · right
          have hpos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) (Ne.symm h0)
          have hsub : |z| ^ (2 ^ n - 1) = 1 := by
            have hmul : |z| ^ (2 ^ n - 1) * |z| = 1 * |z| := by
              rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n), h1]
            exact mul_right_cancel₀ h0 hmul
          have hne0 : 2 ^ n - 1 ≠ 0 := by omega
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · exact ne_of_lt (pow_lt_one₀ (le_of_lt hpos) hlt hne0) hsub
          · exact ne_of_gt (one_lt_pow₀ hgt hne0) hsub
      rcases hz_abs with h0 | h1
      · have hz0 : z = 0 := abs_eq_zero.mp h0
        simp [quadMap, hz0]
      · rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h1 with hz1 | hzneg
        · simp [quadMap, hz1]
        · exfalso
          have heven : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
          rw [hzneg, heven.neg_one_pow] at hpow
          norm_num at hpow
    have hmp : Function.minimalPeriod (quadMap 0) z = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · have h0 : Function.minimalPeriod (quadMap 0) z = 0 := by
      by_contra hne
      exact hper (Function.minimalPeriod_pos_iff_mem_periodicPts.mp (Nat.pos_of_ne_zero hne))
    omega

/-- For $c > 1/4$, the quadratic map $f_c(z) = z^2 + c$ strictly increases every point
and hence has no rational periodic points at all. -/
@[category test, AMS 11 37]
theorem minimalPeriod_eq_zero_of_gt_quarter {c : ℚ} (hc : 1 / 4 < c) (z : ℚ) :
    Function.minimalPeriod (quadMap c) z = 0 := by
  have hstep : ∀ x : ℚ, x < quadMap c x := by
    intro x
    have hsq : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
    dsimp only [quadMap]
    nlinarith
  have hiter : ∀ n : ℕ, 0 < n → z < (quadMap c)^[n] z := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hk : k = 0
      · subst hk
        simpa using hstep z
      · exact lt_trans (ih (by omega)) (hstep _)
  by_contra hne
  have hper : z ∈ Function.periodicPts (quadMap c) :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (Nat.pos_of_ne_zero hne)
  rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hpt⟩
  have hlt := hiter n hn
  have heq : (quadMap c)^[n] z = z := hpt
  linarith

end PoonenQuadraticPeriodicPoints
