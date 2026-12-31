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
# Erdős Problem 15: Convergence of Series with Primes

*References:*
- [erdosproblems.com/15](https://www.erdosproblems.com/15)
- [Er98] Erdős, Paul, *Some of my new and almost new problems and results in combinatorial
  number theory*. Number theory (Eger, 1996) (1998), 169–180.
- [Ta23] Tao, T., *The convergence of an alternating series of Erdős, assuming the
  Hardy-Littlewood prime tuples conjecture*. arXiv:2308.07205 (2023).
-/

@[expose] public section

namespace Erdos15

open Filter Topology

/--
Is it true that $\sum_{n=1}^\infty(-1)^n\frac{n}{p_n}$ converges,
where $p_n$ is the sequence of primes?

Note: In the problem statement, $p_n$ is the $n$-th prime, indexed such that $p_1=2, p_2=3, \ldots$.
We 0-index here to reflect how Nat.nth works.

Note: convergence here is convergence of the sequence of partial sums, which is what the
problem asks about. `Summable` would be the wrong notion: it is unconditional summability,
equivalent over $\mathbb{R}$ to absolute convergence, and $\sum_n n/p_n$ diverges.
-/
@[category research open, question, AMS 11]
theorem erdos_15 :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

/--
Erdős [Er98] conjectured that
$$\sum_{n=1}^\infty \frac{(-1)^n}{n(p_{n+1}-p_n)}$$
converges. With $n=k+1$, the gap $p_{n+1}-p_n$ is given by `primeGap k`.
-/
@[category research open, AMS 11]
theorem erdos_15.variants.prime_gaps :
    ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) / ((k + 1 : ℝ) * primeGap k)) atTop (𝓝 l) := by
  sorry

/--
Erdős [Er98] also conjectured that for every $c>0$ the series
$$\sum_{n=3}^\infty \frac{(-1)^n}{n(p_{n+1}-p_n)(\log\log n)^c}$$
converges. We start at $n=3$ so that $\log\log n$ is positive.
-/
@[category research open, AMS 11]
theorem erdos_15.variants.weighted_prime_gaps :
    ∀ c > (0 : ℝ), ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 3) / ((k + 3 : ℝ) * primeGap (k + 2) *
        Real.log (Real.log (k + 3)) ^ c)) atTop (𝓝 l) := by
  sorry

-- TODO: Formalize divergence without the factor n and absolute convergence for c > 2.

open Finset

/- ## Reductions from [Ta23]

Tao [Ta23] has proved that this series does converge assuming a strong form of the
Hardy-Littlewood prime tuples conjecture. The statements below are unconditional steps of that
proof, or general forms of them. As in `erdos_15`, the primes are 0-indexed: `k.nth Nat.Prime`
is $p_{k+1}$ and `primeGap k` is $p_{k+2} - p_{k+1}$. The docstrings use the 1-indexed notation
$p_n$. -/

/- ### Equivalence with the gap series -/

/-- The prime gap as a difference of real numbers. -/
@[category API, AMS 11]
private theorem cast_primeGap (k : ℕ) :
    (primeGap k : ℝ) = (k + 1).nth Nat.Prime - k.nth Nat.Prime := by
  rw [primeGap, Nat.cast_sub (Nat.nth_monotone Nat.infinite_setOfPred_prime k.le_succ)]

/--
The pairing identity. Write $a_n = n / p_n$. Summing the identity (2.2) of [Ta23] over
$n \le N$ gives
$$2 \sum_{n \le N} (-1)^n a_n = \sum_{n \le N} (-1)^n \frac{n (p_{n+1} - p_n)}{p_n p_{n+1}}
  - \sum_{n \le N} \frac{(-1)^n}{p_{n+1}} - \frac{1}{2} - (-1)^{N+1} a_{N+1}.$$
-/
@[category API, AMS 11]
private theorem two_mul_sum_eq (N : ℕ) :
    2 * ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime) =
      ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * ((k + 1) * primeGap k) /
          (k.nth Nat.Prime * (k + 1).nth Nat.Prime)
        - ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) / ((k + 1).nth Nat.Prime)
        - 1 / 2 - (-1 : ℝ) ^ (N + 1) * (N + 1) / (N.nth Nat.Prime) := by
  induction N with
  | zero => norm_num [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    have h0 : (N.nth Nat.Prime : ℝ) ≠ 0 := mod_cast (Nat.prime_nth_prime N).ne_zero
    have h1 : ((N + 1).nth Nat.Prime : ℝ) ≠ 0 := mod_cast (Nat.prime_nth_prime (N + 1)).ne_zero
    rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, ih, cast_primeGap N]
    push_cast
    field_simp
    ring

/-- $\pi(p_n) = n$. -/
@[category API, AMS 11]
private theorem primeCounting_nth_prime (N : ℕ) :
    Nat.primeCounting (N.nth Nat.Prime) = N + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N

/-- $p_n \to \infty$. -/
@[category API, AMS 11]
private theorem tendsto_nth_prime_atTop :
    Tendsto (fun N : ℕ => (N.nth Nat.Prime : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- $n / p_n \to 0$, from Chebyshev's upper bound for $\pi$. -/
@[category API, AMS 11]
private theorem tendsto_succ_div_nth_prime :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N.nth Nat.Prime)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ => √(N.nth Nat.Prime : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_nth_prime_atTop
  have h1 : Tendsto (fun N : ℕ => Real.log 4 * (Real.log √(N.nth Nat.Prime : ℝ))⁻¹ +
      (√(N.nth Nat.Prime : ℝ))⁻¹) atTop (𝓝 0) := by
    have a := (Real.tendsto_log_atTop.comp hsqrt).inv_tendsto_atTop
    have b := hsqrt.inv_tendsto_atTop
    simpa using (a.const_mul (Real.log 4)).add b
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
  have hx : (1 : ℝ) < N.nth Nat.Prime := mod_cast (Nat.prime_nth_prime N).one_lt
  have hp0 : (0 : ℝ) < N.nth Nat.Prime := by linarith
  have hs0 : (0 : ℝ) < √(N.nth Nat.Prime : ℝ) := Real.sqrt_pos.mpr hp0
  have hl0 : 0 < Real.log √(N.nth Nat.Prime : ℝ) :=
    Real.log_pos (Real.lt_sqrt_of_sq_lt (by simpa using hx))
  have key := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast, primeCounting_nth_prime] at key
  push_cast at key
  rw [div_le_iff₀ hp0]
  calc (N : ℝ) + 1 ≤ Real.log 4 * N.nth Nat.Prime / Real.log √(N.nth Nat.Prime : ℝ)
        + √(N.nth Nat.Prime : ℝ) := key
    _ = (Real.log 4 * (Real.log √(N.nth Nat.Prime : ℝ))⁻¹ + (√(N.nth Nat.Prime : ℝ))⁻¹)
        * N.nth Nat.Prime := by
      have hsq : √(N.nth Nat.Prime : ℝ) * √(N.nth Nat.Prime : ℝ) = N.nth Nat.Prime :=
        Real.mul_self_sqrt hp0.le
      field_simp
      linear_combination (Real.log √(N.nth Nat.Prime : ℝ)) * hsq

/-- The boundary term of the pairing identity tends to $0$. -/
@[category API, AMS 11]
private theorem tendsto_boundary :
    Tendsto (fun N : ℕ => (-1 : ℝ) ^ (N + 1) * (N + 1) / (N.nth Nat.Prime)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun N => ?_) tendsto_succ_div_nth_prime
  have hp0 : (0 : ℝ) < N.nth Nat.Prime := mod_cast (Nat.prime_nth_prime N).pos
  rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

/-- $\sum_n (-1)^n / p_{n+1}$ converges, by the alternating series test. -/
@[category API, AMS 11]
private theorem tendsto_alternating_inv_nth_prime :
    ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) / ((k + 1).nth Nat.Prime)) atTop (𝓝 L) := by
  have hanti : Antitone fun k : ℕ => 1 / ((k + 1).nth Nat.Prime : ℝ) := fun a b hab =>
    one_div_le_one_div_of_le (mod_cast (Nat.prime_nth_prime (a + 1)).pos)
      (mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.succ_le_succ hab))
  have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1).nth Nat.Prime : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_nth_prime_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨-l, hl.neg.congr fun N => ?_⟩
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

/--
The series of `erdos_15` converges if and only if the series
$$\sum_{n=1}^\infty (-1)^n \frac{n (p_{n+1} - p_n)}{p_n p_{n+1}}$$
converges. This follows from the identity (2.2) of [Ta23], the alternating series test for
$\sum_n (-1)^n / p_{n+1}$, and $n / p_n \to 0$.
-/
@[category research solved, AMS 11]
theorem erdos_15.variants.iff_gap_series :
    (∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)) ↔
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) *
      ((k + 1) * primeGap k) / (k.nth Nat.Prime * (k + 1).nth Nat.Prime)) atTop (𝓝 l) := by
  obtain ⟨L, hL⟩ := tendsto_alternating_inv_nth_prime
  have hB := tendsto_boundary
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨2 * l + L + 1 / 2 + 0, ?_⟩
    refine ((((hl.const_mul 2).add hL).add_const (1 / 2)).add hB).congr fun N => ?_
    rw [two_mul_sum_eq N]
    ring
  · rintro ⟨t, ht⟩
    refine ⟨(t - L - 1 / 2 - 0) / 2, ?_⟩
    refine ((((ht.sub hL).sub_const (1 / 2)).sub hB).div_const 2).congr fun N => ?_
    rw [← two_mul_sum_eq N]
    ring

/- ### Reduction to the parity of the prime counting function -/

/-- $\pi(m) = n$ for $p_n \le m < p_{n+1}$. -/
@[category API, AMS 11]
private theorem primeCounting_eq_of_mem_Ico {k m : ℕ} (h1 : k.nth Nat.Prime ≤ m)
    (h2 : m < (k + 1).nth Nat.Prime) : Nat.primeCounting m = k + 1 := by
  apply le_antisymm
  · calc Nat.primeCounting m = Nat.primeCounting' (m + 1) := rfl
      _ ≤ Nat.primeCounting' ((k + 1).nth Nat.Prime) := Nat.monotone_primeCounting' h2
      _ = k + 1 := Nat.primeCounting'_nth_eq (k + 1)
  · calc k + 1 = Nat.primeCounting (k.nth Nat.Prime) := (primeCounting_nth_prime k).symm
      _ ≤ Nat.primeCounting m := Nat.monotone_primeCounting h1

/--
The block identity. The sign $(-1)^{\pi(m)}$ is constant on each interval
$[p_n, p_{n+1})$, so for every $f$,
$$\sum_{2 \le m < p_{N+1}} (-1)^{\pi(m)} f(\pi(m))
  = \sum_{n \le N} (-1)^n (p_{n+1} - p_n) f(n).$$
For $f = 1$ the left-hand side is the sum $\sum_{2 \le m < x} (-1)^{\pi(m)}$ of the two
reductions below, at $x = p_{N+1}$.
-/
@[category API, AMS 11]
theorem sum_parity_primeCounting (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ico 2 (N.nth Nat.Prime), (-1 : ℝ) ^ m.primeCounting * f m.primeCounting =
      ∑ k ∈ range N, (-1 : ℝ) ^ (k + 1) * primeGap k * f (k + 1) := by
  induction N with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    have h2 : 2 ≤ N.nth Nat.Prime := (Nat.prime_nth_prime N).two_le
    have hlt : N.nth Nat.Prime ≤ (N + 1).nth Nat.Prime :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ N)
    rw [sum_range_succ, ← ih, ← sum_Ico_consecutive _ h2 hlt]
    congr 1
    rw [sum_congr rfl fun m hm => by
      rw [primeCounting_eq_of_mem_Ico (mem_Ico.mp hm).1 (mem_Ico.mp hm).2]]
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, primeGap]
    ring

/--
Let $\varphi \ge 0$ be nonincreasing with $\sum_m \varphi(m) / (m \log m) < \infty$. If
$$\Bigl|\sum_{2 \le m < x} (-1)^{\pi(m)}\Bigr| \le x \varphi(x)$$
for all large $x$, then the series of `erdos_15` converges. This is a general form of the
reduction to the bound (3.1) in [Ta23].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000186"]
theorem erdos_15.variants.of_parity_bound (φ : ℕ → ℝ) (hφ : Antitone φ) (hφ0 : ∀ m, 0 ≤ φ m)
    (hsum : Summable fun m : ℕ => φ m / (m * Real.log m))
    (hE : ∀ᶠ x : ℕ in atTop,
      |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤ x * φ x) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

/--
If
$$\sum_{2 \le m < x} (-1)^{\pi(m)} = O\Bigl(\frac{x}{(\log\log x)^{1+\delta}}\Bigr)$$
for some $\delta > 0$, then the series of `erdos_15` converges. This is the reduction of
[Ta23, Section 3] to the bound (3.1) there, which is the case $\delta = 0.1$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000186"]
theorem erdos_15.variants.of_parity_bound_loglog (C δ : ℝ) (hδ : 0 < δ)
    (hE : ∀ᶠ x : ℕ in atTop, |∑ m ∈ Ico 2 x, (-1 : ℝ) ^ m.primeCounting| ≤
      C * x / Real.log (Real.log x) ^ (1 + δ)) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l) := by
  sorry

/- ### The van der Corput and Bonferroni steps -/

/--
Approximate shift invariance. For a real sequence bounded by $1$,
$$\Bigl|\sum_{a \le m < b} \varepsilon(m) - \sum_{a \le m < b} \varepsilon(m + h)\Bigr|
  \le 2h.$$
-/
@[category API, AMS 11]
private theorem abs_sum_Ico_sub_sum_Ico_add_le (ε : ℕ → ℝ) (hε : ∀ m, |ε m| ≤ 1) {a b : ℕ}
    (hab : a ≤ b) (h : ℕ) :
    |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| ≤ 2 * h := by
  have hF : ∀ n : ℕ, |∑ m ∈ Ico n (n + h), ε m| ≤ h := fun n =>
    calc |∑ m ∈ Ico n (n + h), ε m| ≤ ∑ m ∈ Ico n (n + h), |ε m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ico n (n + h), (1 : ℝ) := sum_le_sum fun m _ => hε m
      _ = h := by simp
  rw [sum_Ico_add' ε a b h]
  have e1 : ∑ m ∈ Ico a b, ε m + ∑ m ∈ Ico b (b + h), ε m =
      ∑ m ∈ Ico a (a + h), ε m + ∑ m ∈ Ico (a + h) (b + h), ε m := by
    rw [sum_Ico_consecutive _ hab (Nat.le_add_right b h),
      sum_Ico_consecutive _ (Nat.le_add_right a h) (Nat.add_le_add_right hab h)]
  have h1 := abs_le.mp (hF a)
  have h2 := abs_le.mp (hF b)
  rw [abs_le]
  constructor <;> linarith

/--
The van der Corput inequality, in an explicit form. For a real sequence bounded by $1$ and
an integer $H \ge 1$,
$$\Bigl|\sum_{a \le m < b} \varepsilon(m)\Bigr| \le 2H + \frac{1}{H} \Bigl((b - a)
  \sum_{h, h' < H} \sum_{a \le m < b} \varepsilon(m + h) \varepsilon(m + h')\Bigr)^{1/2}.$$
[Ta23, Section 3] applies an inequality of this type to $\varepsilon(m) = (-1)^{\pi(m)}$.
For $h \le h'$ the product $\varepsilon(m + h) \varepsilon(m + h')$ is then
$(-1)^{\pi(m + h') - \pi(m + h)}$.
-/
@[category API, AMS 11]
theorem abs_sum_Ico_le_vanDerCorput (ε : ℕ → ℝ) (hε : ∀ m, |ε m| ≤ 1) {a b : ℕ} (hab : a ≤ b)
    {H : ℕ} (hH : 0 < H) :
    |∑ m ∈ Ico a b, ε m| ≤ 2 * H +
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) / H := by
  have hH' : (0 : ℝ) < H := mod_cast hH
  have hshift : ∀ h ∈ range H,
      |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| ≤ 2 * H := fun h hh =>
    (abs_sum_Ico_sub_sum_Ico_add_le ε hε hab h).trans
      (mul_le_mul_of_nonneg_left (mod_cast (mem_range.mp hh).le) zero_le_two)
  have havg : |H * ∑ m ∈ Ico a b, ε m - ∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h)| ≤
      H * (2 * H) := by
    have e : (H : ℝ) * ∑ m ∈ Ico a b, ε m - ∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h) =
        ∑ h ∈ range H, (∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [e]
    calc |∑ h ∈ range H, (∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h))|
        ≤ ∑ h ∈ range H, |∑ m ∈ Ico a b, ε m - ∑ m ∈ Ico a b, ε (m + h)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ range H, (2 * H : ℝ) := sum_le_sum hshift
      _ = H * (2 * H) := by simp
  have hCS : |∑ h ∈ range H, ∑ m ∈ Ico a b, ε (m + h)| ≤
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) := by
    rw [sum_comm]
    apply Real.abs_le_sqrt
    calc (∑ m ∈ Ico a b, ∑ h ∈ range H, ε (m + h)) ^ 2
        ≤ (#(Ico a b) : ℝ) * ∑ m ∈ Ico a b, (∑ h ∈ range H, ε (m + h)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b,
            ε (m + h) * ε (m + h') := by
          rw [Nat.card_Ico, Nat.cast_sub hab]
          congr 1
          simp_rw [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun h _ => sum_comm
  have key : (H : ℝ) * |∑ m ∈ Ico a b, ε m| ≤ H * (2 * H) +
      √((b - a) * ∑ h ∈ range H, ∑ h' ∈ range H, ∑ m ∈ Ico a b, ε (m + h) * ε (m + h')) := by
    have e : (H : ℝ) * |∑ m ∈ Ico a b, ε m| = |H * ∑ m ∈ Ico a b, ε m| := by
      rw [abs_mul, abs_of_pos hH']
    rw [e]
    have h1 := abs_le.mp havg
    have h2 := abs_le.mp hCS
    rw [abs_le]
    constructor <;> linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hH']
  linarith

/--
The remainder $R(N, r) = \sum_{k \le r} (-2)^k \binom{N}{k} - (-1)^N$ satisfies the
recursion $R(N + 1, r + 1) = R(N, r + 1) - 2 R(N, r)$.
-/
@[category API, AMS 11]
private theorem truncation_rec (N r : ℕ) :
    ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * ((N + 1).choose k : ℝ) - (-1) ^ (N + 1) =
      (∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N) -
        2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N) := by
  have e : ∀ k ∈ range (r + 1), (-2 : ℝ) ^ (k + 1) * ((N + 1).choose (k + 1) : ℝ) =
      (-2 : ℝ) ^ (k + 1) * (N.choose (k + 1) : ℝ) -
        2 * ((-2 : ℝ) ^ k * (N.choose k : ℝ)) := by
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  have hrec : ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * ((N + 1).choose k : ℝ) =
      ∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) -
        2 * ∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) := by
    rw [sum_range_succ' _ (r + 1),
      sum_range_succ' (fun k => (-2 : ℝ) ^ k * (N.choose k : ℝ)) (r + 1),
      sum_congr rfl e, sum_sub_distrib, mul_sum]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
    ring
  rw [hrec, pow_succ]
  ring

/--
The Bonferroni type inequality of [Ta23, Lemma 3.1]. For nonnegative integers $N$ and $r$,
$$(-1)^N \le \sum_{k=0}^{r} (-2)^k \binom{N}{k}$$
when $r$ is even, and the reverse inequality holds when $r$ is odd.
-/
@[category API, AMS 11]
theorem neg_one_pow_mul_sum_sub_nonneg (N r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * N.choose k - (-1) ^ N) := by
  induction N generalizing r with
  | zero => simp [sum_range_succ']
  | succ N ih =>
    cases r with
    | zero =>
      have h : (-1 : ℝ) ^ (N + 1) ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ (N + 1) with h | h <;> rw [h]
        norm_num
      simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, one_mul]
      linarith
    | succ r =>
      have h1 := ih (r + 1)
      have h2 := ih r
      rw [truncation_rec, mul_sub]
      have e : (-1 : ℝ) ^ (r + 1) *
            (2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N)) =
          -(2 * ((-1 : ℝ) ^ r *
            (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N))) := by
        rw [pow_succ]
        ring
      rw [e]
      linarith

/--
A two-sided form of [Ta23, Lemma 3.1]. Truncating the binomial expansion of $(1 - 2)^N$
after the term $k = r$ changes it by at most $2^{r+1} \binom{N}{r+1}$.
-/
@[category API, AMS 11]
theorem abs_sum_neg_two_pow_mul_choose_sub_le (N r : ℕ) :
    |∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * N.choose k - (-1) ^ N| ≤
      2 ^ (r + 1) * N.choose (r + 1) := by
  induction N generalizing r with
  | zero => simp [sum_range_succ']
  | succ N ih =>
    cases r with
    | zero =>
      have h : |(1 : ℝ) - (-1) ^ (N + 1)| ≤ 2 := by
        rcases neg_one_pow_eq_or ℝ (N + 1) with h | h <;> rw [h] <;> norm_num
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, pow_one, Nat.choose_one_right, Nat.cast_add]
      linarith
    | succ r =>
      have hc : ((N + 1).choose (r + 1 + 1) : ℝ) = N.choose (r + 1) + N.choose (r + 1 + 1) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have h1 := ih (r + 1)
      have h2 := ih r
      have habs := abs_sub
        (∑ k ∈ range (r + 1 + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N)
        (2 * (∑ k ∈ range (r + 1), (-2 : ℝ) ^ k * (N.choose k : ℝ) - (-1) ^ N))
      rw [abs_mul, abs_two] at habs
      rw [truncation_rec, hc, pow_succ 2 (r + 1)]
      rw [pow_succ 2 (r + 1)] at h1
      nlinarith [h1, h2, habs]

end Erdos15
