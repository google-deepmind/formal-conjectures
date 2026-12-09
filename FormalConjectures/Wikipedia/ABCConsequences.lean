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
public import FormalConjectures.Wikipedia.ABC
public import FormalConjectures.Wikipedia.Hall
public import FormalConjectures.Wikipedia.FermatCatalanConjecture
public import FormalConjectures.ErdosProblems.«398»
public import FormalConjectures.OptimizationConstants.«7a»

/-!
# Consequences of the $abc$ conjecture

Proved implications from the $abc$ conjecture (`ABC.abc`) to other statements.

*References:*
- [Wikipedia, abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture)
- [Si88] J. H. Silverman, *Wieferich's criterion and the $abc$-conjecture*, J. Number Theory
  **30** (1988), no. 2, 226–237.
- [Ov93] M. Overholt, *The Diophantine equation $n! + 1 = m^2$*, Bull. London Math. Soc.
  **25** (1993), no. 2, 104.
- [Wa15] M. Waldschmidt, *Lecture on the $abc$ conjecture and some of its consequences*,
  in *Mathematics in the 21st Century*, Springer Proc. Math. Stat. **98**, Springer (2015),
  211–230.
- [GT02] A. Granville and T. J. Tucker, *It's as easy as abc*, Notices Amer. Math. Soc.
  **49** (2002), no. 10, 1224–1231.
- [vF98] M. van Frankenhuysen, *The ABC conjecture implies Roth's theorem and Mordell's
  conjecture*, notes for the Arizona Winter School 1998.
- [El91] N. D. Elkies, *ABC implies Mordell*, Internat. Math. Res. Notices **1991**, no. 7,
  99–109.
- [Gr98] A. Granville, *ABC allows us to count squarefrees*, Internat. Math. Res. Notices
  **1998**, no. 19, 991–1009.
-/

@[expose] public section

namespace ABC

/--
**Asymptotic Fermat's Last Theorem from $abc$** [GT02]: the $abc$ conjecture implies that there is
an exponent $N_0$ such that $x^n + y^n = z^n$ has no solution in nonzero natural numbers for
every $n \ge N_0$.

Granville and Tucker [GT02] show that the $abc$ conjecture bounds $z^n$ by an absolute constant
for every coprime solution of $x^n + y^n = z^n$ with $n \ge 4$. So there are only finitely many
such solutions, and only finitely many exponents occur. The case $n = 3$ is due to Euler.
-/
@[category research solved, AMS 11]
theorem abc_implies_asymptotic_fermat (habc : type_of% ABC.abc) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, FermatLastTheoremFor n := by
  sorry

/--
**Fermat–Catalan from $abc$** [Wa15, Conjecture 11]: the $abc$ conjecture implies the
Fermat–Catalan conjecture:
the equation $a^m + b^n = c^k$ has only finitely many solutions with coprime positive $a$, $b$,
$c$, positive exponents and $\tfrac{1}{m} + \tfrac{1}{n} + \tfrac{1}{k} < 1$, counted by the
distinct triples of values $(a^m, b^n, c^k)$.

Waldschmidt [Wa15] says that this is easy to deduce from $abc$, and attributes the conjecture
to Darmon and Granville. We have not read Darmon–Granville 1995.
-/
@[category research solved, AMS 11]
theorem abc_implies_fermat_catalan (habc : type_of% ABC.abc) :
    FermatCatalanConjecture.fermatCatalanConjecture := by
  sorry

/--
**Weak Hall from $abc$** [Wa15, Conjecture 6]: the $abc$ conjecture implies the weak form of Hall's conjecture:
for every $\varepsilon > 0$ there is $C > 0$ such that $|y^2 - x^3| > C |x|^{1/2 - \varepsilon}$
for all integers $x$, $y$ with $y^2 \ne x^3$.

Waldschmidt [Wa15] states that $abc$ implies the Lang–Waldschmidt conjecture, whose case
$p = 3$, $q = 2$ is $|x^3 - y^2| \ge c(\varepsilon) \max\{x^3, y^2\}^{1/6 - \varepsilon}$.
Since $\max\{x^3, y^2\} \ge |x|^3$, this gives the bound with $|x|^{1/2 - 3\varepsilon}$.
-/
@[category research solved, AMS 11]
theorem abc_implies_weak_hall (habc : type_of% ABC.abc) :
    ∀ ε : ℝ, ε > 0 → Hall.HallConjectureExp (2⁻¹ - ε) := by
  sorry

/--
**Non-Wieferich primes from $abc$** [Si88]: the $abc$ conjecture implies that for every integer
base $b \ge 2$ there are infinitely many primes $p$ that are not Wieferich primes to base $b$,
that is, $b^{p-1} \not\equiv 1 \pmod{p^2}$.

Silverman's abstract states the result for base $2$, with at least $\gg \log X$ such primes
up to $X$. The zbMATH review states it for a fixed rational base $\alpha \ne 0, \pm 1$. We have
not read the paper itself.
-/
@[category research solved, AMS 11]
theorem abc_implies_infinite_non_wieferich (habc : type_of% ABC.abc) (b : ℕ) (hb : 2 ≤ b) :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ b ^ (p - 1) - 1}.Infinite := by
  sorry

/--
**Brocard's problem from $abc$** [Ov93]: the $abc$ conjecture implies that $n! + 1 = m^2$ has only
finitely many solutions $n$ (see `Erdos398.erdos_398`).

Overholt's paper is not openly available. We rely on Wikipedia and on zbMATH reviews, which
credit Overholt with deducing the finiteness from the $abc$ conjecture, respectively from a weak
form of Szpiro's conjecture.
-/
@[category research solved, AMS 11]
theorem abc_implies_brocard_finite (habc : type_of% ABC.abc) :
    {n : ℕ | ∃ m, n.factorial + 1 = m ^ 2}.Finite := by
  sorry

/--
**Roth's theorem from $abc$** [vF98, §6.4]: the $abc$ conjecture over $\mathbb{Z}$ implies Roth's
theorem. Let $\alpha$ be a real algebraic irrational number and $\varepsilon > 0$. Then only
finitely many rational numbers $p/q$, with $q > 0$ and $\gcd(p, q) = 1$, satisfy
$$\left|\alpha - \frac{p}{q}\right| < q^{-(2+\varepsilon)}.$$

A rational $p/q$ is represented by `r : ℚ`; its denominator `r.den` is positive and coprime to
`r.num`. Van Frankenhuysen [vF98] restricts the exposition to $\mathbb{Q}$ and applies the $abc$
conjecture to integer triples built from a Belyĭ map on $\mathbb{P}^1$. We have not read
Bombieri's 1994 preprint.

Roth's theorem is also stated in `FormalConjectures/OptimizationConstants/7a.lean` as
`Constant7a.irrationalityExponent_of_algebraic`: every algebraic real has irrationality exponent
at most $2$. For irrational $\alpha$, `abc_implies_roth.variants.irrationalityExponent` below
shows that the finite-set conclusion here is equivalent to `Constant7a.irrationalityExponent α ≤ 2`.
-/
@[category research solved, AMS 11]
theorem abc_implies_roth (habc : type_of% ABC.abc) (α : ℝ) (hα : IsAlgebraic ℚ α)
    (hirr : Irrational α) (ε : ℝ) (hε : 0 < ε) :
    {r : ℚ | |α - r| < (r.den : ℝ) ^ (-(2 + ε))}.Finite := by
  sorry

open scoped ENNReal NNReal
open Filter
@[category API, AMS 11]
private lemma den_rat_div_le (m : ℤ) (n : ℕ) (hn : n ≠ 0) : ((m : ℚ) / n).den ≤ n := by
  have h := Rat.den_dvd m n
  rw [Rat.divInt_eq_div] at h
  have := Int.le_of_dvd (by positivity) h
  exact_mod_cast this

/-- A positive lower bound for `|α - r|` over the rationals `r` in a finite set `S`. -/
@[category API, AMS 11]
private lemma exists_pos_le_abs_sub {α : ℝ} (hα : Irrational α) (S : Set ℚ) (hS : S.Finite) :
    ∃ δ > 0, ∀ r ∈ S, δ ≤ |α - r| := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨r₀, hr₀, hmin⟩ := hS.toFinset.exists_min_image (fun r : ℚ => |α - r|) (by simpa using hne)
    simp only [Set.Finite.mem_toFinset] at hr₀ hmin
    refine ⟨|α - r₀|, ?_, hmin⟩
    rw [gt_iff_lt, abs_pos, sub_ne_zero]
    exact_mod_cast hα.ne_rat r₀

/-- If `α` is irrational and `LiouvilleWith q α`, and `0 < p < q`, then infinitely many
rationals `r` satisfy `|α - r| < r.den ^ (-p)`. -/
@[category API, AMS 11]
private lemma infinite_of_liouvilleWith {α : ℝ} (hα : Irrational α) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (h : LiouvilleWith q α) :
    {r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)}.Infinite := by
  intro hfin
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_le_abs_sub hα _ hfin
  have hfreq := LiouvilleWith.frequently_lt_rpow_neg h hpq
  rw [frequently_atTop] at hfreq
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-p) < δ := by
    have := (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
    exact this.eventually (eventually_lt_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, m, hne, hlt⟩ := hfreq (max N 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n ≠ 0 := by omega
  set r : ℚ := (m : ℚ) / n with hrdef
  have hcast : (r : ℝ) = (m : ℝ) / n := by simp [hrdef]
  have hden : ((r.den : ℕ) : ℝ) ≤ n := by
    have := den_rat_div_le m n hn0
    simp only [hrdef]
    exact_mod_cast this
  have hdenpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hlt' : |α - r| < (r.den : ℝ) ^ (-p) := by
    rw [hcast]
    refine hlt.trans_le ?_
    exact Real.rpow_le_rpow_of_nonpos hdenpos hden (by linarith)
  have hmem : r ∈ {r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)} := hlt'
  have h1 := hδS r hmem
  have h2 : (n : ℝ) ^ (-p) < δ := hN n (le_trans (le_max_left _ _) hn)
  have h4 : |α - r| < (n : ℝ) ^ (-p) := by rw [hcast]; exact hlt
  linarith

@[category API, AMS 11]
private lemma den_bdd_finite (α : ℝ) {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ({r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)} ∩ {r : ℚ | r.den ≤ N}).Finite := by
  set B : ℤ := ⌈|α|⌉ + 1
  have hsub : ({r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)} ∩ {r : ℚ | r.den ≤ N}) ⊆
      (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2) '' (Set.Icc (-(B * N)) (B * N) ×ˢ Set.Icc 1 N) := by
    rintro r ⟨hr1, hr2⟩
    have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have hsmall : |α - r| < 1 := by
      refine lt_of_lt_of_le hr1 ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)
    have hrabs : |(r : ℝ)| ≤ |α| + 1 := by
      have := abs_sub_abs_le_abs_sub (r : ℝ) α
      rw [abs_sub_comm] at this
      linarith
    have hnum : |r.num| ≤ B * N := by
      have heq : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
      rw [heq, abs_div] at hrabs
      have hdpos : (0 : ℝ) < r.den := by linarith
      rw [Nat.abs_cast, div_le_iff₀ hdpos] at hrabs
      have hB : |α| + 1 ≤ B := by
        have := Int.le_ceil |α|
        simp only [B]; push_cast; linarith
      have hdenN : (r.den : ℝ) ≤ N := by exact_mod_cast hr2
      have : |(r.num : ℝ)| ≤ B * N := by
        calc |(r.num : ℝ)| ≤ (|α| + 1) * r.den := hrabs
          _ ≤ B * r.den := by gcongr
          _ ≤ B * N := by
            have hB0 : (0 : ℝ) ≤ B := le_trans (by positivity) hB
            gcongr
      exact_mod_cast this
    refine ⟨(r.num, r.den), ⟨⟨(abs_le.1 hnum).1, (abs_le.1 hnum).2⟩, r.pos, hr2⟩, ?_⟩
    exact_mod_cast Rat.num_div_den r
  exact Set.Finite.subset (Set.Finite.image _ ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))) hsub

/-- Conversely, if infinitely many rationals `r` satisfy `|α - r| < r.den ^ (-p)`, then
`LiouvilleWith p α`. -/
@[category API, AMS 11]
private lemma liouvilleWith_of_infinite {α : ℝ} (hα : Irrational α) {p : ℝ} (hp : 0 ≤ p)
    (h : {r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)}.Infinite) : LiouvilleWith p α := by
  refine ⟨1, ?_⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨r, hr, hrN⟩ : ∃ r ∈ {r : ℚ | |α - r| < (r.den : ℝ) ^ (-p)}, N ≤ r.den := by
    by_contra hcon
    push Not at hcon
    apply h
    refine Set.Finite.subset (den_bdd_finite α hp N) ?_
    intro r hr
    exact ⟨hr, (hcon r hr).le⟩
  refine ⟨r.den, hrN, r.num, ?_, ?_⟩
  · have : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [← this]
    exact_mod_cast hα.ne_rat r
  · have heq : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), mul_neg_one, ← heq]
    exact hr

@[category API, AMS 11]
private lemma le_irrationalityExponent_of_liouvilleWith {α : ℝ} {q : ℝ≥0}
    (h : LiouvilleWith q α) : (q : ℝ≥0∞) ≤ Constant7a.irrationalityExponent α :=
  le_sSup ⟨q, h, rfl⟩

@[category API, AMS 11]
private theorem finite_roth_set_iff_irrationalityExponent_le_two {α : ℝ} (hα : Irrational α) :
    (∀ ε : ℝ, 0 < ε → {r : ℚ | |α - r| < (r.den : ℝ) ^ (-(2 + ε))}.Finite) ↔
      Constant7a.irrationalityExponent α ≤ 2 := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq2, hqe⟩ := exists_between hlt
    have hqtop : q ≠ ⊤ := ne_top_of_lt hqe
    -- a real exponent t with 2 < t < q
    set t : ℝ := (2 + q.toReal) / 2 with ht
    have hq2' : 2 < q.toReal := by
      have h := (ENNReal.toReal_lt_toReal (by simp) hqtop).2 hq2
      simpa using h
    have ht2 : 2 < t := by rw [ht]; linarith
    have htq : ENNReal.ofReal t < q := by
      have h0 : 0 ≤ t := by rw [ht]; positivity
      rw [ENNReal.ofReal_lt_iff_lt_toReal h0 hqtop, ht]; linarith
    have hL : LiouvilleWith t α := by
      have := (Constant7a.le_irrationalityExponent_iff α q).1 hqe.le t.toNNReal
        (by have e : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal t := by rw [ENNReal.ofReal]
            rw [e]; exact htq)
      have h0 : (0:ℝ) ≤ t := le_of_lt (lt_trans (by norm_num) ht2)
      simpa [Real.coe_toNNReal _ h0] using this
    have hinf := infinite_of_liouvilleWith hα (p := (2 + t) / 2) (q := t)
      (by linarith) (by linarith) hL
    have := h ((t - 2) / 2) (by linarith)
    rw [show 2 + (t - 2) / 2 = (2 + t) / 2 by ring] at this
    exact hinf this
  · intro h ε hε
    by_contra hinf
    rw [Set.not_finite] at hinf
    have hL : LiouvilleWith (2 + ε) α := liouvilleWith_of_infinite hα (by linarith) hinf
    have hle := le_irrationalityExponent_of_liouvilleWith (q := (2 + ε).toNNReal) (by simpa [Real.toNNReal_of_nonneg (by linarith : (0:ℝ) ≤ 2 + ε)] using hL)
    have hgt : (2 : ℝ≥0∞) < (((2 + ε).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
      rw [h2, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith)]
      push_cast; linarith
    exact absurd (hle.trans h) (not_le.2 hgt)

/--
For irrational $\alpha$, the finite-set form of Roth's conclusion is equivalent to
$\texttt{Constant7a.irrationalityExponent}\ \alpha \le 2$, the form used in
`Constant7a.irrationalityExponent_of_algebraic`. This is a statement about real numbers only; it
does not use the $abc$ conjecture.
-/
@[category API, AMS 11]
theorem abc_implies_roth.variants.irrationalityExponent {α : ℝ} (hα : Irrational α) :
    (∀ ε : ℝ, 0 < ε → {r : ℚ | |α - r| < (r.den : ℝ) ^ (-(2 + ε))}.Finite) ↔
      Constant7a.irrationalityExponent α ≤ 2 :=
  finite_roth_set_iff_irrationalityExponent_le_two hα

/--
**Mordell for hyperelliptic curves from $abc$** [vF98, §6.7]: the $abc$ conjecture over
$\mathbb{Z}$ implies that a hyperelliptic curve $y^2 = f(x)$, where $f \in \mathbb{Q}[X]$ is
squarefree of degree at least $5$, has only finitely many rational points $(x, y)$.

Such a curve has genus at least $2$. Van Frankenhuysen [vF98] treats curves over $\mathbb{Q}$
with the $abc$ conjecture over $\mathbb{Z}$. Elkies [El91] states the implication for curves over
any number field $K$, assuming the $abc$ conjecture over $K$.
-/
@[category research solved, AMS 11]
theorem abc_implies_mordell_hyperelliptic (habc : type_of% ABC.abc) (f : Polynomial ℚ)
    (hsq : Squarefree f) (hdeg : 5 ≤ f.natDegree) :
    {xy : ℚ × ℚ | xy.2 ^ 2 = f.eval xy.1}.Finite := by
  sorry

/-- The largest positive integer that divides `f n` for every integer `n`. -/
@[category API, AMS 11]
noncomputable def fixedDivisor (f : Polynomial ℤ) : ℕ :=
  sSup {d : ℕ | 0 < d ∧ ∀ n : ℤ, (d : ℤ) ∣ f.eval n}

/--
The divisor `B'` of [Gr98, Theorem 1]: the smallest divisor of `B = fixedDivisor f` such that
`B / B'` is squarefree. It equals `B / rad(B)`.
-/
@[category API, AMS 11]
noncomputable def squarefulFixedDivisor (f : Polynomial ℤ) : ℕ :=
  fixedDivisor f / radical (fixedDivisor f)

/-- The radical of a natural number divides it. -/
@[category API, AMS 11]
theorem radical_dvd_self (n : ℕ) : radical n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [radical]
  · have := Nat.prod_primeFactors_dvd n
    simpa [radical] using this

/-- For `f ≠ 0`, the set of positive common divisors of all values `f n` is bounded above. -/
@[category API, AMS 11]
theorem fixedDivisor_bddAbove (f : Polynomial ℤ) (hf : f ≠ 0) :
    BddAbove {d : ℕ | 0 < d ∧ ∀ n : ℤ, (d : ℤ) ∣ f.eval n} := by
  by_contra h
  apply hf
  apply Polynomial.funext
  intro n
  rw [Polynomial.eval_zero]
  by_contra hn
  apply h
  refine ⟨(f.eval n).natAbs, fun d hd => ?_⟩
  exact Int.natAbs_le_of_dvd_ne_zero (hd.2 n) hn

/-- For `f ≠ 0`, `fixedDivisor f` is itself a positive common divisor of all values `f n`. -/
@[category API, AMS 11]
theorem fixedDivisor_mem (f : Polynomial ℤ) (hf : f ≠ 0) :
    fixedDivisor f ∈ {d : ℕ | 0 < d ∧ ∀ n : ℤ, (d : ℤ) ∣ f.eval n} :=
  Nat.sSup_mem ⟨1, one_pos, fun _ => one_dvd _⟩ (fixedDivisor_bddAbove f hf)

/--
For `f ≠ 0`, `B' = squarefulFixedDivisor f` divides `f n` for every integer `n`. Indeed `B'`
divides `B = fixedDivisor f`, and `B` divides every value `f n`. So the integer division
`f n / B'` in `abc_implies_squarefree_values` is exact.
-/
@[category API, AMS 11]
theorem squarefulFixedDivisor_dvd_eval (f : Polynomial ℤ) (hf : f ≠ 0) (n : ℤ) :
    (squarefulFixedDivisor f : ℤ) ∣ f.eval n :=
  (Int.natCast_dvd_natCast.2 (Nat.div_dvd_of_dvd (radical_dvd_self _))).trans
    ((fixedDivisor_mem f hf).2 n)

/--
**Squarefree values of polynomials from $abc$** [Gr98, Theorem 1]: let $f \in \mathbb{Z}[x]$ have
no repeated roots, and let $B'$ be `squarefulFixedDivisor f`. If the $abc$ conjecture is true,
then there is a positive constant $c_f$ such that the number of positive integers $n \le N$ for
which $f(n)/B'$ is squarefree is $\sim c_f N$.

We state the conclusion as a positive natural density. Granville gives $c_f$ explicitly as an
Euler product; we do not formalize that formula. By `squarefulFixedDivisor_dvd_eval`, $B'$
divides $f(n)$ for every $n$, so the integer division is exact.
-/
@[category research solved, AMS 11]
theorem abc_implies_squarefree_values (habc : type_of% ABC.abc) (f : Polynomial ℤ)
    (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    Set.HasPosDensity {n : ℕ | 0 < n ∧ Squarefree (f.eval (n : ℤ) / squarefulFixedDivisor f)} := by
  sorry

end ABC
