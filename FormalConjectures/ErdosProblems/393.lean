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

/-!
# Erdős Problem 393

*References:*
- [erdosproblems.com/393](https://www.erdosproblems.com/393)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [BeOs92] Berend, Daniel and Osgood, Charles F., *On the equation $P(x)=n!$ and a question of
  Erdős*. J. Number Theory 42 (1992), 189-193.
- [BPZ23] Bui, Hung M. and Pratt, Kyle and Zaharescu, Alexandru, *Power savings for counting
  solutions to polynomial-factorial equations*. Adv. Math. 422 (2023), Paper No. 109021, 32 pp.
  [arXiv:2204.08423](https://arxiv.org/abs/2204.08423)
- [Lu02] Luca, Florian, *The Diophantine equation $P(x)=n!$ and a result of M. Overholt*.
  Glas. Mat. Ser. III 37 (2002), 269-273.
- [OAI26] OpenAI, *The abc conjecture*, OpenAI Math Release preprint (11 December 2026, not
  yet refereed), [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
  [Lean development](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean).
- [OEIS A388302](https://oeis.org/A388302): the values $f(n)$ for $n \geq 2$.
-/

@[expose] public section

open Filter Asymptotics
open scoped Nat

namespace Erdos393

/-- Distinct factors of `n!` with exact positive diameter `m`.
Both endpoints are used. Interior integers may be omitted. Positivity of every
factor follows from the nonzero factorial product. -/
def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial


/--
`f n` is $f(n)$, the minimal $m \geq 1$ such that $n! = a_1 \cdots a_t$ with
$a_1 < \cdots < a_t = a_1 + m$. The factors are recorded as a finite set
$s \subseteq [a, a + m]$ of natural numbers that contains $a = a_1$ and $a + m = a_t$. Since
$m \geq 1$ there are at least two factors, and they are positive because $n! \neq 0$.

Such a factorisation exists for $n \geq 2$. For $n \leq 1$ there is none, since $n! = 1$, and
`f n` is the junk value `0`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

/-- For $n \geq 2$ the factorisation $n! = 1 \cdot 2 \cdots n$ exists, so `f n` is a true
minimum and $f(n) \geq 1$. -/
@[category test, AMS 11]
theorem one_le_f (n : ℕ) (hn : 2 ≤ n) : 1 ≤ f n := by
  have hprod : ∏ i ∈ Finset.Ico 1 (n + 1), i = n ! := Finset.prod_Ico_id_eq_factorial n
  refine le_csInf ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩ fun _ hm ↦ hm.1
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- $3! = 2 \cdot 3$, so $f(3) = 1$. -/
@[category test, AMS 11]
theorem f_three : f 3 = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, 2, {2, 3}, by decide, by decide, by decide, by decide⟩)
    (one_le_f 3 (by norm_num))

/-- The factors need not be consecutive integers: $7! = 70 \cdot 72$, so $f(7) \leq 2$. -/
@[category test, AMS 11]
theorem f_seven_le_two : f 7 ≤ 2 :=
  Nat.sInf_le ⟨by norm_num, 70, {70, 72}, by decide, by decide, by decide, by decide⟩

/-- The factorisation $n! = 2 \cdot 3 \cdots n$ shows that $f(n) \leq n - 2$ for $n \geq 3$. -/
@[category test, AMS 11]
theorem f_le_sub_two (n : ℕ) (hn : 3 ≤ n) : f n ≤ n - 2 := by
  have hprod : ∏ i ∈ Finset.Ico 2 (n + 1), i = n ! := by
    have h := Finset.prod_eq_prod_Ico_succ_bot (show 1 < n + 1 by omega) (fun i ↦ i)
    rw [Finset.prod_Ico_id_eq_factorial, one_mul] at h
    exact h.symm
  refine Nat.sInf_le ⟨by omega, 2, Finset.Ico 2 (n + 1), ?_, ?_, ?_, hprod⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- $1! = 1$ is not a product of two or more distinct positive integers, so `f 1` is the junk
value `0`. -/
@[category test, AMS 11]
theorem f_one : f 1 = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))
  rintro m ⟨hm, a, s, -, ha, hb, hs⟩
  have h1 : a ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem (fun i ↦ i) ha
  have h2 : a + m ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem (fun i ↦ i) hb
  rw [hs, Nat.factorial_one] at h1 h2
  have ha1 := Nat.eq_one_of_dvd_one h1
  have hb1 := Nat.eq_one_of_dvd_one h2
  omega

/--
Let $f(n)$ denote the minimal $m\geq 1$ such that
$$n! = a_1\cdots a_t$$
with $a_1<\cdots <a_t=a_1+m$. What is the behaviour of $f(n)$?

We formalise the question as: does $f(n) \to \infty$? The answer is yes. A result of Luca [Lu02]
shows that this follows from the $abc$ conjecture (see `Erdos393.erdos_393.variants.luca`). The
linked Lean proof combines that implication with OpenAI's Lean proof of `ABC.abc` [OAI26].
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000042"]
theorem erdos_393 : Tendsto f atTop atTop := by
  sorry

/--
Erdős and Graham [ErGr80, p. 76] write that they do not even know whether $f(n) = 1$ for infinitely
many $n$, that is, whether a factorial is the product of two consecutive integers infinitely
often.

The answer is no. By Luca [Lu02], the $abc$ conjecture implies that $x(x + 1) = n!$ has only
finitely many solutions. The linked Lean proof uses OpenAI's Lean proof of `ABC.abc` [OAI26].
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000042"]
theorem erdos_393.variants.infinitely_often_one :
    ¬ {n : ℕ | f n = 1}.Infinite := by
  sorry

/--
Let $F_m(N)$ count the number of $n \leq N$ such that $f(n) = m$. A theorem of Berend and
Osgood [BeOs92] implies that, for each fixed $m$, $F_m(N) = o(N)$, that is,
$\{n : f(n) = m\}$ has natural density $0$.

They proved that, for every $P \in \mathbb{Z}[x]$ of degree at least $2$, the set of $n$ such
that $P(x) = n!$ has an integer solution has density $0$. For $m \geq 1$ this applies because
$f(n) = m$ gives $n! = P(a_1)$ for one of the finitely many polynomials
$P(x) = \prod_{j \in S} (x + j)$ with $\{0, m\} \subseteq S \subseteq \{0, \ldots, m\}$. For
$m = 0$ the set is $\{0, 1\}$ (the junk values), so the statement is trivial.
-/
@[category research solved, AMS 11]
theorem erdos_393.variants.berend_osgood (m : ℕ) :
    {n : ℕ | f n = m}.HasDensity 0 := by
  sorry

/--
A theorem of Bui, Pratt, and Zaharescu [BPZ23] implies that, for each fixed $m$,
$$F_m(N) \ll_m N^{33/34},$$
where $F_m(N)$ is the number of $n \leq N$ such that $f(n) = m$.

They proved that, for every $P \in \mathbb{Z}[x]$ of degree at least $2$, the number of
$N \leq n < 2N$ such that $P(x) = n!$ has an integer solution is $\ll_P N^{33/34}$. Summing over
the finitely many polynomials in `Erdos393.erdos_393.variants.berend_osgood` and over the dyadic
ranges $[2^i, 2^{i+1})$ gives the bound for $n \leq N$.
-/
@[category research solved, AMS 11]
theorem erdos_393.variants.bui_pratt_zaharescu (m : ℕ) :
    (fun N : ℕ ↦ (({n : ℕ | f n = m} ∩ Set.Iic N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (33 / 34 : ℝ)) := by
  sorry

/--
Luca [Lu02] proved that the $abc$ conjecture implies that, for every $P \in \mathbb{Z}[x]$ of
degree at least $2$, the equation $P(x) = n!$ has only finitely many solutions. As remarked on
erdosproblems.com, this implies that $f(n) \to \infty$, conditional on the $abc$ conjecture
(`ABC.abc`).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-02-000011"]
theorem erdos_393.variants.luca (habc : type_of% ABC.abc) : Tendsto f atTop atTop := by
  sorry

/-- There are infinitely many factorials with minimum positive width one. -/
def WidthOneInfinitude : Prop := Set.Infinite {n : ℕ | 2 ≤ n ∧ f n = 1}

/-- The minimum width tends to infinity. -/
def EscapesToInfinity : Prop := Tendsto f atTop atTop

/-- Every selected factor divides the factorial. -/
@[category API, AMS 11]
theorem factor_dvd {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : x ∣ n.factorial := by
  rw [← hp]
  exact Finset.dvd_prod_of_mem id hx

/-- The factorial product rules out a zero factor. -/
@[category API, AMS 11]
theorem factor_pos {n : ℕ} {s : Finset ℕ} (hp : s.prod id = n.factorial)
    {x : ℕ} (hx : x ∈ s) : 0 < x := by
  have hd := factor_dvd hp hx
  have hn := Nat.factorial_ne_zero n
  by_contra h
  have hx0 : x = 0 := by omega
  subst x
  exact hn (by simpa using hd)

/-- A factorization exists on the intended domain. -/
@[category API, AMS 11]
theorem hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩



/-- An admissible diameter bounds the minimum. -/
@[category API, AMS 11]
theorem f_le_of_hasWidth {n m : ℕ} (hm : HasWidth n m) : f n ≤ m :=
  Nat.sInf_le hm

/-- The infimum is attained, so it is a genuine admissible minimum. -/
@[category API, AMS 11]
theorem f_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (f n) := by
  obtain ⟨m, hm⟩ := hasWidth_exists n hn
  exact Nat.sInf_mem (s := {m | HasWidth n m}) ⟨m, hm⟩

/-- The factorization `2! = 1 * 2` has diameter one. -/
@[category test, AMS 11]
theorem f_two : f 2 = 1 :=
  le_antisymm (Nat.sInf_le ⟨by omega, 1, {1, 2}, by decide,
    by decide, by decide, by decide⟩) (one_le_f 2 (by omega))







/-- A factorial equal to one cannot use two distinct endpoints. -/
@[category API, AMS 11]
theorem not_hasWidth_of_factorial_eq_one {n : ℕ} (hn : n.factorial = 1) (m : ℕ) :
    ¬ HasWidth n m := by
  rintro ⟨hm, a, s, _, ha, hb, hp⟩
  have hd1 := factor_dvd hp ha
  have hd2 := factor_dvd hp hb
  rw [hn] at hd1 hd2
  have h1 := Nat.eq_one_of_dvd_one hd1
  have h2 := Nat.eq_one_of_dvd_one hd2
  omega

/-- The specified total extension has value zero at `0`. -/
@[category test, AMS 11]
theorem f_zero : f 0 = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem ?_))
  intro m hm
  exact not_hasWidth_of_factorial_eq_one (n := 0) (by norm_num) m hm



/-- Width one is equivalent to a product of two consecutive positive integers. -/
@[category API, AMS 11]
theorem hasWidth_one_iff {n : ℕ} :
    HasWidth n 1 ↔ ∃ a : ℕ, 0 < a ∧ n.factorial = a * (a + 1) := by
  constructor
  · rintro ⟨_, a, s, hs, ha, hb, hp⟩
    have heq : s = {a, a + 1} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hs hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · simpa [hx] using ha
        · simpa [hx] using hb
    have hprod : n.factorial = a * (a + 1) := by
      rw [heq, Finset.prod_pair (by omega)] at hp
      exact hp.symm
    refine ⟨a, ?_, hprod⟩
    by_contra h
    have ha0 : a = 0 := by omega
    have hz := Nat.factorial_ne_zero n
    simp [ha0] at hprod
    exact hz hprod
  · rintro ⟨a, _, hp⟩
    refine ⟨by omega, a, {a, a + 1}, ?_, by simp, by simp, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · rw [Finset.prod_pair (by omega)]
      exact hp.symm


/-- On the intended domain, $f(n)=1$ exactly when $n!$ is a consecutive-factor product. -/
@[category API, AMS 11]
theorem f_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    f n = 1 ↔ ∃ a : ℕ, 0 < a ∧ n.factorial = a * (a + 1) := by
  rw [← hasWidth_one_iff]
  constructor
  · intro h
    simpa [h] using f_hasWidth n hn
  · intro h
    have hlo := one_le_f n hn
    have hhi := f_le_of_hasWidth h
    omega

/-- The width-one infinitude question is equivalent to infinitely many consecutive-factor factorials. -/
@[category API, AMS 11]
theorem widthOneInfinitude_arithmetic_iff : WidthOneInfinitude ↔
    Set.Infinite {n : ℕ | 2 ≤ n ∧ ∃ a : ℕ, 0 < a ∧ n.factorial = a * (a + 1)} := by
  unfold WidthOneInfinitude
  have hsets : {n : ℕ | 2 ≤ n ∧ f n = 1} =
      {n : ℕ | 2 ≤ n ∧ ∃ a : ℕ, 0 < a ∧ n.factorial = a * (a + 1)} := by
    ext n
    constructor
    · rintro ⟨hn, hf⟩
      exact ⟨hn, (f_eq_one_iff hn).mp hf⟩
    · rintro ⟨hn, hp⟩
      exact ⟨hn, (f_eq_one_iff hn).mpr hp⟩
  rw [hsets]

/-- Two successive consecutive-factor products give an elementary exclusion certificate. -/
@[category API, AMS 11]
theorem not_consecutive_of_between {N k : ℕ}
    (hlo : k * (k + 1) < N) (hhi : N < (k + 1) * (k + 2)) :
    ¬ ∃ a : ℕ, 0 < a ∧ N = a * (a + 1) := by
  rintro ⟨a, _, hp⟩
  by_cases ha : a ≤ k
  · have hm := Nat.mul_le_mul ha (Nat.add_le_add_right ha 1)
    omega
  · have ha' : k + 1 ≤ a := by omega
    have hm : (k + 1) * (k + 2) ≤ a * (a + 1) := by
      simpa [Nat.add_assoc] using Nat.mul_le_mul ha' (Nat.add_le_add_right ha' 1)
    omega

/-- The factors $4,6$ give $f(4)=2$; no consecutive-factor representation exists. -/
@[category test, AMS 11]
theorem f_four : f 4 = 2 := by
  have hw : HasWidth 4 2 := by
    refine ⟨by decide, 4, {4, 6}, by decide, by decide, by decide, ?_⟩
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hlo := one_le_f 4 (by decide)
  have hhi := f_le_of_hasWidth hw
  have hne : f 4 ≠ 1 := by
    intro h
    exact not_consecutive_of_between (k := 4) (by norm_num) (by norm_num)
      ((f_eq_one_iff (by decide)).mp h)
  omega

/-- The factors $4,5,6$ give $f(5)=2$; no consecutive-factor representation exists. -/
@[category test, AMS 11]
theorem f_five : f 5 = 2 := by
  have hw : HasWidth 5 2 := by
    refine ⟨by decide, 4, {4, 5, 6}, by decide, by decide, by decide, ?_⟩
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hlo := one_le_f 5 (by decide)
  have hhi := f_le_of_hasWidth hw
  have hne : f 5 ≠ 1 := by
    intro h
    exact not_consecutive_of_between (k := 10) (by norm_num) (by norm_num)
      ((f_eq_one_iff (by decide)).mp h)
  omega

/-- The factors $8,9,10$ give $f(6)=2$; no consecutive-factor representation exists. -/
@[category test, AMS 11]
theorem f_six : f 6 = 2 := by
  have hw : HasWidth 6 2 := by
    refine ⟨by decide, 8, {8, 9, 10}, by decide, by decide, by decide, ?_⟩
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hlo := one_le_f 6 (by decide)
  have hhi := f_le_of_hasWidth hw
  have hne : f 6 ≠ 1 := by
    intro h
    exact not_consecutive_of_between (k := 26) (by norm_num) (by norm_num)
      ((f_eq_one_iff (by decide)).mp h)
  omega

/-- The factors $70,72$ give $f(7)=2$; no consecutive-factor representation exists. -/
@[category test, AMS 11]
theorem f_seven : f 7 = 2 := by
  have hw : HasWidth 7 2 := by
    refine ⟨by decide, 70, {70, 72}, by decide, by decide, by decide, ?_⟩
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hlo := one_le_f 7 (by decide)
  have hhi := f_le_of_hasWidth hw
  have hne : f 7 ≠ 1 := by
    intro h
    exact not_consecutive_of_between (k := 70) (by norm_num) (by norm_num)
      ((f_eq_one_iff (by decide)).mp h)
  omega

/-- Escape to infinity would force every fixed-width fibre to be finite. -/
@[category API, AMS 11]
theorem escapes_implies_finite_fibre (h : EscapesToInfinity) (m : ℕ) :
    Set.Finite {n : ℕ | f n = m} := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp h) (m + 1)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change n < N
  by_contra hge
  have hb := hN n (by omega)
  change f n = m at hn
  omega

/-- An affirmative escape-to-infinity result would give a negative answer
to the width-one infinitude question. -/
@[category API, AMS 11]
theorem escapes_implies_not_widthOneInfinitude (h : EscapesToInfinity) :
    ¬ WidthOneInfinitude := by
  intro hi
  exact hi ((escapes_implies_finite_fibre h 1).subset (fun _ hn => hn.2))

/-- Brocard--Ramanujan solutions give diameter-two factorizations.
Thus proving escape to infinity also controls this neighboring open problem. -/
@[category API, AMS 11]
theorem brocard_implies_width_two {n b : ℕ} (hb : 2 ≤ b)
    (heq : n.factorial + 1 = b ^ 2) : HasWidth n 2 := by
  have hbase : b - 1 + 2 = b + 1 := by omega
  have hprod : (b - 1) * (b + 1) = n.factorial := by
    have hsub : b - 1 + 1 = b := by omega
    nlinarith
  refine ⟨by omega, b - 1, {b - 1, b + 1}, ?_, by simp, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hbase] <;> omega
  · simp [hbase]
  · rw [Finset.prod_pair (by omega)]
    exact hprod

/-- Every Brocard--Ramanujan solution gives the upper bound two. -/
@[category API, AMS 11]
theorem brocard_implies_f_le_two {n b : ℕ} (hb : 2 ≤ b)
    (heq : n.factorial + 1 = b ^ 2) : f n ≤ 2 :=
  f_le_of_hasWidth (brocard_implies_width_two hb heq)

end Erdos393
