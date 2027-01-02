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
# Elliott–Halberstam conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Elliott%E2%80%93Halberstam_conjecture)
- [EH68] Elliott, Peter D. T. A. and Halberstam, Heini, *A conjecture in prime number
  theory*, Symposia Mathematica, Vol. IV (INDAM, Rome, 1968/69), 59–72.
- [FG89] Friedlander, John and Granville, Andrew, *Limitations to the equi-distribution of
  primes I*, Ann. of Math. (2) 129 (1989), no. 2, 363–382.
- [Ma15] Maynard, James, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), no. 1, 383–413.
-/

@[expose] public section

namespace ElliottHalberstamConjecture

/--
The error term
$$E(x; q) = \max_{\gcd(a,q)=1} \left|\pi(x;q,a) - \frac{\pi(x)}{\varphi(q)}\right|,$$
measuring the deviation of the primes in the arithmetic progressions modulo $q$ from
uniform distribution among the $\varphi(q)$ coprime residue classes.
-/
noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(x.primeCountingMod q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|

/--
The Elliott–Halberstam conjecture: for every $\theta < 1$ and $A > 0$ there exists a
constant $C > 0$ such that
$$\sum_{1 \le q \le x^{\theta}} E(x; q) \le \frac{C x}{\log^A x}$$
for all $x > 2$.
-/
@[category research open, AMS 11]
theorem elliott_halberstam (θ : ℝ) (hθ : θ < 1) (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A := by
  sorry

/--
The Bombieri–Vinogradov theorem: the Elliott–Halberstam conjecture holds for every
$\theta < 1/2$. This result may be regarded as an averaged form of the generalized
Riemann hypothesis.
-/
@[category research solved, AMS 11]
theorem elliott_halberstam.variants.bombieri_vinogradov (θ : ℝ) (hθ : θ < 1 / 2) (A : ℝ)
    (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A := by
  sorry

/--
The Elliott–Halberstam conjecture fails at the endpoint $\theta = 1$, as shown by
Friedlander and Granville [FG89].
-/
@[category research solved, AMS 11]
theorem elliott_halberstam.variants.friedlander_granville :
    ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 x, E x q ≤ C * x / Real.log x ^ A := by
  sorry

/-- The Elliott–Halberstam conjecture ($\theta < 1$) implies the Bombieri–Vinogradov theorem
($\theta < 1/2$). -/
@[category test, AMS 11]
theorem elliott_halberstam.test.implies_bombieri_vinogradov
    (hEH : type_of% elliott_halberstam) :
    type_of% elliott_halberstam.variants.bombieri_vinogradov :=
  fun θ hθ A hA => hEH θ (by linarith) A hA

/-- A finite shift tuple $H \subset \mathbb{N}$ is *admissible* if for every prime $p$, its image
modulo $p$ omits at least one residue class. -/
def IsAdmissibleConstellation (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p

/-- The diameter-$12$ constellation $\{0, 2, 6, 8, 12\}$ ($k = 5$) is admissible across all primes
$p \in \mathbb{N}$. -/
@[category API, AMS 11]
theorem isAdmissibleConstellation_five_tuple_twelve :
    IsAdmissibleConstellation ({0, 2, 6, 8, 12} : Finset ℕ) := by
  intro p hp
  by_cases hle : p ≤ 5
  · have h2 := hp.two_le; revert hp; interval_cases p <;> decide
  · calc (({0, 2, 6, 8, 12} : Finset ℕ).image (· % p)).card
        ≤ ({0, 2, 6, 8, 12} : Finset ℕ).card := Finset.card_image_le
      _ = 5 := by decide
      _ < p := by omega

/-- **Maynard's Conditional Admissible $5$-Tuple Theorem** [Ma15, Theorem 1.3 and Proposition 4.3]:
assuming the Elliott–Halberstam conjecture, every admissible shift tuple $H$ with $|H| \ge 5$
contains at least two primes in $n + H$ for infinitely many $n \in \mathbb{N}$. -/
@[category research solved, AMS 11]
theorem elliott_halberstam.variants.maynard_admissible_five_tuple
    (hEH : type_of% elliott_halberstam) (H : Finset ℕ)
    (hadm : IsAdmissibleConstellation H) (hcard : 5 ≤ H.card) :
    {n : ℕ | 2 ≤ (H.filter fun h => (n + h).Prime).card}.Infinite := by
  sorry

/-- **Maynard's Conditional Bounded Prime Gaps of Diameter $12$** [Ma15, Theorem 1.2]: assuming the
Elliott–Halberstam conjecture, $\liminf_{n \to \infty} (p_{n+1} - p_n) \le 12$, i.e. infinitely
many primes $p$ are followed by another prime within $p + 12$. -/
@[category research solved, AMS 11]
theorem elliott_halberstam.variants.bounded_prime_gaps_twelve
    (hEH : type_of% elliott_halberstam) :
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 12}.Infinite := by
  sorry

/-- Specializing `maynard_admissible_five_tuple` to the admissible diameter-$12$ constellation
$\{0, 2, 6, 8, 12\}$ yields `bounded_prime_gaps_twelve`. -/
@[category test, AMS 11]
theorem elliott_halberstam.test.bounded_prime_gaps_twelve_of_maynard
    (hMay : type_of% elliott_halberstam.variants.maynard_admissible_five_tuple) :
    type_of% elliott_halberstam.variants.bounded_prime_gaps_twelve := by
  intro hEH
  let H : Finset ℕ := {0, 2, 6, 8, 12}
  have hcard : 5 ≤ H.card := by decide
  have hinf := hMay hEH H isAdmissibleConstellation_five_tuple_twelve hcard
  have hex : ∀ M : ℕ, ∃ p : ℕ,
      (p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 12) ∧ M < p := by
    intro M
    have hne : ({n : ℕ | 2 ≤ (H.filter fun h => (n + h).Prime).card} \
        (Finset.range (M + 1) : Set ℕ)).Nonempty :=
      (hinf.sdiff (Finset.finite_toSet (Finset.range (M + 1)))).nonempty
    obtain ⟨n, hnS, hnR⟩ := hne
    have hn_gt : M < n := by
      have hnot : n ∉ Finset.range (M + 1) := hnR
      rw [Finset.mem_range] at hnot
      omega
    have h1lt : 1 < (H.filter fun h => (n + h).Prime).card := by
      have h2 : 2 ≤ (H.filter fun h => (n + h).Prime).card := hnS
      omega
    obtain ⟨h1, hh1, h2, hh2, hne12⟩ := Finset.one_lt_card.mp h1lt
    obtain ⟨hh1H, hp1⟩ := Finset.mem_filter.mp hh1
    obtain ⟨hh2H, hp2⟩ := Finset.mem_filter.mp hh2
    have hle1 : h1 ≤ 12 := by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh1H
      omega
    have hle2 : h2 ≤ 12 := by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh2H
      omega
    rcases lt_trichotomy h1 h2 with hlt | heq | hgt
    · refine ⟨n + h1, ⟨hp1, n + h2, hp2, by omega, by omega⟩, by omega⟩
    · exact absurd heq hne12
    · refine ⟨n + h2, ⟨hp2, n + h1, hp1, by omega, by omega⟩, by omega⟩
  by_contra hnot_inf
  have hfin : {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 12}.Finite :=
    Set.not_infinite.mp hnot_inf
  obtain ⟨p, hpT, hgt⟩ := hex (hfin.toFinset.sup id)
  have hle : p ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hpT)
  omega

end ElliottHalberstamConjecture
