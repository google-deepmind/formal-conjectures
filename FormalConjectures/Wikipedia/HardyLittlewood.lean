/-
Copyright 2025 The Formal Conjectures Authors.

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
# First and second Hardy–Littlewood conjectures

*References:*
- [First Hardy–Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/First_Hardy%E2%80%93Littlewood_conjecture)
- [Second Hardy–Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture)
- A. Selberg, *On an elementary method in the theory of primes*, Norske Vid. Selsk. Forh.
  Trondhjem **19** (1947), no. 18, 64–67.
- H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134.
- I. Richards, *On the incompatibility of two conjectures concerning primes*, Bull. Amer. Math.
  Soc. **80** (1974), 419–438.
-/

@[expose] public section

open Asymptotics Filter

open scoped Nat.Prime

/-  ## First Hardy-Littlewood Conjecture -/

namespace HardyLittlewood

/--
A prime constellation is a tuple $(p, p + m_1, \dots, p + m_k)$ such that the $m_i$ are
all positive even integers and every entry is a prime number.
-/
def IsPrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  m 0 = 0 ∧ (∀ i ≠ 0, 0 < m i ∧ Even (m i)) ∧ (∀ i, p + m i |>.Prime)

/--
A prime constellation is said to be admissible if its elements do not form a complete
set of residue classes with respect to any prime.
-/
def IsAdmissiblePrimeConstellation {k : ℕ} (m : Fin k.succ → ℕ) (p : ℕ) : Prop :=
  IsPrimeConstellation m p ∧ ∀ (q : ℕ), q.Prime → ¬(fun i => (p + m i : ZMod q)).Surjective

/--
The number of distinct residue classes amongst a tuple $(m_0, \dots, m_k)$ for a prime $q$.
-/
noncomputable def Nat.numResidues (q : ℕ) {k : ℕ} (m : Fin k.succ → ℕ) : ℕ :=
  Set.range (fun i => (m i : ZMod q)) |>.ncard

/--
For a given tuple $(m_1, \dots, m_k)$, this counts number of admissible
prime constellations $(p, p + m_1, \dots, p + m_k)$ where $p \leq n$.
-/
noncomputable def Nat.primeTupleCounting {k : ℕ} (m : Fin k.succ → ℕ) (n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.count (IsAdmissiblePrimeConstellation m) n.succ

/--
The first Hardy–Littlewood conjecture for the tuple $(m_0, m_1, \dots, m_k)$: if $m_0 = 0$,
the $m_i$ ($i \neq 0$) are positive even integers, and the $m_i$ are pairwise distinct, then
$$
  \pi_P(n)\sim C_P\int_2^n\frac{dt}{\log^{k+1}t}.
$$
-/
def FirstHardyLittlewoodConjectureFor {k : ℕ} (m : Fin k.succ → ℕ) : Prop :=
  m 0 = 0 → (∀ i ≠ 0, Even (m i)) → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    π_P ~[atTop] fun n => C * ∫ t in (2)..n, 1 / t.log ^ k.succ

/--
Let $P = (m_1, \dots, m_k)$ be a tuple of distinct positive even integers. Let
$\pi_P(n)$ denote the number of primes $p\leq n$ such that $(p, p + m_1, \dots, p + m_k)$
forms an admissible prime constellation. Let $w(q; m_1, \dots, m_k)$ denote the
number of distinct residues of $0, m_1, \dots, m_k$ modulo $q$, and let
$$
  C_P = 2 ^ k\prod_{\substack{q\ \text{prime} \\ q\geq 3}}
    \frac{1 - \frac{w(q; m_1, \dots, m_k)}{q}}{\left(1 - \frac{1}{q}\right)^{k+1}}.
$$
Then
$$
  \pi_P(n)\sim C_P\int_2^n\frac{dt}{\log^{k+1}t}.
$$
-/
@[category research open, AMS 11]
theorem first_hardy_littlewood_conjecture {k : ℕ} (m : Fin k.succ → ℕ) :
    FirstHardyLittlewoodConjectureFor m := by
  sorry

/-- **Brun–Selberg prime constellation upper bound** (Selberg 1947): for any admissible offset
tuple $(m_0, \dots, m_k)$ with $m_0 = 0$ and pairwise distinct even offsets $m_i > 0$, Selberg's
upper-bound quadratic sieve yields $\pi_P(n) \le C \, \frac{n}{(\log n)^{k+1}}$ for all $n \ge 3$,
matching the order of magnitude predicted by `first_hardy_littlewood_conjecture`. -/
@[category research solved, AMS 11]
theorem selberg_prime_constellation_upper_bound {k : ℕ} (m : Fin k.succ → ℕ)
    (hm0 : m 0 = 0) (heven : ∀ i ≠ 0, 0 < m i ∧ Even (m i)) (hinj : Function.Injective m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (Nat.primeTupleCounting m n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ k.succ := by
  sorry

-- Wikipedia URL: https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture
/-  ## Second Hardy-Littlewood Conjecture -/
def SecondHardyLittlewoodConjectureFor (x y : ℕ) : Prop :=
  π (x + y) ≤ π x + π y

/--
For integers $x, y \geq 2$,
$$
  \pi(x + y) \leq \pi(x) + \pi(y),
$$
where $\pi(z)$ denotes the prime-counting function, giving the number of primes up to
and including $z$.
-/
@[category research open, AMS 11]
theorem second_hardy_littlewood_conjecture {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    SecondHardyLittlewoodConjectureFor x y := by
  sorry

/-- Richards [Ri74] showed that only one of the two Hardy-Littlewood conjectures can be true.

[Ri74] Richards, Ian (1974). _On the Incompatibility of Two Conjectures Concerning Primes_. Bull. Amer. Math. Soc. 80: 419–438.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005"]
theorem not_first_and_secondHardyLittlewoodConjecture :
    (∀ {k : ℕ} (m : Fin k.succ → ℕ), FirstHardyLittlewoodConjectureFor m) →
      ¬(∀ {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y), SecondHardyLittlewoodConjectureFor x y) := by
  sorry

/-- Finite Selberg quadratic-sieve upper bound on the short-interval prime count
$\pi(x + y) - \pi(x)$ appearing in `SecondHardyLittlewoodConjectureFor`: for any sifting support
$D \subseteq [1, x]$ containing $1$ and real weights $w$ with $w(1) = 1$, every prime in
$(x, x + y]$ survives sifting by $D$, bounding $\pi(x + y) - \pi(x)$ by Selberg's quadratic form. -/
@[category API, AMS 11]
theorem primeCounting_add_sub_le_selberg_div (x y : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (h1D : 1 ∈ D) (hpos : ∀ d ∈ D, 0 < d) (hDx : ∀ d ∈ D, d ≤ x) (hw1 : w 1 = 1) :
    ((π (x + y) - π x : ℕ) : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        w d₁ * w d₂ * (((x + y) / Nat.lcm d₁ d₂ - x / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆
      (Finset.range (x + y + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hsdiff : ((Finset.range (x + y + 1)).filter Nat.Prime) \
      ((Finset.range (x + 1)).filter Nat.Prime) = (Finset.Ioc x (x + y)).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨hlt, hp⟩, hnot⟩ => ?_,
      fun ⟨⟨hgt, hle⟩, hp⟩ => ⟨⟨by omega, hp⟩, fun ⟨hlt, _⟩ => by omega⟩⟩
    have hge : ¬ n < x + 1 := fun hxlt => hnot ⟨hxlt, hp⟩
    exact ⟨⟨by omega, by omega⟩, hp⟩
  have hpi_eq : π (x + y) - π x = ((Finset.Ioc x (x + y)).filter Nat.Prime).card := by
    change Nat.count Nat.Prime (x + y + 1) - Nat.count Nat.Prime (x + 1) = _
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      ← Finset.card_sdiff_of_subset hsub, hsdiff]
  have hsift : (Finset.Ioc x (x + y)).filter Nat.Prime ⊆
      (Finset.Ioc x (x + y)).filter (fun n => ∀ d ∈ D, d ∣ n → d = 1) := by
    intro n hn
    obtain ⟨hnIoc, hp⟩ := Finset.mem_filter.mp hn
    have hxn : x < n := (Finset.mem_Ioc.mp hnIoc).1
    refine Finset.mem_filter.mpr ⟨hnIoc, fun d hdD hdn => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hdn with rfl | rfl
    · rfl
    · exact absurd (hDx d hdD) (by omega)
  have hle_nat : π (x + y) - π x ≤
      ((Finset.Ioc x (x + y)).filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)).card := by
    rw [hpi_eq]
    exact Finset.card_le_card hsift
  exact (Nat.cast_le.mpr hle_nat).trans
    (SelbergSieveQuadraticForm.sifted_Ioc_card_le_selberg_div x y D w h1D hpos hw1)

/-- **Montgomery–Vaughan sharp Brun–Titchmarsh inequality** (1973, Theorem 2, equation (1.10),
modulus-one case): established via the large sieve and separate small-interval estimates,
$\pi(x + y) - \pi(x) < \frac{2 y}{\log y}$ holds unconditionally for all integers $x \ge 1$ and
$y \ge 2$ (compare the open bound $\pi(x + y) - \pi(x) \le \pi(y) \sim \frac{y}{\log y}$ in
`second_hardy_littlewood_conjecture`). -/
@[category research solved, AMS 11]
theorem montgomery_vaughan_brun_titchmarsh {x y : ℕ} (hx : 1 ≤ x) (hy : 2 ≤ y) :
    ((π (x + y) - π x : ℕ) : ℝ) < 2 * (y : ℝ) / Real.log y := by
  sorry

end HardyLittlewood
