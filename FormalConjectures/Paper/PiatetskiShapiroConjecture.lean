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
# The Piatetski-Shapiro Prime Number Conjecture

For a real exponent $c > 1$, the **Piatetski-Shapiro sequence** is $\mathcal{N}_c = (\lfloor n^c \rfloor)_{n \ge 1}$,
and a **Piatetski-Shapiro prime** of exponent $c$ is a prime number of the form $\lfloor n^c \rfloor$.

In 1953, Piatetski-Shapiro proved that for $1 < c < \frac{12}{11}$ the prime counting function
$$
  \pi_c(x) = \#\{1 \le n \le x : \lfloor n^c \rfloor \text{ is prime}\}
$$
satisfies the asymptotic formula
$$
  \pi_c(x) \sim \frac{x}{c \log x} \qquad (x \to \infty),
$$
and it is conjectured that this asymptotic (and in particular the infinitude of Piatetski-Shapiro
primes) holds for every $1 < c < 2$. Note that $c < 2$ is sharp, since at $c = 2$ we have
$\lfloor n^2 \rfloor = n^2$, which is never prime.

The admissible range of $c$ has been successively widened, notably to $1 < c < \frac{2817}{2426}$
by Rivat and Sargos (2001), to $1 < c < \frac{243}{205}$ for infinitely many primes by Rivat and
Wu (2001), and to $1 < c < 1.1612\dots$ with an asymptotic formula by Guo, Guo, and Lu (2025/2026),
while the full range $1 < c < 2$ remains open.

*References:*
- [PS53] I. I. Piatetski-Shapiro, *On the distribution of prime numbers in sequences of the form
  $[f(n)]$*, Mat. Sb. (N.S.) 33(75) (1953), 559–566.
- [RS01] J. Rivat and P. Sargos, *Nombres premiers de la forme $\lfloor n^c \rfloor$*, Canad. J.
  Math. 53 (2001), no. 2, 414–433.
- [RW01] J. Rivat and J. Wu, *Prime numbers of the form $[n^c]$*, Glasg. Math. J. 43 (2001),
  no. 2, 237–254.
- [GGL25] L. Guo, V. Z. Guo, and L. Lu, *The Piatetski-Shapiro prime number theorem*,
  arXiv:2505.10391.
-/

@[expose] public section

namespace PiatetskiShapiroConjecture

open Filter Asymptotics

/-- The $n$-th term $\lfloor n^c \rfloor$ of the Piatetski-Shapiro sequence with exponent $c$. -/
noncomputable def piatetskiShapiroSeq (c : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ c⌋₊

/-- The Piatetski-Shapiro prime counting function
$\pi_c(x) = \#\{n \in \mathbb{N} : 1 \le n \le x \text{ and } \lfloor n^c \rfloor \text{ is prime}\}$. -/
noncomputable def piatetskiShapiroPrimeCounting (c : ℝ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n => Nat.Prime (piatetskiShapiroSeq c n)).card

/--
**The Piatetski-Shapiro Prime Number Conjecture** ([PS53]; [GGL25]).

For every real number $c \in (1, 2)$, the Piatetski-Shapiro prime counting function satisfies
$$
  \pi_c(x) \sim \frac{x}{c \log x} \qquad \text{as } x \to \infty.
$$
-/
@[category research open, AMS 11]
theorem piatetski_shapiro_conjecture (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    (fun x : ℝ => (piatetskiShapiroPrimeCounting c x : ℝ)) ~[atTop]
      (fun x : ℝ => x / (c * Real.log x)) := by
  sorry

/--
**Infinitude of Piatetski-Shapiro primes** ([PS53]; [GGL25]).

For every real number $c \in (1, 2)$, there are infinitely many positive integers $n$ such that
$\lfloor n^c \rfloor$ is prime.
-/
@[category research open, AMS 11]
theorem piatetski_shapiro_conjecture.variants.infinitely_many
    (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Nat.Prime (piatetskiShapiroSeq c n)} := by
  sorry

/-- Sanity check: at $c = 1$, the Piatetski-Shapiro sequence is just the identity $n \mapsto n$. -/
@[category test, AMS 11]
theorem piatetskiShapiroSeq_one (n : ℕ) : piatetskiShapiroSeq 1 n = n := by
  simp [piatetskiShapiroSeq]

/-- Sanity check: at $c = 2$, $\lfloor n^2 \rfloor = n^2$ for all $n \in \mathbb{N}$. -/
@[category API, AMS 11]
theorem piatetskiShapiroSeq_two (n : ℕ) : piatetskiShapiroSeq 2 n = n ^ 2 := by
  unfold piatetskiShapiroSeq
  have h : ((n : ℝ) ^ (2 : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  rw [h, Nat.floor_natCast]

/-- Sanity check: at $c = 2$, no term $\lfloor n^2 \rfloor = n^2$ is prime, so $\pi_2(x) = 0$
for all $x \in \mathbb{R}$, showing why the upper bound $c < 2$ is sharp. -/
@[category test, AMS 11]
theorem piatetskiShapiroPrimeCounting_two (x : ℝ) :
    piatetskiShapiroPrimeCounting 2 x = 0 := by
  unfold piatetskiShapiroPrimeCounting
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _
  rw [piatetskiShapiroSeq_two]
  exact Nat.Prime.not_prime_pow (by norm_num)

/-- Sanity check: for any $c > 1$, the sequence $n \mapsto \lfloor n^c \rfloor$ is strictly
increasing on $n \ge 1$, so distinct indices produce distinct integers. -/
@[category test, AMS 11]
theorem piatetskiShapiroSeq_strictMono_of_one_lt {c : ℝ} (hc : 1 < c) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    piatetskiShapiroSeq c m < piatetskiShapiroSeq c n := by
  unfold piatetskiShapiroSeq
  have hstep : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ c + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ c := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < (k + 1 : ℝ) := by linarith
    have hc1 : (0 : ℝ) < c - 1 := by linarith
    have hpow_le : (k : ℝ) ^ (c - 1) ≤ (k + 1 : ℝ) ^ (c - 1) :=
      Real.rpow_le_rpow hk_pos.le hlt.le hc1.le
    have hge_one : (1 : ℝ) ≤ (k : ℝ) ^ (c - 1) :=
      Real.one_le_rpow hk_ge_one hc1.le
    have hsplit1 : (k : ℝ) ^ c = (k : ℝ) * (k : ℝ) ^ (c - 1) := by
      conv_lhs => rw [show c = 1 + (c - 1) by ring]
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    have hsplit2 : ((k + 1 : ℕ) : ℝ) ^ c = (k + 1 : ℝ) * (k + 1 : ℝ) ^ (c - 1) := by
      push_cast
      conv_lhs => rw [show c = 1 + (c - 1) by ring]
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [hsplit1, hsplit2]
    nlinarith
  have hdiff : (m : ℝ) ^ c + 1 ≤ (n : ℝ) ^ c := by
    have h1 := hstep m hm
    have hm1_le_n : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have h2 : ((m + 1 : ℕ) : ℝ) ^ c ≤ (n : ℝ) ^ c :=
      Real.rpow_le_rpow (by positivity) hm1_le_n (by linarith)
    linarith
  have hnonneg : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg m) c
  have hlt_floor : ⌊(m : ℝ) ^ c⌋₊ + 1 ≤ ⌊(n : ℝ) ^ c⌋₊ := by
    rw [Nat.le_floor_iff (by linarith)]
    push_cast
    have := Nat.floor_le hnonneg
    linarith
  omega

/-- Sanity check: $\pi_c(x)$ is monotone in $x$. -/
@[category test, AMS 11]
theorem piatetskiShapiroPrimeCounting_mono (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    piatetskiShapiroPrimeCounting c x ≤ piatetskiShapiroPrimeCounting c y := by
  unfold piatetskiShapiroPrimeCounting
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Sanity check: for $c = 3/2$, the term at $n = 2$ is $\lfloor 2^{3/2} \rfloor = 2$, which is
prime. -/
@[category test, AMS 11]
theorem piatetskiShapiroSeq_three_halves_two :
    piatetskiShapiroSeq (3 / 2) 2 = 2 ∧ Nat.Prime (piatetskiShapiroSeq (3 / 2) 2) := by
  have hval : piatetskiShapiroSeq (3 / 2) 2 = 2 := by
    unfold piatetskiShapiroSeq
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    · have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
  exact ⟨hval, by rw [hval]; exact Nat.prime_two⟩

end PiatetskiShapiroConjecture
