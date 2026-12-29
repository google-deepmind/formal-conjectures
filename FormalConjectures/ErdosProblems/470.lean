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
# Erdős Problem 470

*References:*
- [erdosproblems.com/470](https://www.erdosproblems.com/470)
- [Ia15] Iannucci, D. E., *On primitive weird numbers of the form $2^k p q$*.
  [arXiv:1504.02761](https://arxiv.org/abs/1504.02761) (2015).
-/

@[expose] public section

namespace Erdos470

/--
Primitive weird numbers are weird numbers such that no proper divisor of $n$ are weird.
-/
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

/--
The abundancy index is the sum of the divisors of $n$ divided by $n$.
-/
def AbundancyIndex (n : ℕ) : ℚ := (∑ d ∈ n.divisors, d) / n

/--
Are there any odd weird numbers?
-/
@[category research open, question, AMS 11]
theorem erdos_470.parts.i : ∃ n : ℕ, n.Weird ∧ Odd n := by
  sorry

/--
Are there infinitely many primitive weird numbers?
-/
@[category research open, question, AMS 11]
theorem erdos_470.parts.ii : Set.Infinite {n | PrimitiveWeird n} := by
  sorry

/--
Benkoski and Erdős [BeEr74](https://mathscinet.ams.org/mathscinet/relay-station?mr=347726) proved
that the set of weird numbers has positive density.

`HasPosDensity` is the right reading here, rather than the positive *lower* density that Erdős'
"positive density" usually abbreviates. Their Theorem 5 is stated as "the density of weird
numbers is positive", and they first establish that the density exists at all: "It is clear that
the weird numbers have a density since both the abundant numbers and the pseudoperfect numbers
have a density. (A weird number is abundant and not pseudoperfect.)" The work in the paper goes
into showing that density is not `0`.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.weird_pos_density : {n : ℕ | n.Weird}.HasPosDensity := by
  sorry

/--
The smallest weird number is 70.
-/
@[category textbook, AMS 11]
theorem erdos_470.variants.smallest_weird_eq_70 : (∀ n < 70, ¬n.Weird) ∧ (70).Weird := by
  refine ⟨?_, Nat.weird_seventy⟩
  rintro n hn ⟨ha, hnp⟩
  unfold Nat.Abundant at ha
  apply hnp
  -- For non-abundant `n`, `ha` is contradictory; for each abundant `n < 70`, exhibit an explicit
  -- subset of its proper divisors summing to `n` (so `n` is pseudoperfect, hence not weird).
  interval_cases n <;>
    first
    | exact absurd ha (by decide)
    | exact ⟨by decide, ({2, 4, 6} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({3, 6, 9} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({1, 4, 5, 10} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({4, 8, 12} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({5, 10, 15} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({6, 12, 18} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({2, 8, 10, 20} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({7, 14, 21} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({8, 16, 24} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({9, 18, 27} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({2, 4, 8, 14, 28} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({10, 20, 30} : Finset ℕ), by decide, by decide⟩
    | exact ⟨by decide, ({11, 22, 33} : Finset ℕ), by decide, by decide⟩

/--
Melfi [Me15](https://mathscinet.ams.org/mathscinet/relay-station?mr=3276337) has proved that there
are infinitely many primitive weird numbers, conditional on the fact that
$p_{n+1} - p_n < \frac{1}{10} \sqrt{p_n}$ for all large $n$, which in turn would follow from
well-known conjectures concerning prime gaps.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.prime_gap_imp_inf_prim_weird :
    (∀ᶠ n in Filter.atTop, primeGap n < √ (n.nth Nat.Prime) / 10) →
      Set.Infinite {n | PrimitiveWeird n} := by
  sorry

/--
Fang [Fa22](https://arxiv.org/abs/2207.12906) has shown there are no odd weird numbers below $10^{21}$.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.odd_weird_10_pow_21 : ∀ n < 10 ^ 21, Odd n → ¬n.Weird := by
  sorry

/--
Liddy and Riedl [LiRi18](https://ideaexchange.uakron.edu/honors_research_projects/728/) have shown
that an odd weird number must have at least 6 prime divisors.
-/
@[category research solved, AMS 11]
theorem erdos_470.variants.odd_weird_prime_div :
    ∀ n : ℕ, Odd n → n.Weird → 6 ≤ {m | m ∈ n.divisors ∧ m.Prime}.ncard := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
If there are no odd weird numbers then every weird number has abundancy index < 4.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/HowieHwong/lean-erdos-proofs/blob/40216cfee225ec5c9f122a48703e671a9f47db90/Erdos/P470.lean#L88"]
theorem erdos_470.variants.abundancy_index :
    (∀ n : ℕ, n.Weird → ¬Odd n) → ∀ n, n.Weird → AbundancyIndex n < 4 := by
  sorry

/--
Primitive weird numbers of the form $2^k p q$. Let $k \ge 1$, $M = 2^{k+1} - 1$ and let
$p \ne q$ be primes greater than $2^{k+1}$. Then $2^k p q$ is primitive weird if and only if
$(p - M)(q - M) < M(M + 1)$ and $M(M + 1) - (p - M)(q - M)$ is not of the form
$c_0 + c_1 p + c_2 q$ with $0 \le c_i \le M$.

This reformulates the argument of [Ia15, §§2–3]. Let $n = 2^k p q$ and $a = \sigma(n) - 2n$.
By [Ia15, (2)], $a = M(M + 1) - (p - M)(q - M)$, so the first condition says that $n$ is
abundant. The second condition says that $a$ is not a sum of distinct proper divisors of $n$,
so $n$ is not pseudoperfect. By [Ia15, (1)], it is equivalent to the test
$pq \ne r + sp + tq$ for $0 \le r, s, t \le M$ in [Ia15, §3], with $r = M - c_0$,
$s = M - c_1$ and $t = M - c_2$. A weird number of this form is always primitive [Ia15, §1].

The hypothesis on $p$ and $q$ loses no weird numbers. By [Ia15, (4)], if $p < q$ and
$2^k p q$ is weird, then $p > M$.

Melfi's construction behind `erdos_470.variants.prime_gap_imp_inf_prim_weird` produces
primitive weird numbers of this form.
-/
@[category textbook, AMS 11,
  formal_proof using lean4 at "https://github.com/kevin132046-ui/erdos-470-lean/blob/c6f9bb1da76647e420037aecb5cf21279f2fcb8c/Erdos470TwoPowPQ.lean#L452"]
theorem erdos_470.variants.two_pow_mul_prime_mul_prime_iff {k p q : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpk : 2 ^ (k + 1) < p) (hqk : 2 ^ (k + 1) < q) :
    PrimitiveWeird (2 ^ k * p * q) ↔
      (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1)) < (2 ^ (k + 1) - 1) * 2 ^ (k + 1) ∧
      ¬ ∃ c₀ c₁ c₂, c₀ ≤ 2 ^ (k + 1) - 1 ∧ c₁ ≤ 2 ^ (k + 1) - 1 ∧ c₂ ≤ 2 ^ (k + 1) - 1 ∧
        (2 ^ (k + 1) - 1) * 2 ^ (k + 1) - (p - (2 ^ (k + 1) - 1)) * (q - (2 ^ (k + 1) - 1))
          = c₀ + c₁ * p + c₂ * q := by
  sorry

end Erdos470
