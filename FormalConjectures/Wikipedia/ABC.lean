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
# *abc* conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)
- [Ba04] A. Baker, *Experiments on the $abc$-conjecture*, Publ. Math. Debrecen **65** (2004),
  no. 3–4, 253–260.
- [StYu01] C. L. Stewart and K. Yu, *On the $abc$ conjecture, II*, Duke Math. J. **108** (2001),
  no. 1, 169–181.
- [Wa15] M. Waldschmidt, *Lecture on the $abc$ conjecture and some of its consequences*,
  in *Mathematics in the 21st Century*, Springer Proc. Math. Stat. **98**, Springer (2015),
  211–230.
- [ChShSi19] K. C. Chim, T. N. Shorey and S. B. Sinha, *On Baker's explicit $abc$-conjecture*,
  Publ. Math. Debrecen **94** (2019), no. 3–4, 435–453.
-/

@[expose] public section

namespace ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

@[category test, AMS 11]
theorem radical_16 : radical 16 = 2 := by
  have : Nat.primeFactors 16 = {2} := by
    rw [show 16 = 2 ^ 4 by decide, Nat.primeFactors_pow]
    · norm_num
    · decide
  norm_num [radical, this]

@[category test, AMS 11]
theorem radical_2 : radical 2 = 2 := by
  rw [radical, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton, id]

@[category test, AMS 11]
theorem radical_17 : radical 17 = 17 := by
  rw [radical, Nat.Prime.primeFactors (by norm_num), Finset.prod_singleton, id]

@[category test, AMS 11]
theorem radical_12 : radical 12 = 6 := by
  rw [radical, show 12 = 2^2 * 3 by rfl, Nat.primeFactors_mul (by norm_num)
    (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers, with `a + b = c`, such that `c > rad(abc)^(1+ε)`
-/
@[category research open, AMS 11]
theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  sorry

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.
-/
@[category research open, AMS 11]
theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  sorry

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
@[category research open, AMS 11]
theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  sorry

/--
**Baker's explicit $abc$ conjecture, with an unspecified constant** [Ba04, Conjecture 2]:
there is an absolute constant `K` such that for all coprime positive integers `a`, `b` with
`a + b = c`,
$$c < K \cdot N \frac{(\log N)^{\omega}}{\omega!},$$
where $N = \operatorname{rad}(abc)$ and $\omega$ is the number of distinct primes dividing `abc`.

Coprimality of `a` and `b` implies that `a`, `b` and `c` are pairwise coprime.
-/
@[category research open, AMS 11]
theorem abc.variants.baker_explicit_exists_constant : ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) < K * (radical (a * b * c) : ℝ) *
      (Real.log (radical (a * b * c))) ^ (a * b * c).primeFactors.card /
        (a * b * c).primeFactors.card.factorial := by
  sorry

/--
**Baker's explicit $abc$ conjecture, with $N > 2$**: for all coprime positive integers `a`, `b`
with `a + b = c` and $N = \operatorname{rad}(abc) > 2$,
$$c < \frac{6}{5} \cdot N \frac{(\log N)^{\omega}}{\omega!},$$
where $\omega$ is the number of distinct primes dividing `abc`.

Baker [Ba04, Conjecture 4] states $\max(|a|, |b|, |c|) < \tfrac{6}{5} N (\log N)^\omega / \omega!$
for integers $a$, $b$, $c$ with no common factor and $a + b + c = 0$, with no lower bound on $N$.
Taken literally, that bound fails for $(1, 1, -2)$, which corresponds to $(a, b, c) = (1, 1, 2)$
here (see `abc.variants.baker_explicit_fails_at_one_one_two`). This statement adds $N > 2$, as in
the restatement [ChShSi19, Conjecture 1.2].
-/
@[category research open, AMS 11]
theorem abc.variants.baker_explicit :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 2 < radical (a * b * c) →
    (c : ℝ) < 6 / 5 * (radical (a * b * c) : ℝ) *
      (Real.log (radical (a * b * c))) ^ (a * b * c).primeFactors.card /
        (a * b * c).primeFactors.card.factorial := by
  sorry

/--
The only coprime positive triple $(a, b, c)$ with $a + b = c$ and $\operatorname{rad}(abc) \le 2$
is $(1, 1, 2)$, and it violates the bound of `abc.variants.baker_explicit`. This is why that
statement requires $\operatorname{rad}(abc) > 2$.
-/
@[category test, AMS 11]
theorem abc.variants.baker_explicit_fails_at_one_one_two :
    ¬ ((2 : ℕ) : ℝ) < 6 / 5 * (radical (1 * 1 * 2) : ℝ) *
      (Real.log (radical (1 * 1 * 2))) ^ (1 * 1 * 2).primeFactors.card /
        (1 * 1 * 2).primeFactors.card.factorial := by
  have hr : radical (1 * 1 * 2) = 2 := by
    simpa using radical_2
  have hc : (1 * 1 * 2 : ℕ).primeFactors.card = 1 := by
    simp [Nat.Prime.primeFactors Nat.prime_two]
  rw [hr, hc]
  have := Real.log_two_lt_d9
  push_cast
  norm_num
  linarith

/--
**Stewart–Yu bound** [StYu01]: the $abc$ conjecture is known in an exponential form. There is an
absolute constant `K` such that for all coprime positive integers `a`, `b` with `a + b = c`,
$$\log c < K \cdot \operatorname{rad}(abc)^{1/3} (\log \operatorname{rad}(abc))^3.$$
The $abc$ conjecture predicts a bound of the form $\log c < (1 + \varepsilon) \log
\operatorname{rad}(abc) + O_\varepsilon(1)$.

Baker [Ba04, §2] quotes this bound as
$\log \max(|a|, |b|, |c|) \ll N^{1/3} (\log N)^3$ with an absolute implied constant, and credits
it to Stewart and Yu. Waldschmidt [Wa15, Theorem 1] states it as
$\log c \le \kappa R^{1/3} (\log R)^3$ for $abc$ triples, with $R = \operatorname{rad}(abc)$
and an absolute $\kappa$, citing [StYu01]. The Duke paper itself is not openly available, so we
have not read it. Here the inequality is strict, which is equivalent for an unspecified $K$.
-/
@[category research solved, AMS 11]
theorem abc.variants.stewart_yu : ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    Real.log c < K * (radical (a * b * c) : ℝ) ^ (1 / 3 : ℝ) *
      (Real.log (radical (a * b * c))) ^ 3 := by
  sorry

end ABC
