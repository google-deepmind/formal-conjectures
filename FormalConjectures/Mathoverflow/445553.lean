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
# Mathoverflow 445553

For a positive integer $n=\prod_i p_i^{n_i}$, define
$$F(n)=\prod_i n_i p_i,$$
where the product runs over the distinct prime factors of $n$. Thus $F(1)=1$.
Consider triples of positive integers $(a,b,c)$ with $\gcd(a,b)=1$, $a+b=c$, and
$$c>F(abc).$$
Since $F(n)\ge\operatorname{rad}(n)$, these form a subset of the $abc$ triples.
Are there infinitely many such triples?

*References:*
- [mathoverflow/445553](https://mathoverflow.net/questions/445553), asked by user
  [*Olivier Rozier*](https://mathoverflow.net/users/71250/olivier-rozier).
-/

@[expose] public section

namespace Mathoverflow445553

/-- The function $F(n)=\prod_{p\mid n}v_p(n)\,p$, for positive integers $n$. -/
def F (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, n.factorization p * p

/-- Are there infinitely many triples of coprime positive integers $(a,b,c)$ with $a+b=c$ and
$c>F(abc)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_445553 :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.1 + t.2.1 = t.2.2 ∧ F (t.1 * t.2.1 * t.2.2) < t.2.2}.Infinite := by
  sorry

/-- The triple $(1,239^2,2\cdot 13^4)$ satisfies the conditions. -/
@[category test, AMS 11]
theorem mathoverflow_445553.test_example :
    1 + 239 ^ 2 = 2 * 13 ^ 4 ∧ Nat.Coprime 1 (239 ^ 2) ∧
      F (1 * 239 ^ 2 * (2 * 13 ^ 4)) < 2 * 13 ^ 4 := by
  have h2 : Nat.Prime 2 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h239 : Nat.Prime 239 := by norm_num
  have hf : (1 * 239 ^ 2 * (2 * 13 ^ 4) : ℕ).factorization =
      Finsupp.single 239 2 + (Finsupp.single 2 1 + Finsupp.single 13 4) := by
    rw [one_mul, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      h239.factorization_pow, h2.factorization, h13.factorization_pow]
  have hs : (1 * 239 ^ 2 * (2 * 13 ^ 4) : ℕ).primeFactors = {2, 13, 239} := by
    rw [← Nat.support_factorization, hf]
    ext p
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  refine ⟨by norm_num, by simp, ?_⟩
  rw [F, hs, hf]
  norm_num [Finsupp.single_apply]

end Mathoverflow445553
