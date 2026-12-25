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
# Primes of the form $p \cdot 2^k + 1$ with $p$ prime

OEIS A074781 lists the primes of the form $p \cdot 2^k + 1$ where $p$ is prime and $k \ge 0$,
beginning with $3, 5, 7, 11, 13, 17, 23, 29, 41, \dots$. Equivalently, these are the primes $q$
such that $(q - 1) / \operatorname{gpf}(q - 1)$ is a power of $2$, where
$\operatorname{gpf}$ denotes the greatest prime factor. Paul Erdős asked whether there are
infinitely many such primes.

*References:*
- [A074781](https://oeis.org/A074781)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004.
-/

@[expose] public section

namespace OeisA74781

/-- A prime of the form $p \cdot 2^k + 1$ with $p$ prime. -/
def IsErdosPrime (q : ℕ) : Prop :=
  q.Prime ∧ ∃ p k : ℕ, p.Prime ∧ q = p * 2 ^ k + 1

/-- $3 = 2 \cdot 2^0 + 1$. -/
@[category test, AMS 11]
theorem three_mem : IsErdosPrime 3 :=
  ⟨by norm_num, 2, 0, by norm_num, by norm_num⟩

/-- $5 = 2 \cdot 2^1 + 1$. -/
@[category test, AMS 11]
theorem five_mem : IsErdosPrime 5 :=
  ⟨by norm_num, 2, 1, by norm_num, by norm_num⟩

/-- $7 = 3 \cdot 2^1 + 1$. -/
@[category test, AMS 11]
theorem seven_mem : IsErdosPrime 7 :=
  ⟨by norm_num, 3, 1, by norm_num, by norm_num⟩

/-- $11 = 5 \cdot 2^1 + 1$. -/
@[category test, AMS 11]
theorem eleven_mem : IsErdosPrime 11 :=
  ⟨by norm_num, 5, 1, by norm_num, by norm_num⟩

/-- $13 = 3 \cdot 2^2 + 1$. -/
@[category test, AMS 11]
theorem thirteen_mem : IsErdosPrime 13 :=
  ⟨by norm_num, 3, 2, by norm_num, by norm_num⟩

/-- $23 = 11 \cdot 2^1 + 1$. -/
@[category test, AMS 11]
theorem twenty_three_mem : IsErdosPrime 23 :=
  ⟨by norm_num, 11, 1, by norm_num, by norm_num⟩

/-- $9$ is not prime, hence not a term, even though $9 = 2 \cdot 2^2 + 1$. -/
@[category test, AMS 11]
theorem nine_not_mem : ¬ IsErdosPrime 9 := by
  rintro ⟨h, -⟩
  norm_num at h

/--
Erdős's question: are there infinitely many primes of the form $p \cdot 2^k + 1$ with $p$ prime?
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {q : ℕ | IsErdosPrime q} := by
  sorry

end OeisA74781
