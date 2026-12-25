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
# Number of integers $0 < k < n$ such that $(k + 1)^{\phi(n - k)} + k$ is prime

For $n \ge 1$, $a(n)$ counts the integers $0 < k < n$ for which $(k + 1)^{\phi(n - k)} + k$ is
prime, where $\phi$ is Euler's totient function.

*References:*
- [A234360](https://oeis.org/A234360)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
-/

@[expose] public section

namespace OeisA234360

/--
Number of integers $0 < k < n$ such that $(k + 1)^{\phi(n - k)} + k$ is prime,
where $\phi$ is Euler's totient function.
-/
def a (n : ℕ) : ℕ :=
  (Finset.filter (fun k =>
    Nat.Prime ((k + 1) ^ (n - k).totient + k)
  ) (Finset.Ico 1 n)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide

/--
Conjecture (i): $a(n) > 0$ for all $n > 1$.

Disproved: $a(4722) = 0$, that is, $(k + 1)^{\phi(4722 - k)} + k$ is composite for every
$0 < k < 4722$. This is the least counterexample. A Lean proof of this statement, depending only
on the standard axioms, is at [oeis-a234360](https://github.com/DevSingh05/oeis-a234360).
-/
@[category research solved, AMS 11]
theorem conjecture_1 : ¬ ∀ n : ℕ, 1 < n → 0 < a n := by
  sorry

/--
Conjecture (i): For any $n > 5$ there is a positive integer $k < n$ with
$(k + 1)^{\phi(n - k) / 2} - k$ prime.

Disproved for $n = 1408$ in the OEIS Open project, see T. Adamczewski, OEIS Open: How many
conjectures can language models turn into theorems?,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000005"]
theorem conjecture_2 :
    ¬ ∀ n : ℕ, 5 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + k) ^ 2 = (k + 1) ^ (n - k).totient := by
  sorry

/--
Conjecture (ii): If $n > 1$, then $k(k + 1)^{\phi(n - k)} + 1$ is prime for some $0 < k < n$.

Disproved: for $n = 7588$ the number $k(k + 1)^{\phi(n - k)} + 1$ is composite for every
$0 < k < n$. This is the least counterexample. A Lean proof of this statement, depending only on
the standard axioms, is at [oeis-a234360](https://github.com/DevSingh05/oeis-a234360).
-/
@[category research solved, AMS 11]
theorem conjecture_3 :
    ¬ ∀ n : ℕ, 1 < n →
      ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  sorry

/--
Conjecture (ii): If $n > 3$, then $k(k + 1)^{\phi(n - k) / 2} - 1$ is prime for some $0 < k < n$.

Disproved: for $n = 3998$ the number $k(k + 1)^{\phi(n - k) / 2} - 1$ is composite for every
$0 < k < n - 2$, and for $k = n - 2, n - 1$ (where $\phi(n - k) = 1$) the right-hand side below is
not a perfect square. This is the least counterexample. A Lean proof of this statement, depending
only on the standard axioms, is at [oeis-a234360](https://github.com/DevSingh05/oeis-a234360).
-/
@[category research solved, AMS 11]
theorem conjecture_4 :
    ¬ ∀ n : ℕ, 3 < n →
      ∃ k, 0 < k ∧ k < n ∧
        ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient := by
  sorry

end OeisA234360
