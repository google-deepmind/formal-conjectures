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
# Rowland-style prime-generating recurrence

The sequence is defined by $a(1) = 2$ and for $n \ge 2$:
$a(n) = a(n-1) + \gcd(n, a(n-1))$ if $n$ is even, and
$a(n) = a(n-1) + \gcd(n-2, a(n-1))$ if $n$ is odd.

*References:*
- [A166944](https://oeis.org/A166944)
- E. S. Rowland, "A natural prime-generating recurrence", *J. Integer Sequences* **11** (2008),
  Article 08.2.8.
- V. Shevelev, "An infinite set of generators of primes based on the Rowland idea and
  conjectures concerning twin primes", arXiv preprint
  [arXiv:0910.4676](https://arxiv.org/abs/0910.4676) [math.NT], 2009.-/

@[expose] public section

namespace OeisA166944

/-- Defining recurrence for $a(n)$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let prev := a (n + 1)
    let idx := n + 2
    if idx % 2 = 0 then prev + Nat.gcd idx prev
    else prev + Nat.gcd (idx - 2) prev

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by decide

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 9 := by decide

/-- The difference sequence $d(n) = a(n) - a(n-1)$ for $n \ge 2$. -/
def d (n : ℕ) : ℕ := a n - a (n - 1)

/-- A prime $p$ is the greater of a twin prime pair if $p$ and $p - 2$ are both prime. -/
def IsGreaterTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p - 2).Prime

/--
A value $R$ is a difference record if there exists $n \ge 2$ such that $d(n) = R$ and $R$
is strictly larger than all previous differences $d(k)$ for $2 \le k < n$.-/
def IsDifferenceRecord (R : ℕ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ d n = R ∧ ∀ k : ℕ, 2 ≤ k → k < n → d k < R

/--
Conjecture: Every record of differences $a(n)-a(n-1)$ more than 5 is the greater of twin primes
(A006512).-/
@[category research open, AMS 11]
theorem conjecture (R : ℕ) (hR : 5 < R) (hrec : IsDifferenceRecord R) :
    IsGreaterTwinPrime R := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A local form of the mechanism of Shevelev [arXiv:0911.5478](https://arxiv.org/abs/0911.5478), who
derives the conjecture from the unproved observation that the last stretch before each main
increment contains no other increment. Let $n_0 \ge 1$ be an index with $a(n_0) = n_0 + 1 + u$,
$u$ odd, $u \ge 5$ and $n_0 < u + 4$, and let $n_1$ be the first index after $n_0$ with
$d(n_1) > 1$. If $(n_1 - n_0)^2 > 4(u + 2)$, then $d(n_1) = u + 2$, $n_1 = u + 4$, and $d(n_1)$
is the greater of a pair of twin primes.-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/QuantQJ/a166944-lean/blob/de95a7f29f70a3fe4a5621f39541a43427faecd6/FormalConjecturesVariant.lean#L59"]
theorem conjecture.variants.twin_of_gap {n₀ n₁ u : ℕ} (h₀ : 1 ≤ n₀)
    (hval : a n₀ = n₀ + 1 + u) (hodd : Odd u) (hu : 5 ≤ u) (hroom : n₀ < u + 4)
    (hlt : n₀ < n₁) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) (hjump : 1 < d n₁)
    (hgap : 4 * (u + 2) < (n₁ - n₀) ^ 2) :
    d n₁ = u + 2 ∧ n₁ = u + 4 ∧ IsGreaterTwinPrime (d n₁) := by
  sorry

end OeisA166944
