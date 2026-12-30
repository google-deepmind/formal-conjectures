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
# Mathoverflow 403391

A twin Mersenne exponent pair is a pair of twin primes $(p, p+2)$ such that both
$2^p - 1$ and $2^{p+2} - 1$ are prime. Such a pair is isolated if neither of the adjacent pairs
$(p-2, p)$ and $(p+2, p+4)$ is a twin Mersenne exponent pair. It is conjectured that $(17,19)$
is the largest twin Mersenne exponent pair and the only isolated one.

*References:*
- [mathoverflow/403391](https://mathoverflow.net/questions/403391), asked by user
  [*Liang Li*](https://mathoverflow.net/users/361853/liang-li).
-/

@[expose] public section

namespace Mathoverflow403391

/-- The pair $(p, p+2)$ consists of twin primes, both of which are exponents of Mersenne
primes. -/
def IsTwinMersenneExponentPair (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (mersenne p).Prime ∧ (mersenne (p + 2)).Prime

/-- A twin Mersenne exponent pair is isolated if it shares no exponent with another such pair. -/
def IsIsolated (p : ℕ) : Prop :=
  IsTwinMersenneExponentPair p ∧
    ¬ (∃ q : ℕ, q + 2 = p ∧ IsTwinMersenneExponentPair q) ∧
    ¬ IsTwinMersenneExponentPair (p + 2)

/-- The pair $(17,19)$ is the largest twin Mersenne exponent pair and the only isolated one. -/
@[category research open, AMS 11]
theorem mathoverflow_403391 :
    (∀ p : ℕ, IsTwinMersenneExponentPair p → p ≤ 17) ∧
      ∀ p : ℕ, IsIsolated p ↔ p = 17 := by
  sorry

@[category test, AMS 11]
theorem example_three : IsTwinMersenneExponentPair 3 ∧ IsTwinMersenneExponentPair 5 := by
  unfold IsTwinMersenneExponentPair mersenne
  norm_num

end Mathoverflow403391
