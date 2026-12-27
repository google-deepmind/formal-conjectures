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
# Mathoverflow 337674: Quasiperfect numbers and radicals of divisor sums

Let $\sigma(n)$ be the sum of the positive divisors of $n$, and let $\operatorname{rad}(m)$ be
the product of the distinct prime divisors of $m$, with $\operatorname{rad}(1)=1$.
The source conjectures that $n\ge 1$ is quasiperfect, that is $\sigma(n)=2n+1$, if and only if
$\operatorname{rad}(\sigma(n))=\operatorname{rad}(2n+1)$, and asks whether this conjecture has a
counterexample. Since $\sigma(n)=2n+1$ implies the equality of radicals, a counterexample is an
integer $n\ge 1$ with $\operatorname{rad}(\sigma(n))=\operatorname{rad}(2n+1)$ but
$\sigma(n)\ne 2n+1$.
It also conjectures that no integer $n>2$ satisfies both this equation and
$\operatorname{rad}(\sigma(n)-1)=\operatorname{rad}(2n)$.

*References:*
- [mathoverflow/337674](https://mathoverflow.net/questions/337674).
- Asked by [*user142929*](https://mathoverflow.net/users/142929/user142929).
-/

@[expose] public section

namespace Mathoverflow337674

/-- Is there a counterexample to the conjecture that $n\ge 1$ is quasiperfect, that is
$\sigma(n)=2n+1$, if and only if
$\operatorname{rad}(\sigma(n))=\operatorname{rad}(2n+1)$? Equivalently, does there exist an
integer $n\ge 1$ with $\operatorname{rad}(\sigma(n))=\operatorname{rad}(2n+1)$ and
$\sigma(n)\ne 2n+1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_337674 :
    ∃ n : ℕ, 1 ≤ n ∧
      UniqueFactorizationMonoid.radical (ArithmeticFunction.sigma 1 n) =
        UniqueFactorizationMonoid.radical (2 * n + 1) ∧
      ArithmeticFunction.sigma 1 n ≠ 2 * n + 1 := by
  sorry

/-- There is no integer $n>2$ satisfying both
$\operatorname{rad}(\sigma(n))=\operatorname{rad}(2n+1)$ and
$\operatorname{rad}(\sigma(n)-1)=\operatorname{rad}(2n)$. -/
@[category research open, AMS 11]
theorem mathoverflow_337674.variants.system :
    ¬ ∃ n : ℕ, 2 < n ∧
      UniqueFactorizationMonoid.radical (ArithmeticFunction.sigma 1 n) =
        UniqueFactorizationMonoid.radical (2 * n + 1) ∧
      UniqueFactorizationMonoid.radical (ArithmeticFunction.sigma 1 n - 1) =
        UniqueFactorizationMonoid.radical (2 * n) := by
  sorry

end Mathoverflow337674
