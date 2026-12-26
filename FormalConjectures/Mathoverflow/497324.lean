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
# Mathoverflow 497324

There are infinitely many primes $q$ such that
$$\gcd(\operatorname{ord}_q(2),\operatorname{ord}_q(3))=1,$$
where $\operatorname{ord}_q(a)$ is the multiplicative order of $a$ modulo $q$.
We restrict to primes $q>3$, for which both $2$ and $3$ are nonzero modulo $q$; this does not
affect the infinitude.

*References:*
- [mathoverflow/497324](https://mathoverflow.net/questions/497324), asked by user
  [*mathematician123*](https://mathoverflow.net/users/558153/mathematician123).
- [A344202](https://oeis.org/A344202)
-/

@[expose] public section

namespace Mathoverflow497324

/-- There are infinitely many primes $q>3$ such that the multiplicative orders of $2$ and $3$
modulo $q$ are coprime. -/
@[category research open, AMS 11]
theorem mathoverflow_497324 :
    {q : ℕ | q.Prime ∧ 3 < q ∧
      Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))}.Infinite := by
  sorry

end Mathoverflow497324
