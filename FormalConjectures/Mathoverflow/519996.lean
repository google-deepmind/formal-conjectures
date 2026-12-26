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
# Mathoverflow 519996

Let $A$ be a finite set of integers greater than $1$, and let $T(A)$ be the set of elements
$a \in A$ that divide the least common multiple of $A \setminus \{a\}$. For consecutive primes
$p < q$, applying $T$ twice to the integers strictly between $p$ and $q$ is conjectured to give
the empty set.

*References:*
- [mathoverflow/519996](https://mathoverflow.net/questions/519996), asked by user
  [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow519996

/-- The elements of $A$ that divide the least common multiple of the remaining elements. -/
def T (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a => a ∣ (A.erase a).lcm id

/-- For consecutive primes $p < q$, applying $T$ twice to the integers strictly between them
leaves the empty set. -/
@[category research open, AMS 11]
theorem mathoverflow_519996 :
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
      T (T (Finset.Ioo p q)) = ∅ := by
  sorry

@[category test, AMS 11]
theorem example_1327 : T (Finset.Ioo 1327 1361) = {1330, 1360} ∧
    T ({1330, 1360} : Finset ℕ) = ∅ := by
  decide +kernel

end Mathoverflow519996
