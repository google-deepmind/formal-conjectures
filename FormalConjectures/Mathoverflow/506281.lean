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
public import FormalConjectures.ErdosProblems.«470»

/-!
# Mathoverflow 506281

A positive integer is weird if it is abundant and cannot be expressed as a sum of distinct proper
divisors. It is primitive weird if it is weird and has no proper divisor that is weird.
Does there exist an odd prime $p$ such that $p^3\mid n$ for some primitive weird number $n$?

Weird numbers divisible by the cube of an odd prime are known, for example $70p^3$ for primes
$p\ge 149$, but these are not primitive.

*References:*
- [mathoverflow/506281](https://mathoverflow.net/questions/506281), asked by user
  [*G. Melfi*](https://mathoverflow.net/users/117920/g-melfi).
- [mathoverflow/505954](https://mathoverflow.net/questions/505954)
- [A273815](https://oeis.org/A273815)
-/

@[expose] public section

namespace Mathoverflow506281

/-- Is there a primitive weird number divisible by the cube of an odd prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_506281 :
    ∃ p n : ℕ, p.Prime ∧ Odd p ∧ Erdos470.PrimitiveWeird n ∧ p ^ 3 ∣ n := by
  sorry

/-- The number $70$ is a primitive weird number. -/
@[category test, AMS 11]
theorem mathoverflow_506281.test_70 : Erdos470.PrimitiveWeird 70 := by
  refine ⟨Erdos470.erdos_470.variants.smallest_weird_eq_70.2, ?_⟩
  intro d hd
  exact Erdos470.erdos_470.variants.smallest_weird_eq_70.1 d (Nat.mem_properDivisors.mp hd).2

end Mathoverflow506281
