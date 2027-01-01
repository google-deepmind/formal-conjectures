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
# Mathoverflow 508509

Let $p$ be a prime and $1 < a < p - 1$. The known pairs $(a, p)$ such that the multiplicative 
order of $a$ modulo $p^2$ is 5 are $(3, 11), (9, 11),$ and $(58, 131)$.
The question asks whether there are any additional such pairs.

*References:*
- [mathoverflow/508509](https://mathoverflow.net/questions/508509), asked by user
  [*William Hu*](https://mathoverflow.net/users/516087/william-hu).
-/

@[expose] public section

namespace Mathoverflow508509

/-- Are there any further pairs $(a, p)$ with $p$ prime, $1 < a < p - 1$, and multiplicative
order of $a$ modulo $p^2$ equal to $5$, besides $(3, 11)$, $(9, 11)$ and $(58, 131)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_508509 :
    ∃ a p : ℕ, Nat.Prime p ∧ 1 < a ∧ a + 1 < p ∧
      orderOf (a : ZMod (p ^ 2)) = 5 ∧
      (a, p) ∉ ({(3, 11), (9, 11), (58, 131)} : Set (ℕ × ℕ)) := by
  sorry

/-- The known pair $(3, 11)$: the multiplicative order of $3$ modulo $121$ is $5$. -/
@[category test, AMS 11]
theorem test_known_pair :
    orderOf (3 : ZMod (11 ^ 2)) = 5 := by
  have h5 : (3 : ZMod (11 ^ 2)) ^ 5 = 1 := by decide
  have hdvd : orderOf (3 : ZMod (11 ^ 2)) ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  rcases (Nat.dvd_prime (by norm_num)).mp hdvd with h | h
  · exfalso
    have h1 : (3 : ZMod (11 ^ 2)) = 1 := orderOf_eq_one_iff.mp h
    exact absurd h1 (by decide)
  · exact h

end Mathoverflow508509
