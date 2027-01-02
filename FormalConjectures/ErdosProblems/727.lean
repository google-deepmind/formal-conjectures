/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 727

*References:*
- [erdosproblems.com/727](https://www.erdosproblems.com/727)
- [Lan26] Johan Land, *A carry-counting approach to the k = 3 case of Erdős Problem 727* (2026).
  https://github.com/beetree/math_erdos_727/tree/2c0f2bbbbba46f82011a232233bd0c852c197439
- [Dai26] Tianyue Dai, *On the factorial divisibility problem of Erdős, Graham, Ruzsa and Straus*
  (2026). https://github.com/Timony2008/erdos-727/tree/a5c2dfbca4469cabffe22538d72760ff7800abdf
- [Ban26] Rahil Banthia, *Runs of central binomial coefficients with the same prime divisors*
  (2026). https://github.com/anotb/central-binomial-runs/releases/tag/v1.0.0
-/

@[expose] public section

open scoped Nat

namespace Erdos727

/--
Let $k ≥ 2$. Does $((n+k)!)^2∣(2n)!$ hold for infinitely many $n$?

Tianyue Dai [Dai26] proved this for every $k ≥ 2$. Rahil Banthia [Ban26] showed that
the set of such $n$ has positive lower density in every arithmetic progression.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000124&version=1"]
theorem erdos_727 : ∀ k ≥ 2,
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} := by
  sorry

/--
Let $k = 2$. Does $((n+k)!)^2∣(2n)!$ hold for infinitely many n?

Johan Land [Lan26] proved the case $k = 3$, which also implies this case.
-/
@[category research solved, question, AMS 11]
theorem erdos_727.variants.k_2 :
    letI k := 2
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} := by
  exact erdos_727 2 le_rfl

/--
Balakran proved this holds for $k = 1$.

Let $k = 1$. Does $((n+k)!)^2∣(2n)!$ for infinitely many $n$?
-/
@[category research solved, question, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000040&version=1"]
theorem erdos_727.variants.k_1 :
    letI k := 1
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  sorry

/--
Erdős, Graham, Ruzsa, and Straus observe that the method of Balakran can be further used to prove
that there are infinitely many $n$ such that $(n+k)!(n+1)!∣(2n)!$
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000040&version=1"]
theorem erdos_727.variants.k_1_2 (k : ℕ) (hk : 2 ≤ k) :
    Set.Infinite {n : ℕ |
      (Nat.factorial (n + k)) * (Nat.factorial (n + 1)) ∣ Nat.factorial (2 * n)} := by
  sorry

end Erdos727
