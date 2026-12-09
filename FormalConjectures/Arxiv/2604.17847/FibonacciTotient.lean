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
# Sophie Germain primes and the totient of Fibonacci numbers

For a prime `q`, let `π(q)` be the Pisano period of `q` and let `S(q)` be the set of residue classes
`r` modulo `π(q)` such that `q ∣ φ(F_m)` for every `m ≡ r (mod π(q))`. Here `z(p)` is the rank of
apparition of `p`, the least `k > 0` with `p ∣ F_k`. The paper shows that if a prime `p ≡ 1 (mod q)`
has `z(p) ∣ π(q)`, then `S(q)` is nonempty, and conjectures the converse. It verifies the converse
for all `q ≤ 50000`.

*Reference:* [arxiv/2604.17847](https://arxiv.org/abs/2604.17847)
**Sophie Germain Primes and the Totient of Fibonacci Numbers**
by *Aradhya Goel*
-/

@[expose] public section

namespace Arxiv.«2604.17847»

open Nat

/-- The Pisano period of `n`: the least `k > 0` with `F_k ≡ 0` and `F_{k+1} ≡ 1 (mod n)`. -/
noncomputable def pisanoPeriod (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ fib k ≡ 0 [MOD n] ∧ fib (k + 1) ≡ 1 [MOD n]}

/-- The rank of apparition of `p`: the least `k > 0` with `p ∣ F_k`. -/
noncomputable def rankOfApparition (p : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ p ∣ fib k}

/-- The residue classes `r` modulo `π(q)` such that `q ∣ φ(F_m)` for every `m > 0` with
`m ≡ r (mod π(q))`. -/
def totientClasses (q : ℕ) : Set ℕ :=
  {r | r < pisanoPeriod q ∧ ∀ m, 0 < m → m % pisanoPeriod q = r → q ∣ φ (fib m)}

/-- If `S(q)` is nonempty for a prime `q`, then some prime `p ≡ 1 (mod q)` has `z(p) ∣ π(q)`. -/
@[category research open, AMS 11]
theorem exists_prime_rankOfApparition_dvd_pisanoPeriod (q : ℕ) (hq : q.Prime)
    (hS : (totientClasses q).Nonempty) :
    ∃ p, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p ∣ pisanoPeriod q := by
  sorry

end Arxiv.«2604.17847»
