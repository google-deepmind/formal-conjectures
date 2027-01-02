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
# OEIS A351458

It is conjectured that $1$ is the only odd number $k$ satisfying
$k \cdot \gcd(\sigma(k), \text{A276086}(k)) = \sigma(k) \cdot \gcd(k, \text{A276086}(k))$,
where $\text{A276086}$ is the primorial base exp-function and $\sigma(k)$ is the sum of
divisors of $k$.

*References:*
- [OEIS A351458](https://oeis.org/A351458)
-/

@[expose] public section

namespace OeisA351458

/-- Auxiliary function for the primorial base exp-function (OEIS A276086).
Recursively computes $\prod p_i^{d_i}$ where $d_i$ are the primorial base digits of $n$. -/
noncomputable def primorialExpAux (i n fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 1
  | fuel' + 1 =>
    if n = 0 then 1
    else
      let p := Nat.nth Nat.Prime i
      p ^ (n % p) * primorialExpAux (i + 1) (n / p) fuel'

/-- The primorial base exp-function $\text{A276086}(n)$. -/
noncomputable def primorialExp (n : ℕ) : ℕ :=
  primorialExpAux 0 n (n + 1)

/-- The sum of divisors function $\sigma(n)$. -/
def sigma (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- Condition for a number $k$ to belong to OEIS A351458:
$k \cdot \gcd(\sigma(k), \text{A276086}(k)) = \sigma(k) \cdot \gcd(k, \text{A276086}(k))$. -/
def isA351458 (k : ℕ) : Prop :=
  k * Nat.gcd (sigma k) (primorialExp k) = sigma k * Nat.gcd k (primorialExp k)

/-- It is conjectured that $1$ is the only odd term in OEIS A351458. -/
@[category research open, AMS 11]
theorem oeis_A351458_odd_terms :
    ∀ k : ℕ, Odd k → isA351458 k → k = 1 := by
  sorry

end OeisA351458
