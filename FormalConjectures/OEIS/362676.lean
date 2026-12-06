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
# $\sum_{k=0}^{n} 4^{n-k} \binom{n}{k} \binom{n-1}{k} \binom{2k}{k}$

The sequence is
$$a(n) = \sum_{k=0}^{n} 4^{n-k} \binom{n}{k} \binom{n-1}{k} \binom{2k}{k}.$$
It comes from a modification of an identity for the Franel numbers (A000172).

*References:*
- [A362676](https://oeis.org/A362676), Peter Bala, 2023.
-/

@[expose] public section

namespace OeisA362676

/-- $a(n) = \sum_{k=0}^{n} 4^{n-k} \binom{n}{k} \binom{n-1}{k} \binom{2k}{k}$. At $n = 0$ the
factor $\binom{-1}{0} = 1$ is `Nat.choose 0 0 = 1`, with the same value. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), 4 ^ (n - k) * n.choose k * (n - 1).choose k * (2 * k).choose k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 32 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 328 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3840 := by
  decide

/--
"The Franel numbers satisfy the supercongruences u(n*p^r) == u(n*p^(r-1)) (mod p^(3*r)) for all
primes p >= 5 and positive integers n and r. We conjecture that the present sequence satisfies
the same supercongruences."
- Peter Bala, Jul 03 2023.

Proved by Wentao Li, with AI assistance, by the methods of Coster, Straub and
Osburn–Sahu–Straub.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000003"]
theorem conjecture {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OeisA362676

end
