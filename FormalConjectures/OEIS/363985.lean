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
# $\sum_{k=0}^{n} (-4)^{n-k} \binom{n}{k} \binom{2n+k}{k} \binom{2k}{k}$

The sequence is
$$a(n) = \sum_{k=0}^{n} (-4)^{n-k} \binom{n}{k} \binom{2n+k}{k} \binom{2k}{k}.$$
It comes from a modification of an identity for the Franel numbers (A000172).

*References:*
- [A363985](https://oeis.org/A363985), Peter Bala, 2023.
-/

@[expose] public section

namespace OeisA363985

/-- $a(n) = \sum_{k=0}^{n} (-4)^{n-k} \binom{n}{k} \binom{2n+k}{k} \binom{2k}{k}$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * ((2 * n + k).choose k : ℤ) * ((2 * k).choose k : ℤ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 26 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 272 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3418 := by
  decide

/-- Bala's $u_m(n) = \sum_{k=0}^{n} (-4)^{n-k} \binom{n}{k} \binom{mn+k}{k} \binom{2k}{k}$ for
$m \in \mathbb{Z}$. The binomial $\binom{mn+k}{k}$ is the polynomial one (`Ring.choose`), so it
is defined for negative $m$. -/
def b (m : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4) ^ (n - k) * (n.choose k : ℤ) * Ring.choose (m * n + k) k * ((2 * k).choose k : ℤ)

@[category test, AMS 11]
theorem b_two : b 2 = a := by
  funext n
  unfold a b
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (2 : ℤ) * n + k = ((2 * n + k : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]

/--
"The Franel numbers satisfy the supercongruences u(n*p^r) == u(n*p^(r-1)) (mod p^(3*r)) for all
primes p >= 5 and positive integers n and r. We conjecture that the present sequence satisfies
the same supercongruences."
- Peter Bala, Jul 02 2023.

Proved by Wentao Li, with AI assistance, by the methods of Coster, Straub and
Osburn–Sahu–Straub.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000003"]
theorem conjecture {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

/--
"More generally, define two families of sequences {u_m(n): n >= 0} and {v_m(n): n >= 0},
depending on an integer parameter m, by u_m(n) = Sum_{k = 0..n}
(-4)^(n-k)*binomial(n,k)*binomial(m*n + k,k)*binomial(2*k,k) and v_m(n) = Sum_{k = 0..n}
(-4)^(n-k)*binomial(n,k)*binomial(m*n + 2*k,2*k)*binomial(2*k,k). In this notation, the Franel
numbers A000172 = v_1. Note that u_0(n) = v_0(n) = (-1)^n*binomial(2*n,n). We conjecture that,
for all m in Z, the sequences u_m and v_m satisfy the above supercongruences."
- Peter Bala, Jul 02 2023.

This theorem states the conjecture for the family $u_m$ only.

Proved by Wentao Li, with AI assistance, by the methods of Coster, Straub and
Osburn–Sahu–Straub.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000003"]
theorem conjecture_u (m : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n r : ℕ} (hn : 0 < n)
    (hr : 0 < r) : b m (n * p ^ r) ≡ b m (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OeisA363985

end
