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
# Newman's Conjecture

*References:*
References for Newman's Conjecture, Erdős' conjecture related to problem 1106 and the Erdős–Ivić
conjecture.
- [Wikipedia](https://en.wikipedia.org/wiki/Newman%27s_conjecture)
- [MathWorld](https://mathworld.wolfram.com/NewmansConjecture.html)
- [arXiv:0008140](https://arxiv.org/abs/math/0008140)
- [Ne60] Newman, Morris, _Periodicity Modulo m and Divisibility Properties of the Partition Function_. Transactions of the American Mathematical Society, vol. 97, no. 2, 1960, pp. 225–36.
-/

@[expose] public section

namespace NewmanConjecture

/--
Newman's Conjecture: For each residue class $r$ of any positive integer $m$ there are
infinitely many nonnegative integers such that $p(n) \equiv r \pmod m$.
-/
@[category research open, AMS 5 11]
theorem newman_conjecture (m r : ℕ) (hr : r < m) :
    {n : ℕ | Nat.partitionNumber n % m = r}.Infinite := by
  sorry

/--
Newman's Conjecture implies the following Erdős' conjecture (related to Problem 1106) [Wikipedia]:
For every prime $m$ there exists some $n$ such that $m ∣ p(n)$.
It was proven by Ono in [arXiv:0008140].
-/
@[category textbook, AMS 5 11]
theorem newman_implies_erdos (m : ℕ) (hm : m.Prime) (P : type_of% newman_conjecture) :
    {n : ℕ | Nat.partitionNumber n % m = (0 : ℕ)}.Nonempty := (P m 0 hm.pos).nonempty

/--
Newman's Conjecture implies Erdős–Ivić conjecture [arXiv:0008140]:
There exist infinitely many primes $m$ such that for some $n > 0, m | p(n)$.
It was proven by A. Schinzel, also stated in [arXiv:0008140].
-/
@[category textbook, AMS 5 11]
theorem newman_implies_erdos_ivic (P : type_of% newman_conjecture) :
    {m : ℕ | m.Prime ∧ ¬ IsEmpty {n : ℕ | Nat.partitionNumber n % m = (0 : ℕ)}}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (Set.finite_coe_iff.mp hfin).bddAbove
  obtain ⟨m, hm_ge, hm_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have hm_le_B : m ≤ B := by
    refine hB ⟨hm_prime, not_isEmpty_iff.mpr ?_⟩
    exact Set.nonempty_coe_sort.mpr <| (P m 0 (hm_prime.pos)).nonempty
  lia

end NewmanConjecture
