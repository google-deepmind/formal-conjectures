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
# Erdős Problem 307

*Reference:* [erdosproblems.com/307](https://www.erdosproblems.com/307)
-/

@[expose] public section

namespace Erdos307

open scoped Finset

/--
Are there two finite set of primes $P$ and $Q$ such that

$$
1 = \left( \sum_{p \in P} \frac{1}{p} \right) \left( \sum_{q \in Q} \frac{1}{q} \right)
$$
?

Asked by Barbeau [Ba76].

[Ba76] Barbeau, E. J., _Computer challenge corner: Problem 477: A brute force program._
-/
@[category research open, question, AMS 11]
theorem erdos_307 : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  sorry

/--
Instead of asking for sets of primes, ask only that all elements in the sets be relatively coprime.

Cambie has found several examples when this weakened version is true. For example,
$$
1=\left(1+\frac{1}{5}\right)\left(\frac{1}{2}+\frac{1}{3}\right)
$$
and
$$
1=\left(1+\frac{1}{41}\right)\left(\frac{1}{2}+\frac{1}{3}+\frac{1}{7}\right).
$$
-/
@[category textbook, AMS 5 11]
theorem erdos_307.variants.coprime : ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 < #P ∧ 1 < #Q ∧
    Set.Pairwise P Nat.Coprime ∧ Set.Pairwise Q Nat.Coprime ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  simp only [Finset.mem_inter, not_and]
  use {1, 5}, {2, 3}
  norm_num +decide

/--
Does the weakened coprime version have an example with $1\not\in P\cup Q$? None was known.
Solved in 2026: there is an example with $|Q| = 5$ and $|P| = 968$. It was found and formalised by
AI agents (Claude) in a project run by D. Phillips; see the linked Palomar entry.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000045"]
theorem erdos_307.variants.coprime_one_notMem : ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧
    1 < #P ∧ 1 < #Q ∧ Set.Pairwise P Nat.Coprime ∧ Set.Pairwise Q Nat.Coprime ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A machine-checked **barrier** for Erdős 307 (Bonfioli, 2026): any solution uses at least 60 primes
in total, and if `Q` is nonempty then `(∏_{p ∈ P} p)² ≥ 4·10¹¹²` — i.e. `∏_{p ∈ P} p ≥ 2·10⁵⁶` (and,
by symmetry, the same for `∏ Q`); so no solution lies below a prime-product of `2.09·10⁵⁶`. The full
`sorry`-free proofs are in the linked repository: the left conjunct is `erdos307_sixty`
(`Sixty.lean`), the right is `erdos307_barrier_closed` (`Closed.lean`). Both depend on
`propext, Classical.choice, Quot.sound` and nothing further, and neither uses `native_decide`: the
evaluation of the prime reciprocals is kernel-checked by `decide`.

The cardinality bound is `60`, not the `59` this statement carried previously. `59` is Rosen's bound
and follows from a mass argument alone; reaching `60` requires excluding the `49,961` admissible
`59`-element supports one at a time, which is what `erdos307_sixty` does. Note that the
`60` conjunct does not need `Q.Nonempty`, which is retained only for the product conjunct.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
"https://github.com/ElVec1o/erdos307/blob/9edae5bf4baf6ca96f51ffe1db3aa66347085e83/lean/Erdos307/Sixty.lean#L587"]
theorem erdos_307.barrier {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (hQne : Q.Nonempty)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    60 ≤ #(P ∪ Q) ∧ (4 * 10 ^ 112 : ℚ) ≤ (∏ p ∈ P, (p : ℚ)) ^ 2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
A stronger machine-checked **barrier** (Bonfioli, 2026), closing the 59-prime level: any solution of
Erdős 307 in fact uses at least `60` primes in total. The full `sorry`-free proof is `erdos307_sixty`
in the linked repository (`Sixty.lean` at tag `v1.1.1`); its only non-logical input is a `native_decide`
depth-first search establishing that no admissible 59-prime support survives the Pythagorean
`plus`-value square test, with axioms `propext, Classical.choice, Quot.sound` together with that
`native_decide`.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
"https://github.com/ElVec1o/erdos307/blob/080164a8db2eeb20f65c362894ec93f12448609a/lean/Erdos307/Sixty.lean#L367"]
theorem erdos_307.barrier_sixty {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) :
    60 ≤ #(P ∪ Q) := by
  sorry

end Erdos307
