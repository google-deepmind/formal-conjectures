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
# Erdős Problem 1163

*References:*
- [erdosproblems.com/1163](https://www.erdosproblems.com/1163)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999), Problem 5.74.
- [Pe26] Ryan Pettry (Plasma AI), *Erdős Problem 1163: the law of uniform subgroup orders*.
  [Lean](https://github.com/plasma-ai/erdos-1163/tree/2ab8c143282e1bd8b0487968a7ecc90e951d66dd)
  (2026). The definitions and statements below are adapted from this project.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace Erdos1163

/-- The proportion of subgroups of $S_n$ satisfying $P$. Conjugate subgroups count separately. -/
noncomputable def fraction (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} : ℝ) /
    Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- The odd part of the order is $1$ for even $n$ and $3$ for odd $n$. -/
def goodOrder (n order : ℕ) : Prop :=
  ∃ k : ℕ, order = (if n % 2 = 0 then 1 else 3) * 2 ^ k

/-- Centering term for the exponent of $2$ in the subgroup order. -/
noncomputable def exponentCenter (n : ℕ) (r : ℝ) : ℝ :=
  3 * ((n / 2 : ℕ) : ℝ) / 4 + r ^ 2 / 24 - r / 8

/--
Describe (by statistical means) the arithmetic structure of the orders of subgroups of $S_n$.

Erdős and Turán [Va99] leave the sampling rule unspecified. For a uniformly chosen subgroup
of $S_n$, [Pe26] shows that with probability tending to one its order is a power of $2$
for even $n$ and three times a power of $2$ for odd $n$.
-/
@[category research solved, AMS 20 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000046"]
theorem erdos_1163 :
    Tendsto (fun n => fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 1) := by
  sorry

/-- With probability tending to one, the prime divisors of the order of a uniformly chosen
subgroup of $S_n$ are exactly $\{2\}$ for even $n$ and $\{2,3\}$ for odd $n$ [Pe26]. -/
@[category research solved, AMS 20 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000046"]
theorem erdos_1163.variants.prime_factors :
    Tendsto (fun n => fraction n (fun H =>
      (Nat.card H).primeFactors = if n % 2 = 0 then {2} else {2, 3})) atTop (𝓝 1) := by
  sorry

/-- For a uniformly chosen subgroup $H$ of $S_n$, the exponent of $2$ in $|H|$ converges
in distribution to a standard normal after centering by $\frac{3}{4}\lfloor n/2\rfloor +
r_n^2/24-r_n/8$ and scaling by $r_n/\sqrt{24}$. Here $r_n$ is the positive solution of
$\lfloor n/2\rfloor = r_n/2 + r_n^2/3 + r_n^4/96$ for $n\geq 2$ [Pe26]. -/
@[category research solved, AMS 20 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000046"]
theorem erdos_1163.variants.exponent_gaussian :
    ∃ r : ℕ → ℝ, (∀ n ≥ 2, 0 < r n) ∧
      (∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n) ^ 2 / 3 + (r n) ^ 4 / 96) ∧
      ∀ t : ℝ, Tendsto (fun n => fraction n (fun H =>
        (((Nat.card H).factorization 2 : ℝ) - exponentCenter n (r n)) /
          (r n / Real.sqrt 24) ≤ t))
        atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  sorry

end Erdos1163
