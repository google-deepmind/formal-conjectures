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
# Erdős Problem 535

*References:*
- [erdosproblems.com/535](https://www.erdosproblems.com/535)
- [Er64] P. Erdős, _On a problem in elementary number theory and a combinatorial problem_. Math.
  Comp. (1964), 644–646.
- [AbHa70] H. L. Abbott and D. Hanson, _An extremal problem in number theory_. Bull. London Math.
  Soc. (1970), 324–326.
- [Er73] P. Erdős, _Problems and results on combinatorial number theory_, in
  *A Survey of Combinatorial Theory*, North-Holland, 1973.
- [SKC26] H. Sunder, S. Kumrawat, and K. Cheri, *Equal pairwise greatest common divisors and
  sunflowers* (2026), [Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/535?order=newest).
- [OAI26] OpenAI, [*An exponential bound for sunflowers*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) (2026).
- [Ki26] K. Kitamura, *Erdős 535 — An upper bound for sets avoiding equal pairwise GCDs*
  (2026), [Lean formalization](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/tree/e98df24dbb6033eaf4ba4e90153ed12931607a04).
-/

@[expose] public section

open ArithmeticFunction
open Filter Real
open scoped omega Omega

namespace Erdos535

/-- No `r`-subset has constant pairwise GCD with coprime quotients. -/
def NoConstantPairwiseGcdCoprimeSubsets (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r →
    ¬ (∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1)

/--
All elements of `A` are positive and have exactly `k` prime factors,
counted with multiplicity.

Erdős [Er73] explains that Abbott pointed out the ordinary sunflower conjecture
does not seem to suffice for Problem 535; the corrected stronger auxiliary
statement uses $Ω$, not $ω$.
-/
def AllBigOmega (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ a ∧ Ω a = k

/-- `f r N` is the maximum size of a subset `A ⊆ {1,…,N}` such that no `r`-element
subset of `A` has constant pairwise GCD. -/
noncomputable def f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}

set_option linter.style.formal_proof_palomar false in
/--
Let $r \geq 3$, and let $f_r(N)$ denote the size of the largest subset of $\{1,\ldots,N\}$
such that no subset of size $r$ has the same pairwise greatest common divisor between all
elements. Erdős [Er64] proved that $f_3(N) > N^{c/\log\log N}$ for some constant $c > 0$, and
conjectured a matching upper bound. In equation (7), Erdős [Er64] sketched the reduction to an
exponential sunflower bound. The Lean proof [Ki26] uses the prime-power layers described in
[SKC26], fixing the small-prime valuations before applying OpenAI's fixed-petal exponential
sunflower theorem [OAI26].

See also [536].
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L19-L24"]
theorem erdos_535 : ∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The case $r = 3$ asks for $f_3(N) \leq N^{c/\log\log N}$ for some $c > 0$ and all
sufficiently large $N$, as in [Er73, equation (4.1)]. It follows by taking $r = 3$ in
the general bound proved in [Ki26].
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L26-L30"]
theorem erdos_535.variants.first_open_case : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f 3 N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) := by
  sorry

/-- Erdős [Er64] proved that $f_r(N) \leq N^{3/4+o(1)}$ for all $r \geq 3$. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_535.variants.erdos_upper_bound {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  sorry

/-- Erdős [Er64] proved that $f_3(N) > N^{c/\log\log N}$ for some constant $c > 0$. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_535.variants.lower_bound : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (c / log (log (N : ℝ))) ≤ (f 3 N : ℝ) := by
  sorry

/-- Abbott and Hanson [AbHa70] improved Erdős's upper bound to $f_r(N) \leq N^{1/2+o(1)}$
for all $r \geq 3$. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_535.variants.abbott_hanson {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Erdős [Er73] records that Abbott pointed out the ordinary sunflower conjecture
does not seem to suffice here. The stronger auxiliary conjecture uses $Ω(n)=k$,
i.e. prime factors counted with multiplicity; this stronger statement would imply
the conjectured upper bound for $f_r(N)$.

For [Er73, equation (4.3)], [Ki26] applies [OAI26] to two copies of the prime-power
layers, tagging the second copy with the full prime valuation. The tags force each
quotient to be coprime to the common GCD.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L32-L40"]
theorem erdos_535.variants.sunflower_strong {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k := by
  sorry

/--
For the stronger $Ω(n)=k$ variant above, the Erdős–Rado method gives the weaker
bound $c_r^k \cdot k!$; see Erdős [Er73].
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_535.variants.sunflower_erdos_rado {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k * (Nat.factorial k) := by
  sorry

end Erdos535
