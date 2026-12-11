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
# Green's Open Problem 25

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.25)
- [ESS89] Erdős, Pál, András Sárközy, and V. T. Sós. "On a conjecture of Roth and some related
  problems I." Irregularities of partitions. Berlin, Heidelberg: Springer Berlin Heidelberg, 1989.
  47-59.
- [Ru04] Ruzsa, Imre Z. "A problem on restricted sumsets." CONTEMPORARY MATHEMATICS 342 (2004):
  245-248.
- [XH26] [Xie, John, and Daniel Huang. "A lower bound for monochromatic sums in Green's Problem 25."](https://doi.org/10.5281/zenodo.24703480)
- [KM24] [Kelley, Zander, and Raghu Meka. "Strong bounds for 3-progressions."](https://arxiv.org/abs/2302.05537v6)
-/

@[expose] public section

open Asymptotics Filter Finset

namespace Green25

/--
For which values of $k$ is the following true: whenever we partition $[N] = A_1 \cup \dots \cup A_k$,
$\left|\bigcup^k_{i=1} (A_i \hat{+} A_i)\right| \geq \frac{1}{10} N$?
-/
def Property25 (k N : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ N ∧
  ∀ P : Finpartition (Icc 1 N), #P.parts = k →
  10 * #(P.parts.biUnion Finset.restrictedSumset) ≥ N

/-- The classical lower-bound scale [ESS89]. -/
noncomputable def bestLower (N : ℕ) : ℝ := Real.log (Real.log N)

/-- The best-known upper bound [ESS89]. -/
noncomputable def bestUpper (N : ℕ) : ℝ := (N : ℝ) / Real.log N

def green_25.answer : Set (ℕ → ℕ) := sorry

/--
For which values of $k$ is the following true: whenever we partition $[N] = A_1 \cup \dots \cup A_k$,
$\left|\bigcup^k_{i=1} (A_i \hat{+} A_i)\right| \geq \frac{1}{10} N$?
-/
@[category research open, question value, AMS 5 11]
theorem green_25 : {k : ℕ → ℕ | ∀ᶠ N in atTop, Property25 (k N) N} = green_25.answer := by
  sorry

noncomputable def green_25.upper.answer : ℕ → ℕ :=
  fun N => Nat.ceil ((N : ℝ) ^ (23 / 40 : ℝ))

/-- We conjecture that the best-known upper bound can be lowered. -/
@[category research solved, question value, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000067&version=1"]
theorem green_25.upper :
    -- Ensure k is a valid partition size
    (∀ᶠ N in atTop, 1 ≤ green_25.upper.answer N ∧ green_25.upper.answer N ≤ N) ∧
    (fun N => (green_25.upper.answer N : ℝ)) =o[atTop] bestUpper ∧
    ¬ ∀ᶠ N in atTop, Property25 (green_25.upper.answer N) N := by
  sorry

noncomputable def green_25.lower.answer : ℕ → ℝ := fun N ↦ Real.log N

/-- The classical lower bound can be raised to $L(N) = \log N$ [XH26].
If $r_3(N)$ is the Roth number, their finite bound gives at least $N - k r_3(N)$ even
monochromatic sums of distinct elements. The quantitative Roth bound [KM24, Theorem 1.2]
then yields the claim for $k = O(\log N)$.

The [Lean formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000005&version=1)
proves the finite inequality unconditionally. Its deduction of the logarithmic lower bound
assumes the Kelley–Meka quantitative Roth bound [KM24, Theorem 1.2]. -/
@[category research solved, question value, AMS 5 11]
theorem green_25.lower :
    (bestLower =o[atTop] green_25.lower.answer) ∧
    (∀ᶠ N in atTop, 1 ≤ green_25.lower.answer N ∧ green_25.lower.answer N ≤ N) ∧
    ∀ k : ℕ → ℕ,
      (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
      ((fun N => (k N : ℝ)) ≪ green_25.lower.answer) →
      ∀ᶠ N in atTop, Property25 (k N) N := by
  sorry

/--
For $k \ll \log \log N$, this is true [Gr24].

NOTE: [ESS89] derive a precise constant for which this is true, but $\ll$ would imply that it works
for any constant. We thus prefer a little-o statement.
 -/
@[category research solved, AMS 5 11]
theorem green_25.variants.lower_ess89 :
  ∀ k : ℕ → ℕ,
    (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧ -- Ensure Property25 is not False due to non-existent partitions
    (fun N => (k N : ℝ)) =o[atTop] bestLower →
    ∀ᶠ N in atTop, Property25 (k N) N := by
  sorry

/--
For $k \gg N / \log N$, it need not be true [Gr24].

We formalize by enforcing a $N / \log N$ growth rate on $k(N)$. This avoids cases like $k(N) = N$
or $N-1$, which produce trivial counter examples with singletons and thus empty restricted sumsets.
-/
@[category research solved, AMS 5 11]
theorem green_25.variants.upper_ess89 :
  ∃ k : ℕ → ℕ,
    (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
    (fun N => (k N : ℝ)) =Θ[atTop] bestUpper ∧
    ¬ ∀ᶠ N in atTop, Property25 (k N) N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For $k(N) = \lceil N^{23/40} \rceil$, it need not be true: for all sufficiently large $N$
there is a partition of $[N]$ into $\lceil N^{23/40} \rceil$ parts with
$\left|\bigcup^k_{i=1} (A_i \hat{+} A_i)\right| < \frac{1}{10} N$.
In particular, the best-known upper bound $N / \log N$ can be lowered.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/green-25-upper-bound/blob/3a54a688dfc4d7b9c8990bbaeb1a124c075454e4/lean/Green25UpperFC.lean#L3043-L3051"]
theorem green_25.variants.upper_pow_23_40 :
    let k : ℕ → ℕ := fun N => Nat.ceil ((N : ℝ) ^ (23 / 40 : ℝ))
    (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
    (fun N => (k N : ℝ)) =o[atTop] bestUpper ∧
    ∀ᶠ N in atTop, ¬ Property25 (k N) N := by
  sorry

end Green25
