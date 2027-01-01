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
# Erdős Problem 650

*References:*
- [erdosproblems.com/650](https://www.erdosproblems.com/650)
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [Er86c] Erdős, P., *Some problems on number theory*. (1986), 53-67.
- [Er95c] Erdős, Paul, *Some problems in number theory*. Octogon Math. Mag. (1995), 3-5.
- [ErSu59] Erdős, Pál and Surányi, János, *Bemerkungen zu einer Aufgabe eines mathematischen
  Wettbewerbs*. Mat. Lapok (1959), 39-48.
- [VLT26] W. Van Doorn, Y. Li, and Q. Tang, *Optimal bounds for an Erdős problem on matching
  integers to distinct multiples*. arXiv:2603.28636 (2026).
-/

@[expose] public section

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

set_option linter.style.formal_proof_palomar false in
/--
Let $f(m)$ be such that if $A\subseteq \{1,\ldots,N\}$ has $\lvert A\rvert=m$ then every interval
in $[1,\infty)$ of length $2N$ contains $\geq f(m)$ many distinct integers $b_1,\ldots,b_r$ where
each $b_i$ is divisible by some $a_i\in A$, where $a_1,\ldots,a_r$ are distinct.

Estimate $f(m)$.

GPT 5.4 Pro (prompted by He, Li, and Tang) proved $f(m)\leq \lceil 2\sqrt{m}\rceil$. A
corresponding lower bound was given by GPT 5.4 Pro and Aristotle; it is now known (see the paper
of van Doorn, Li, and Tang [VLT26]) that
$$f(m) = \min(m, \lceil 2\sqrt{m}\rceil)$$
for all $m$.

This was formalized in Lean by van Doorn using Aristotle.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
"https://github.com/Woett/Lean-files/blob/main/ErdosProblem650.lean"]
theorem erdos_650.parts.i (m : ℕ) : f m = min m ⌈2 * Real.sqrt m⌉₊ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Let $f(m)$ be such that if $A\subseteq \{1,\ldots,N\}$ has $\lvert A\rvert=m$ then every interval
in $[1,\infty)$ of length $2N$ contains $\geq f(m)$ many distinct integers $b_1,\ldots,b_r$ where
each $b_i$ is divisible by some $a_i\in A$, where $a_1,\ldots,a_r$ are distinct.

In particular is it true that $f(m)\leq \sqrt{m}$?

GPT 5.4 Pro (prompted by He, Li, and Tang) proved $f(m)\leq \lceil 2\sqrt{m}\rceil$. A
corresponding lower bound was given by GPT 5.4 Pro and Aristotle; it is now known (see the paper
of van Doorn, Li, and Tang [VLT26]) that
$$f(m) = \min(m, \lceil 2\sqrt{m}\rceil)$$
for all $m$.

This was formalized in Lean by van Doorn using Aristotle.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
"https://github.com/Woett/Lean-files/blob/main/ErdosProblem650.lean"]
theorem erdos_650.parts.ii : ¬ ∀ m : ℕ, (f m : ℝ) ≤ Real.sqrt m := by
  sorry

/--
Erdős and Surányi [ErSu59] proved that $f(m)\geq\sqrt{m}$.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000087"]
theorem erdos_650.variants.erdos_suranyi (m : ℕ) : Real.sqrt m ≤ (f m : ℝ) := by
  sorry

/--
Erdős and Selfridge proved (see [Er78] and [Er86c]) that $f(m^2)\leq 2m$, which implies
$f(m)\leq 2\lceil \sqrt{m}\rceil$ for all $m$.
-/
@[category research solved, AMS 5 11]
theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  sorry

/-- A matching of $r$ distinct labels to distinct multiples in an open window of width $w$. -/
def WindowMatching (A : Finset ℕ) (r w : ℕ) (x : ℝ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + (w : ℝ))) ∧
    (∀ i, a i ∣ b i)

/-- For integral width, checking integer starts suffices for all real starts. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/formal-conjectures/blob/0031898760e42e37bea001a286094c58fb63c269/FormalConjectures/ErdosProblems/650.lean#L116"]
theorem windowMatching_real_iff_nat (A : Finset ℕ) (r w : ℕ) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, 1 ≤ x → WindowMatching A r w (x : ℝ) := by
  sorry

/-- For a fixed set of labels, only one period of starting points needs to be checked.
Any positive common multiple of the labels can serve as the period. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/formal-conjectures/blob/0031898760e42e37bea001a286094c58fb63c269/FormalConjectures/ErdosProblems/650.lean#L138"]
theorem windowMatching_real_iff_finite (A : Finset ℕ) (r w period : ℕ)
    (hperiod : 0 < period) (hd : ∀ a ∈ A, a ∣ period) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 period → WindowMatching A r w (x : ℝ) := by
  sorry

/-- The least common multiple of the positive labels gives a finite test with no choice of period. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/formal-conjectures/blob/0031898760e42e37bea001a286094c58fb63c269/FormalConjectures/ErdosProblems/650.lean#L173"]
theorem windowMatching_real_iff_lcm (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r w (x : ℝ) := by
  sorry

/-- The real-window definition of `f` can be tested on a finite set of starts for each label set. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/formal-conjectures/blob/0031898760e42e37bea001a286094c58fb63c269/FormalConjectures/ErdosProblems/650.lean#L183"]
theorem f_eq_sSup_finite_starts (m : ℕ) :
    f m = sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r (2 * N) (x : ℝ)} := by
  sorry

/-- Only the first start and starts at a multiple of a label need to be tested. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/formal-conjectures/blob/0031898760e42e37bea001a286094c58fb63c269/FormalConjectures/ErdosProblems/650.lean#L202"]
theorem windowMatching_real_iff_event_starts (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) →
        (x = 1 ∨ ∃ a ∈ A, a ∣ x) → WindowMatching A r w (x : ℝ) := by
  sorry

/-- At width $2N$, it suffices to test the first start and multiples of labels
with fewer than $r-1$ remaining multiples and no replacement at the entering endpoint.
If all $r-1$ remaining multiples of a departing label are occupied, another label
can move off this grid and free a witness. -/
@[category API, AMS 5 11,
  formal_proof using lean4 at
  "https://github.com/Svyable/erdos-650/blob/4190bc0b1a00dc754a4525d22a9f281ca7900280/research/critical-starts/Bridge.lean#L105"]
theorem windowMatching_real_iff_sparse (A : Finset ℕ) (r N : ℕ)
    (ha : A ⊆ Finset.Icc 1 N) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r (2 * N) x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) →
        (x = 1 ∨ ∃ d ∈ A, d ∣ x ∧ 2 * N ≤ d * (r - 1) ∧ ¬ d ∣ 2 * N - 1) →
          WindowMatching A r (2 * N) x := by
  sorry

end Erdos650
