/-
Copyright 2027 The Formal Conjectures Authors.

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
# Fibonacci Random Generator and Fourier Analysis

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ethan Bogle, Owen Brass, and Owen Shen.
Origin: [Stanford SURIM
2021](https://surim.stanford.edu/publications/analysis/fibonacci-random-generator-and-fourier-analysis).
Reference: E. Bogle, O. Brass, and O. Shen, *Fibonacci random generator and Fourier analysis*,
Stanford SURIM report (2021).
-/

@[expose] public section

noncomputable section

namespace REUF2F.Bogle2021Fibonacci
open Filter
open Topology
open Finset

/-- **Conjecture 9.12**. For `m, n ≥ 5`, in the `(m - 1) × (n - 1)` array with entries `r * F_j`,
at least `2 / 7` of the entries lie in `[m / 3, 2m / 3]` modulo `m`, and at least `2 / 5` lie in
`[m / 4, 3m / 4]` modulo `m`.

Both inequalities are cross-multiplied to avoid rounding conventions. -/
@[category research open, AMS 11 42]
theorem conjecture_9_12_fibonacci_array_middle_intervals
    (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    2 * ((m - 1) * (n - 1)) ≤
        7 * (#{p ∈ (Finset.Icc 1 (m - 1)).product (Finset.Icc 1 (n - 1)) |
          m ≤ 3 * ((p.1 * Nat.fib p.2) % m) ∧
            3 * ((p.1 * Nat.fib p.2) % m) ≤ 2 * m}) ∧
      2 * ((m - 1) * (n - 1)) ≤
        5 * (#{p ∈ (Finset.Icc 1 (m - 1)).product (Finset.Icc 1 (n - 1)) |
          m ≤ 4 * ((p.1 * Nat.fib p.2) % m) ∧
            4 * ((p.1 * Nat.fib p.2) % m) ≤ 3 * m}) := by
  sorry

end REUF2F.Bogle2021Fibonacci
