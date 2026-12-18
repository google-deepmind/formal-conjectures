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
# Iterated harmonic numbers

*Reference:* [arXiv:2303.02832](https://arxiv.org/abs/2303.02832)

**Iterated harmonic numbers**
by *J Marshall Ash, Michael Ash, Rafael Ash, Ángel Plaza*

The harmonic numbers are $h_1(n) = \sum_{k=1}^n 1/k$. For $j \ge 2$ the $j$-th iterated harmonic
numbers are $h_j(n) = \sum_{k=1}^n 1/(k h_1(k) h_2(k) \cdots h_{j-1}(k))$. Only $h_1(1) = 1$ is an
integer among the harmonic numbers. The authors conjecture the same for every $j \ge 2$.
-/

@[expose] public section

open Finset

namespace Arxiv.«2303.02832»

/-- The pair $(h_j, P_j)$ where $h_j$ is the `j`th iterated harmonic number as a function of
`n` and $P_j(k) = h_1(k) \cdots h_j(k)$ (so $P_0 = 1$). We use
$h_{j+1}(n) = \sum_{k=1}^n 1/(k P_j(k))$, which for $j = 0$ is the usual harmonic number. The $h_0$
component is a dummy value. -/
def iteratedHarmonicPair : ℕ → (ℕ → ℚ) × (ℕ → ℚ)
  | 0 => (fun _ => 0, fun _ => 1)
  | j + 1 =>
    let P := (iteratedHarmonicPair j).2
    let h : ℕ → ℚ := fun n => ∑ k ∈ Icc 1 n, 1 / ((k : ℚ) * P k)
    (h, fun k => P k * h k)

/-- The `j`th iterated harmonic number $h_j(n)$, for $j \ge 1$. -/
def iteratedHarmonic (j n : ℕ) : ℚ := (iteratedHarmonicPair j).1 n

/-- For each $j \ge 2$, the only $j$-th iterated harmonic number that is an integer is
$h_j(1) = 1$. -/
@[category research open, AMS 11]
theorem iteratedHarmonic_isInt_iff (j : ℕ) (hj : 2 ≤ j) (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, iteratedHarmonic j n = m) ↔ n = 1 := by
  sorry

end Arxiv.«2303.02832»
