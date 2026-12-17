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
# Erdős Problem 909

*References:*
- [erdosproblems.com/909](https://www.erdosproblems.com/909)
- [AnKe67] Anderson, R. D. and Keisler, J. E., *An example in dimension theory*. Proc. Amer.
  Math. Soc. (1967), 709--713.
-/

@[expose] public section

open TopologicalSpace

namespace Erdos909

/--
Let $n\geq 2$. Is there a space $S$ of dimension $n$ such that $S^2$ also has dimension $n$?

The space of rational points in Hilbert space has this property for $n=1$. This was proved for
general $n$ by Anderson and Keisler [AnKe67].

Dimension is the small inductive dimension `smallInductiveDimension`. The space $S$ is required
to be separable and metrizable, as are the examples of [AnKe67]; on such spaces the small
inductive dimension agrees with the large inductive and the covering dimensions.
-/
@[category research solved, question, AMS 54]
theorem erdos_909 :
    ∀ n : ℕ, 2 ≤ n → ∃ (S : Type) (_ : TopologicalSpace S),
      MetrizableSpace S ∧ SeparableSpace S ∧
        smallInductiveDimension S = n ∧ smallInductiveDimension (S × S) = n := by
  sorry

/-- Erdős space: the points of the Hilbert space $\ell^2$ all of whose coordinates are
rational. -/
def erdosSpace : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ i, x i ∈ Set.range ((↑) : ℚ → ℝ)}

/--
The case $n = 1$: the space of rational points in Hilbert space has dimension $1$, and so does its
square.
-/
@[category research solved, AMS 54]
theorem erdos_909.variants.one :
    smallInductiveDimension erdosSpace = 1 ∧
      smallInductiveDimension (erdosSpace × erdosSpace) = 1 := by
  sorry

end Erdos909
