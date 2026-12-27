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
# Mathoverflow 496867: Deciding whether $n$ is the class number of a number field

Let $K / \mathbb{Q}$ be a number field. The ideal class group of $\mathcal{O}_K$ is finite, and
its cardinality $h(K)$ is the class number of $K$.

Is there an algorithm to decide whether a given positive integer $n$ can be expressed as $h(K)$
for some number field $K$?

For imaginary quadratic fields the answer is yes, since
$h(\mathbb{Q}(\sqrt{-d})) \to \infty$ as $d \to \infty$. Even for real quadratic fields the
question is difficult: one expects infinitely many real quadratic fields of class number one, but
this is unproved. A comment notes that the expected answer is yes, since searching through real
quadratic fields should eventually find one of class number $n$, but that this is not known.

*References:*
- [mathoverflow/496867](https://mathoverflow.net/questions/496867).
-/

@[expose] public section

namespace Mathoverflow496867

/-- $n$ is the class number $h(K)$ of some number field $K$. -/
def IsClassNumber (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), NumberField.classNumber K = n

/-- Is there an algorithm that decides, for a given positive integer $n$, whether $n = h(K)$ for
some number field $K$? -/
@[category research open, question, AMS 3 11]
theorem mathoverflow_496867 : ComputablePred fun n : ℕ => 0 < n ∧ IsClassNumber n := by
  sorry

end Mathoverflow496867
