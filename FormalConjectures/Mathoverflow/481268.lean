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
# Mathoverflow 481268: Unique representation as an integer plus a square above a threshold

Is there a set $A \subseteq \mathbb{Z}$ and a function $f$ assigning to each element of $A$ a
positive integer such that every integer $z$ can be written in exactly one way as $z = a + n^2$
with $a \in A$ and $n \ge f(a)$?

*References:*
- [mathoverflow/481268](https://mathoverflow.net/questions/481268).
- Asked by [*user50139*](https://mathoverflow.net/users/50139/user50139).
-/

@[expose] public section

namespace Mathoverflow481268

/-- Is there a set of integers $A$ and positive integer thresholds $f(a)$ such that every integer
has a unique representation $a + n^2$ with $a \in A$ and $n \ge f(a)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_481268 :
    ∃ (A : Set ℤ) (f : A → ℕ), (∀ a : A, 0 < f a) ∧
      ∀ z : ℤ, ∃! p : A × ℕ, f p.1 ≤ p.2 ∧ z = (p.1 : ℤ) + (p.2 : ℤ) ^ 2 := by
  sorry

end Mathoverflow481268
