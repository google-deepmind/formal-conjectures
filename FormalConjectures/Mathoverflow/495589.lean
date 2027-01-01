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
# Mathoverflow 495589

Conjectures on weighted Göbel sequences. For $k, l \in \mathbb{N}$, the weighted Göbel sequence
$w_{k,l}(n)$ is defined by $w_{k,l}(1) = l$ and
$(n+1)w_{k,l}(n+1) = n w_{k,l}(n) (w_{k,l}(n)^{k-1} + 1)$.
Let $M_{k,l}$ be the set of indices $n > 1$ such that $w_{k,l}(n) \notin \mathbb{Z}$.
It is conjectured that
the smallest elements of $M_{k,l}$, when they exist, are unbounded.

*References:*
- [mathoverflow/495589](https://mathoverflow.net/questions/495589), asked by user
  *user562286*.
-/

@[expose] public section

namespace Mathoverflow495589

/-- The weighted Göbel sequence $w_{k,l}(n)$ defined as a rational sequence. -/
def w (k l : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => (l : ℚ)
  | n + 1 => (n : ℚ) * (w k l n ^ k + w k l n) / (n + 1 : ℚ)

/-- The property that $w_{k,l}(n)$ is an integer. -/
def IsInt (k l n : ℕ) : Prop := ∃ z : ℤ, w k l n = (z : ℚ)

/-- The set of indices $n > 1$ such that $w_{k,l}(n)$ is not an integer. -/
def M (k l : ℕ) : Set ℕ := {n : ℕ | n > 1 ∧ ¬IsInt k l n}

/-- Conjecture: for $k \geq 2$ and $l > 0$, there exist arbitrarily large indices that are the
smallest elements of $M_{k,l}$. The restriction to $k \geq 2$ excludes the degenerate case
$k = 1$. -/
@[category research open, AMS 11]
theorem weighted_gobel_unbounded :
    ∀ N : ℕ, ∃ k l : ℕ, 2 ≤ k ∧ 0 < l ∧ ∃ m : ℕ, N < m ∧ IsLeast (M k l) m := by
  sorry

end Mathoverflow495589
