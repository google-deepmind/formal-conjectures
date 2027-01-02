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
# OEIS A400093

The sequence $a(n)$ is defined as follows:
$a(n) = n$ for $1 \leq n \leq 3$.
For $n \geq 4$, $a(n)$ is the number of subsets $S \subseteq \{1, \dots, n-1\}$ such that
$\sum_{k \in S} a(k) = n$.

Conjecture: $a(n+1) > a(n)$ for all $n \geq 15$.

*References:*
- [OEIS A400093](https://oeis.org/A400093)
-/

@[expose] public section

namespace OeisA400093

/--
$a(n) = n$ for $1 \le n \le 3$, and for $n \ge 4$, $a(n)$ is the number of subsets
$S \subseteq \{1, \dots, n-1\}$ such that $\sum_{k \in S} a(k) = n$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun n ih =>
    if n ≤ 3 then n else
      ((Finset.Ico 1 n).powerset.filter
        (fun S => ∑ k ∈ S, (if h : k < n then ih k h else 0) = n)).card

/-- Conjecture: $a(n+1) > a(n)$ for all $n \ge 15$. -/
@[category research open, AMS 5 11]
theorem oeis_a400093_conjecture : ∀ n : ℕ, 15 ≤ n → a n < a (n + 1) := by
  sorry

end OeisA400093
