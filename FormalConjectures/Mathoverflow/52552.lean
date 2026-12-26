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
# Mathoverflow 52552

Does there exist a positive integer $N$ such that every finite group $G$ with
$H_i(G, \mathbb{Z}) = 0$ for all $1 \leq i \leq N$ is trivial?

The direct sum of these homology groups is zero if and only if each of them is zero.

*References:*
- [mathoverflow/52552](https://mathoverflow.net/questions/52552), asked by user
  [*Chris Gerig*](https://mathoverflow.net/users/12310/chris-gerig).
-/

@[expose] public section

namespace Mathoverflow52552

/-- Is there a positive integer $N$ such that a finite group whose integral homology vanishes
in degrees $1, \dots, N$ must be trivial? -/
@[category research open, question, AMS 20]
theorem mathoverflow_52552 :
    ∃ N : ℕ, 0 < N ∧ ∀ (G : Type) [Group G] [Finite G],
      (∀ i : ℕ, 1 ≤ i → i ≤ N →
        Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) i)) →
      Subsingleton G := by
  sorry

end Mathoverflow52552
