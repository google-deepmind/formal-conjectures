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
# Mathoverflow 177996

Start with the binary word $001$. Repeatedly append the last half of the current word to itself,
taking the larger half when the length is odd. The first words are
$001$, $00101$, $00101101$, and $001011011101$. Each word is a prefix of the next, so this
defines an infinite binary sequence $s$. Does $s$ contain a run of $k$ consecutive ones for
every positive integer $k$?

*References:*
- [mathoverflow/177996](https://mathoverflow.net/questions/177996), asked by user
  [*Calvin's Hobbies*](https://mathoverflow.net/users/56847/calvins-hobbies).
- [A242018](https://oeis.org/A242018)
- [A242020](https://oeis.org/A242020)
-/

@[expose] public section

namespace Mathoverflow177996

/-- The binary word obtained after $t$ iterations. Starting from $[0, 0, 1]$, each iteration
appends the suffix starting at index $\lfloor L / 2 \rfloor$, where $L$ is the current length. -/
def word : ℕ → List ℕ
  | 0 => [0, 0, 1]
  | t + 1 => word t ++ (word t).drop ((word t).length / 2)

/-- Does the infinite sequence contain, for every positive integer $k$, a block of $k$
consecutive ones? Since every finite block of the infinite sequence occurs in some finite
iteration, it suffices to ask about the finite words. -/
@[category research open, question, AMS 5 11 68]
theorem mathoverflow_177996 :
    ∀ k : ℕ, 0 < k →
      ∃ t j : ℕ, j + k ≤ (word t).length ∧ ∀ i : ℕ, i < k → (word t)[j + i]? = some 1 := by
  sorry

/-- The first three iterations produce the words listed in the source. -/
@[category test, AMS 5 11 68]
theorem mathoverflow_177996.test_initial :
    word 1 = [0, 0, 1, 0, 1] ∧ word 2 = [0, 0, 1, 0, 1, 1, 0, 1] ∧
      word 3 = [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1] := by
  decide

end Mathoverflow177996
