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
# Mathoverflow 519977: Zero-sum triples of binary de Bruijn sequences

A binary de Bruijn sequence of order $n$ is a cyclic binary sequence of length $2^n$ in which
every binary word of length $n$ occurs exactly once as a consecutive block.

For every $n \geq 5$, do there exist three binary de Bruijn sequences $x, y, z$ of order $n$
such that $x + y + z = 0$ in $\mathbb{F}_2^{2^n}$, where addition is coordinatewise and
cyclic shifts of the sequences are permitted?

Exhaustive search rules out $n < 5$. Examples exist for $n = 5$ and $n = 6$.

*References:*
- [mathoverflow/519977](https://mathoverflow.net/questions/519977).
-/

@[expose] public section

namespace Mathoverflow519977

/--
A cyclic binary sequence $x$ of length $2^n$ is a binary de Bruijn sequence of order $n$ if
every binary word of length $n$ occurs exactly once as a consecutive block.
-/
def IsBinaryDeBruijn (n : ℕ) (x : ZMod (2 ^ n) → ZMod 2) : Prop :=
  ∀ w : Fin n → ZMod 2, ∃! i : ZMod (2 ^ n), ∀ j : Fin n, x (i + (j : ℕ)) = w j

/--
For every $n \geq 5$, do there exist three binary de Bruijn sequences of order $n$ whose
coordinatewise sum is zero in $\mathbb{F}_2^{2^n}$, after cyclic shifts are permitted?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_519977 :
    ∀ n : ℕ, 5 ≤ n →
      ∃ x y z : ZMod (2 ^ n) → ZMod 2,
        IsBinaryDeBruijn n x ∧ IsBinaryDeBruijn n y ∧ IsBinaryDeBruijn n z ∧
          ∃ a b c : ZMod (2 ^ n), ∀ i : ZMod (2 ^ n),
            x (i + a) + y (i + b) + z (i + c) = 0 := by
  sorry

end Mathoverflow519977
