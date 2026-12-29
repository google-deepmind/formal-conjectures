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
# Mathoverflow 515397

Does there exist a map $f: \mathbb{Z}^+ \to \mathbb{Z}^+$ such that for all positive integers $a, b$,
$(f^{[f(b)]}(a) + f^{[f(a)]}(b)) / f^{[f(a b)]}(a + b) = 2^{a b} - 1$, where $f^{[k]}$ denotes the
$k$-fold iteration of $f$.

*References:*
- [mathoverflow/515397](https://mathoverflow.net/questions/515397), asked by user
  [*user654497*](https://mathoverflow.net/users/654497/user654497).
-/

@[expose] public section

namespace Mathoverflow515397

/-- 
Does there exist a function $f: \mathbb{N} \to \mathbb{N}$ mapping positive integers to positive integers
such that for all $a, b \in \mathbb{Z}^+$, 
$f^{[f(b)]}(a) + f^{[f(a)]}(b) = (2^{a b} - 1) \cdot f^{[f(a b)]}(a + b)$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_515397 :
    ∃ (f : ℕ → ℕ), (∀ n : ℕ, 0 < n → 0 < f n) ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        (f^[f b] a + f^[f a] b) = (2^(a * b) - 1) * f^[f (a * b)] (a + b) := by
  sorry

end Mathoverflow515397
