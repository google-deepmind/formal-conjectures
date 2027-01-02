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
# Mathoverflow 490792: Is $n^6 + 6^n$ composite for every odd $n > 1$?

Is $n^6 + 6^n$ composite for every odd integer $n > 1$?

The numbers $n^6 + 6^n$ are Leyland numbers of a special shape. For even $n$ the number is even
and greater than $2$, hence composite, so only odd $n$ matter. The analogous statement for
$n^4 + 4^n$ follows from Sophie Germain's identity. The same question on Math Stack Exchange
received no complete answer, and comments give heuristic arguments suggesting that $n^6 + 6^n$
could be prime for some large $n$.

*References:*
- [mathoverflow/490792](https://mathoverflow.net/questions/490792).
-/

@[expose] public section

namespace Mathoverflow490792

/-- Is $n^6 + 6^n$ composite for every odd integer $n > 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_490792 :
    ∀ n : ℕ, 1 < n → Odd n → ¬ (n ^ 6 + 6 ^ n).Prime := by
  sorry

end Mathoverflow490792
