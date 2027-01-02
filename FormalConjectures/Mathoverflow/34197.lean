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
# Mathoverflow 34197

Does every odd prime $p$ start a three-term arithmetic progression of primes?
That is, is there a positive integer $k$ such that $p + k$ and $p + 2k$ are both prime?

*References:*
- [mathoverflow/34197](https://mathoverflow.net/questions/34197), asked by user
  [*Charles*](https://mathoverflow.net/users/6043/charles).
- [OEIS A120627](https://oeis.org/A120627)
-/

@[expose] public section

namespace Mathoverflow34197

/-- For every prime $p > 2$, is there a positive integer $k$ such that
$p$, $p + k$ and $p + 2k$ are all prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_34197 :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∃ k : ℕ, 0 < k ∧ (p + k).Prime ∧ (p + 2 * k).Prime := by
  sorry

end Mathoverflow34197
