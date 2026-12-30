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
# Mathoverflow 214595: Prime quadruples of the form $10^{2^r}+\{1,3,7,9\}$

For $r=0$ and $r=1$, the four integers $10^{2^r}+1$, $10^{2^r}+3$, $10^{2^r}+7$ and
$10^{2^r}+9$ are all prime. This file asks whether there are infinitely many such exponents.

*References:*
- [mathoverflow/214595](https://mathoverflow.net/questions/214595).
- Asked by [*Denis Serre*](https://mathoverflow.net/users/8799/denis-serre).
-/

@[expose] public section

namespace Mathoverflow214595

/-- Are there infinitely many $r \ge 0$ such that $10^{2^r}+1$, $10^{2^r}+3$,
$10^{2^r}+7$ and $10^{2^r}+9$ are all prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_214595 :
    {r : ℕ | ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ (2 ^ r) + k).Prime}.Infinite := by
  sorry

end Mathoverflow214595
