/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 396

*References:*
- [erdosproblems.com/396](https://www.erdosproblems.com/396)
- [Eli26] Elias, *Erdős problem 396* (2026).
  https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5
- [Ban26] Rahil Banthia, *Runs of central binomial coefficients with the same prime divisors*
  (2026). https://github.com/anotb/central-binomial-runs/releases/tag/v1.0.0
-/

@[expose] public section

namespace Erdos396

open Nat

/--
Is it true that for every $k$ there exists $n$ such that
$$\prod_{0\leq i\leq k}(n-i) \mid \binom{2n}{n}?$$

Elias [Eli26] proved this in Lean. Rahil Banthia [Ban26] proved that the set of such
$n$ has positive lower density in each arithmetic progression.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000124&version=1"]
theorem erdos_396 : ∀ k : ℕ, ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n := by
  sorry


-- TODO(firsching): formalise the additional material

end Erdos396
