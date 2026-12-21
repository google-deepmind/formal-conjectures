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
# Erdős Problem 389

*References:*
- [erdosproblems.com/389](https://www.erdosproblems.com/389)
- [Eli26] Elias, *Erdős problem 389* (2026).
  https://conjectures.io/results/fcadfefc-1bc3-42d7-8ef2-a8f94fdc6cd5
- [Ban26] Rahil Banthia, *Runs of central binomial coefficients with the same prime divisors*
  (2026). https://github.com/anotb/central-binomial-runs/releases/tag/v1.0.0
-/

@[expose] public section

namespace Erdos389

/--
Is it true that for every $n \geq 1$ there is a $k$ such that
$$
  n(n + 1) \cdots (n + k - 1) \mid (n + k) \cdots (n + 2k - 1)?
$$

Elias [Eli26] proved this in Lean. Rahil Banthia [Ban26] proved that the set of such
$k$ has positive lower density in each arithmetic progression.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000124&version=1"]
theorem erdos_389 :
    ∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  sorry

/--
Bhavik Mehta has computed the minimal such $k$ for $1 \leq n \leq 18$.
For example, the minimal $k$ for $n = 4$ is $207$.
-/
@[category textbook, AMS 11]
theorem erdos_389.variants.mehta_four :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 := by
  refine ⟨⟨by norm_num, by native_decide⟩, ?_⟩
  intro k ⟨_, hdvd⟩
  by_contra! hlt
  interval_cases k <;> revert hdvd <;> native_decide

end Erdos389
