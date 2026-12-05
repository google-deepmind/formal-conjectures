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
public import FormalConjectures.ErdosProblems.«457»

/-!
# Erdős Problem 1181

*References:*
- [erdosproblems.com/1181](https://www.erdosproblems.com/1181)
- [Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math. Acad. Sci.
  Hungar. (1979), 71--80.
-/

@[expose] public section

open Filter

namespace Erdos1181

open Erdos457

/--
Let $q(n,k)$ denote the least prime which does not divide $\prod_{1\leq i\leq k}(n+i)$. Is it
true that there exists some $c>0$ such that, for all large $n$,
$$q(n,\log n)<(1-c)(\log n)^2?$$

The upper bound $q(n,\log n)\leq (1+o(1))(\log n)^2$ follows from observing that the primorial of
$q(n,k)$ is at most $\prod_{1\leq i\leq k}(n+i)$.

Probabilistic heuristics described by Tao in the comments of [457] suggest that
$$q(n,\log n)\ll \frac{\log\log n}{\log\log\log n}{\log n}$$
for all $n$. [457] concerns lower bounds for $q(n,\log n)$ (and in particular the constructions
described there proved that the above upper bound would be best possible).

This is the same statement as `Erdos457.erdos_457.variants.one_sub`, with $q$ as defined there.
-/
@[category research open, question, AMS 11]
theorem erdos_1181 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (q n (Real.log n) : ℝ) < (1 - c) * Real.log n ^ 2 := by
  sorry

/-- The statement agrees with `Erdos457.erdos_457.variants.one_sub`. -/
@[category test, AMS 11]
theorem erdos_1181_iff_erdos_457_one_sub :
    type_of% erdos_1181 ↔ type_of% erdos_457.variants.one_sub := by
  simp only [gt_iff_lt]

end Erdos1181
