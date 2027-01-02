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
public import FormalConjectures.ErdosProblems.«1160»

/-!
# Mathoverflow 46444

Is there a natural number $n > 1$ such that the number of groups of order $n$, up to
isomorphism, is exactly $n$?

Conway, Dietrich and O'Brien call such a number group-perfect. The number $1$ is group-perfect,
and their Conjecture 10.1 implies that there are no others.

*References:*
- [mathoverflow/46444](https://mathoverflow.net/questions/46444), asked by user
  [*Glen M Wilson*](https://mathoverflow.net/users/4517/glen-m-wilson).
- [CDO08] J. H. Conway, H. Dietrich and E. A. O'Brien, *Counting groups: gnus, moas and other
  exotica*. The Mathematical Intelligencer 30 (2008), 6–15.
  [PDF](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf)
-/

@[expose] public section

namespace Mathoverflow46444

/-- Is there an $n > 1$ for which there are exactly $n$ isomorphism classes of groups of
order $n$? -/
@[category research open, question, AMS 20]
theorem mathoverflow_46444 :
    ∃ n : ℕ, 1 < n ∧ Erdos1160.g n = n := by
  sorry

end Mathoverflow46444
