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
# OEIS A230624

Numbers $k$ with the property that for every base $b \geq 2$, there is a number $m$ such that
$m + s(m) = k$, where $s(m)$ is the sum of the digits of $m$ written in base $b$.
It is not known if this sequence is infinite.

*References:*
- [OEIS A230624](https://oeis.org/A230624)
-/

@[expose] public section

namespace OeisA230624

/--
`IsUniversalGenerator k` says that for every base `b ≥ 2` there is an `m` such that `m` plus the
sum of the base-`b` digits of `m` equals `k`.
-/
def IsUniversalGenerator (k : ℕ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ m : ℕ, m + (Nat.digits b m).sum = k

/--
Open question: there are infinitely many numbers $k$ such that, for every base $b \geq 2$,
$k = m + s_b(m)$ for some $m$.
-/
@[category research open, AMS 11]
theorem infinite_universal_generators : {k : ℕ | IsUniversalGenerator k}.Infinite := by
  sorry

end OeisA230624
