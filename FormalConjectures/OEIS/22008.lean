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
# Prime sextuples

OEIS A022008 lists the initial members of the prime sextuples
$(p, p + 4, p + 6, p + 10, p + 12, p + 16)$, beginning with
$7, 97, 16057, 19417, 43777, \dots$. Apart from intervals starting below $7$, a prime sextuple
is the densest possible cluster of primes in an interval of $17$ integers. It is conjectured
that there are infinitely many prime sextuples.

*References:*
- [A022008](https://oeis.org/A022008)
- [Wikipedia, Prime k-tuple](https://en.wikipedia.org/wiki/Prime_k-tuple)
-/

@[expose] public section

namespace OeisA22008

/-- $p$ starts a prime sextuple if $p, p + 4, p + 6, p + 10, p + 12, p + 16$ are all prime. -/
def IsSextupleStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime ∧ (p + 10).Prime ∧ (p + 12).Prime ∧ (p + 16).Prime

/-- $(7, 11, 13, 17, 19, 23)$ is a prime sextuple. -/
@[category test, AMS 11]
theorem seven_start : IsSextupleStart 7 := by
  unfold IsSextupleStart; norm_num

/-- $(97, 101, 103, 107, 109, 113)$ is a prime sextuple. -/
@[category test, AMS 11]
theorem ninety_seven_start : IsSextupleStart 97 := by
  unfold IsSextupleStart; norm_num

/-- $(16057, 16061, 16063, 16067, 16069, 16073)$ is a prime sextuple. -/
@[category test, AMS 11]
theorem sixteen_thousand_fifty_seven_start : IsSextupleStart 16057 := by
  unfold IsSextupleStart; norm_num

/-- $11$ does not start a prime sextuple, since $11 + 4 = 15$ is composite. -/
@[category test, AMS 11]
theorem eleven_not_start : ¬ IsSextupleStart 11 := by
  unfold IsSextupleStart; norm_num

/-- $13$ does not start a prime sextuple, since $13 + 12 = 25$ is composite. -/
@[category test, AMS 11]
theorem thirteen_not_start : ¬ IsSextupleStart 13 := by
  unfold IsSextupleStart; norm_num

/--
Conjecture: there are infinitely many prime sextuples $(p, p + 4, p + 6, p + 10, p + 12, p + 16)$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | IsSextupleStart p} := by
  sorry

end OeisA22008
