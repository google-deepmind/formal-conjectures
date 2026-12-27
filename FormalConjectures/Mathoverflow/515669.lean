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
# Mathoverflow 515669: Occurrence of every positive integer in OEIS A124056

Let $a_1=1$ and let $a_{n+1}$ be the number of indices $1\le i\le n$ such that $a_i$ divides $a_n$.
This is OEIS A124056. The question is whether every positive integer occurs in the sequence. As
explained in the source, this is equivalent to the value $3$ occurring infinitely often.

*References:*
- [mathoverflow/515669](https://mathoverflow.net/questions/515669).
- Asked by [*Matteo Sommacal*](https://mathoverflow.net/users/600464/matteo-sommacal).
- [OEIS A124056](https://oeis.org/A124056).
-/

@[expose] public section

namespace Mathoverflow515669

/-- The first $n+1$ terms of A124056, stored with the most recent term first. -/
def revTerms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := revTerms n
    (l.countP fun d => decide (d ∣ l.headD 1)) :: l

/-- The sequence A124056, indexed from $1$. The value at $0$ is an unused default. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (revTerms (n - 1)).headD 0

/-- Does every positive integer occur in the sequence A124056? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515669 :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m := by
  sorry

@[category test, AMS 11]
theorem initial_terms : (List.range 10).map (fun k => a (k + 1)) =
    [1, 1, 2, 3, 3, 4, 4, 5, 3, 5] := by
  decide

end Mathoverflow515669
