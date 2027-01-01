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
# Mathoverflow 498447

Let $p(n)$ be the number of partitions of $n$ and $q(n)$ the number of partitions of $n$ into distinct parts. 
For any integer $n > 7$, $p(n) \not\equiv 0, \pm 1 \pmod{q(n)}$. 

*References:*
- [mathoverflow/498447](https://mathoverflow.net/questions/498447), asked by 
  [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow498447

/-- 
Let $p(n)$ be the number of partitions of $n$ and $q(n)$ be the number of partitions into distinct parts.
For $n > 7$, $q(n)$ does not divide $p(n)$, $p(n)-1$, or $p(n)+1$.
-/
@[category research open, AMS 5 11]
theorem mathoverflow_498447 (n : ℕ) (h : 7 < n) :
    let p_n := Fintype.card (Nat.Partition n)
    let q_n := (Nat.Partition.distincts n).card
    ¬(q_n ∣ p_n) ∧ ¬(q_n ∣ (p_n - 1)) ∧ ¬(q_n ∣ (p_n + 1)) := by
  sorry

/-- $p(7) = 15$. -/
@[category test, AMS 5 11]
theorem p_seven : Fintype.card (Nat.Partition 7) = 15 := by
  native_decide

/-- $q(7) = 5$, and $q(7) \mid p(7)$, so the hypothesis $n > 7$ is needed. -/
@[category test, AMS 5 11]
theorem q_seven : (Nat.Partition.distincts 7).card = 5 := by
  native_decide

end Mathoverflow498447
