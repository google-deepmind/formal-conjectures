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
# Missing integers in partitions

A missing integer of a partition is a positive integer smaller than the largest part that does not
occur as a part. Let `M_e(n)` and `M_o(n)` be the numbers of partitions of `n` with an even and an
odd number of missing integers, respectively. The paper conjectures that `M_e(n) > M_o(n)` for
`n > 34` and that `M_e(n) - M_o(n) < q(n)` for `n > 10`, where `q(n)` is the number of partitions
of `n` into distinct parts.

*Reference:* [arxiv/2604.12557](https://arxiv.org/abs/2604.12557)
**On the number of missing integers in partitions**
-/

@[expose] public section

namespace Arxiv.«2604.12557»

/-- The number of missing integers of a partition `p`: positive integers smaller than the largest
part that are not parts of `p`. -/
def missingCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.Ico 1 p.parts.sup).filter fun k => k ∉ p.parts).card

/-- The number of partitions of `n` with an even number of missing integers. -/
def evenMissing (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => Even (missingCount p)).card

/-- The number of partitions of `n` with an odd number of missing integers. -/
def oddMissing (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => Odd (missingCount p)).card

/-- For `n > 34`, more partitions of `n` have an even number of missing integers than an odd
number. -/
@[category research open, AMS 5 11]
theorem oddMissing_lt_evenMissing (n : ℕ) (hn : 34 < n) : oddMissing n < evenMissing n := by
  sorry

/-- For `n > 10`, the excess of even over odd is less than the number of partitions of `n` into
distinct parts. -/
@[category research open, AMS 5 11]
theorem evenMissing_sub_oddMissing_lt (n : ℕ) (hn : 10 < n) :
    (evenMissing n : ℤ) - oddMissing n < (Nat.Partition.distincts n).card := by
  sorry

end Arxiv.«2604.12557»
