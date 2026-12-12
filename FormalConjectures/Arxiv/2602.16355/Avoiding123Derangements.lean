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
# Excedances of `123`-avoiding derangements

Let `G_n(t)` be the sum of `t ^ exc π` over the derangements `π` of length `n` that avoid the
pattern `123`, where `exc π` is the number of excedances `i` with `π i > i`. Fu, Tang, Han and
Zeng conjectured that `(-1) ^ (n / 2) * G_n(-1)` is positive for even `n`. For odd `n` the value
`G_n(-1)` is always `0`, by reverse-complement symmetry. This is Conjecture 5.11 of their paper,
as restated in Vatter's collection of open problems on permutation patterns.

*Reference:* [arxiv/2602.16355](https://arxiv.org/abs/2602.16355)
**An assortment of problems in permutation patterns: unimodality, equivalence, derangements, and
sorting**
by *Vincent Vatter*
-/

@[expose] public section

namespace Arxiv.«2602.16355»

/-- The permutation `p` of `Fin n` is a derangement that has no three positions `i < j < k` with
`p i < p j < p k`. -/
def IsDerangementAvoiding123 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, p i ≠ i) ∧ ∀ i j k : Fin n, i < j → j < k → ¬ (p i < p j ∧ p j < p k)

open Classical in
/-- `G_n(-1)`: the signed count of `123`-avoiding derangements of length `n`, where a
derangement with `e` excedances counts `(-1) ^ e`. -/
noncomputable def signedCount (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.univ.filter (IsDerangementAvoiding123 (n := n)),
    (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n => i < p i).card

/-- **Conjecture 5.11** of Fu, Tang, Han and Zeng: for even `n`, `(-1) ^ (n / 2) * G_n(-1)` is
positive. -/
@[category research open, AMS 5]
theorem signed_count_positive (n : ℕ) (hn : Even n) : 0 < (-1 : ℤ) ^ (n / 2) * signedCount n := by
  sorry

end Arxiv.«2602.16355»
