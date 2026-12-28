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
# Erdős Problem 881

*Reference:* [erdosproblems.com/881](https://www.erdosproblems.com/881)
-/

@[expose] public section

open Set

namespace Erdos881

/--
We interpret "additive basis of order `k`" as an asymptotic additive basis of order `k`,
using the predicate `Set.IsAsymptoticAddBasisOfOrder` from additive combinatorics.

Note that `Set.IsAsymptoticAddBasisOfOrder A k` requires every sufficiently large natural number
to be a sum of *exactly* $k$ elements of $A$ (with repetition allowed), whereas
[erdosproblems.com/definitions](https://www.erdosproblems.com/definitions) defines an additive
basis of order $k$ as representing every sufficiently large integer as a sum of *at most* $k$
elements of $A$. The two conventions coincide whenever $0 \in A$, but differ in general when
$0 \notin A$.

A *minimal* additive basis of order `k` is a set `A` such that
* `A` is an asymptotic additive basis of order `k`, and
* for every infinite subset `B ⊆ A`, the complement `A \ B` is *not*
  an asymptotic additive basis of order `k`.
-/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ (A \ B).IsAsymptoticAddBasisOfOrder k

/--
Let `A ⊂ ℕ` be an additive basis of order `k` which is minimal in the sense that
if `B ⊂ A` is any infinite set, then `A \ B` is not a basis of order `k`.

Must there exist an infinite `B ⊂ A` such that `A \ B`
is an additive basis of order `k + 1`?

The answer is no: there is a minimal basis `A` of order `17` such that `A \ B` is not a basis of
order `18` for any infinite `B ⊂ A`.
-/
@[category research solved, question, AMS 5 11,
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000121&version=1"]
theorem erdos_881 :
    ¬ ∀ (k : ℕ) (A : Set ℕ),
      IsMinimalAsymptoticAddBasisOfOrder k A →
        ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
          (A \ B).IsAsymptoticAddBasisOfOrder (k + 1) := by
  sorry

/--
The case `k = 2` has a positive answer.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-09-000017"]
theorem erdos_881.variants.two :
    ∀ A : Set ℕ, IsMinimalAsymptoticAddBasisOfOrder 2 A →
      ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  sorry

/--
The case `k = 2` holds without minimality: every asymptotic additive basis of order `2` contains
an infinite set whose removal leaves an asymptotic additive basis of order `3`.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-09-000017"]
theorem erdos_881.variants.two_of_basis :
    ∀ A : Set ℕ, A.IsAsymptoticAddBasisOfOrder 2 →
      ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ (A \ B).IsAsymptoticAddBasisOfOrder 3 := by
  sorry

end Erdos881
