/-
Copyright 2027 The Formal Conjectures Authors.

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
# On promotion and quasi-tangled labelings of posets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Eliot Hodges.
Origin: [University of Minnesota Duluth REU 2022](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: E. Hodges, *On promotion and quasi-tangled labelings of posets*, Ann. Comb. **28**
(2024), 529–554; doi:10.1007/s00026-023-00646-2.
-/

@[expose] public section

namespace REUF2F.Hodges2024Promotion
open Finset

open scoped Classical in
/-- Extended promotion, via the equivalent increasing-order Bender–Knuth toggles of
Defant–Kravitz, Proposition 2.2 (Section 2.1). Labels are zero-based. -/
noncomputable def promotion {P : Type*} [PartialOrder P] {n : ℕ}
    (L : P ≃ Fin n) : P ≃ Fin n :=
  (List.finRange (n - 1)).foldl (fun M i ↦
    let a : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    if M.symm a < M.symm b then M else M.trans (Equiv.swap a b)) L

open scoped Classical in
/-- **Conjecture 23** (journal; arXiv v1 Conjecture 7.5, Section 7). At most `3(n - 1)!`
labelings remain unsorted after `n - 3` promotions.

The source assumes `n ≥ 3` from Section 3.1 onward. -/
@[category research open, AMS 5 6]
theorem conjecture_23 {P : Type*} [PartialOrder P] [Fintype P]
    (n : ℕ) (hn : 3 ≤ n) (hcard : Fintype.card P = n) :
    #{L : P ≃ Fin n | ¬StrictMono (⇑((promotion^[n - 3]) L))} ≤
      3 * (n - 1).factorial := by
  sorry

end REUF2F.Hodges2024Promotion
