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

public import Mathlib.Data.Holor

/-! # CP rank bounds from slicing tensors -/

@[expose] public section

namespace Holor

/-- A one-mode tensor is already decomposable. -/
theorem cprankMax1_singleton {R : Type} [MulOneClass R] {d : ℕ}
    (T : Holor R [d]) : CPRankMax1 T := by
  let S : Holor R [] := fun _ => 1
  have h : T.mul S = T := by
    funext i
    change T i.take * 1 = T i
    rw [mul_one]
    congr 1
    apply Subtype.ext
    obtain ⟨l, hl⟩ := i
    cases hl
    rename_i hl
    cases hl
    rfl
  exact h ▸ CPRankMax1.cons T S (CPRankMax1.nil S)

/-- Slicing successively gives a decomposition using at most the product of all
dimensions except the last. In one mode each slice is already a vector. -/
theorem cprankMax_dropLast_prod {R : Type} [Semiring R] :
    ∀ {ds : List ℕ} (T : Holor R ds), CPRankMax ds.dropLast.prod T
  | [], T => cprankMax_nil T
  | [d], T => cprankMax_1 (cprankMax1_singleton T)
  | d :: e :: ds, T => by
    let n := (e :: ds).dropLast.prod
    have hv (i : {j // j ∈ Finset.range d}) :
        CPRankMax n ((unitVec d i.val).mul (slice T i.val (Finset.mem_range.mp i.property))) :=
      cprankMax_mul _ _ _ (cprankMax_dropLast_prod (slice T i.val (Finset.mem_range.mp i.property)))
    have h := cprankMax_sum (Finset.range d).attach
      (fun i => (unitVec d i.val).mul (slice T i.val (Finset.mem_range.mp i.property)))
      (fun i _ => hv i)
    simpa only [Finset.card_attach, Finset.card_range, sum_unitVec_mul_slice,
      List.dropLast_cons_cons, List.prod_cons] using h

/-- The CP rank is bounded by the product of all dimensions except the last. -/
theorem cprank_le_dropLast_prod {R : Type} [Ring R] {ds : List ℕ}
    (T : Holor R ds) : T.cprank ≤ ds.dropLast.prod := by
  classical
  unfold cprank
  exact Nat.find_min' _ (cprankMax_dropLast_prod T)

end Holor
