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
import FormalConjectures.Wikipedia.HasseWeil

/-! Orders and the exact gap between the two continuation predicates. -/

namespace Batch080

open HasseWeil
open scoped Topology

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}
variable {L M : ℂ → ℂ}

theorem sameOrders (hL : HasMeromorphicContinuation E L)
    (hM : HasMeromorphicContinuation E M) (z : ℂ) :
    meromorphicOrderAt L z = meromorphicOrderAt M z :=
  meromorphicOrderAt_congr (hL.unique hM z)

theorem upgrade (hL : HasMeromorphicContinuation E L) :
    (∃ F, HasAnalyticContinuation E F) ↔
      (∀ z : ℂ, 3 / 2 < z.re → AnalyticAt ℂ L z) ∧
      (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) := by
  constructor
  · rintro ⟨F, hF⟩
    constructor
    · intro z hz
      apply (hF.1 z).congr
      exact Filter.eventually_of_mem ((Complex.isOpen_re_gt (3 / 2)).mem_nhds hz)
        fun s hs => (hF.2 s hs).trans (hL.2 s hs).symm
    · intro z
      rw [sameOrders hL hF.hasMeromorphicContinuation z]
      exact (hF.1 z).meromorphicOrderAt_nonneg
  · rintro ⟨hr, ho⟩
    have hm : MeromorphicOn L Set.univ := fun z _ => hL.1 z
    refine ⟨toMeromorphicNFOn L Set.univ, ?_, ?_⟩
    · intro z
      have ha := (hL.1 z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (ho z)
      exact ha.congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm
        (Set.mem_univ z)).symm
    · intro z hz
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (Set.mem_univ z),
        toMeromorphicNFAt_eq_self.mpr (hr z hz).meromorphicNFAt]
      exact hL.2 z hz

#print axioms sameOrders
#print axioms upgrade
end Batch080
