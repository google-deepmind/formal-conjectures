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

import CvSL138CentreFastV1
import CvSL138AllowanceModelsClosedV2
import CvSL138CentredTransferV1

/-!
# A signed principal minor of the 13/8 certificate

The pair (24,715) is the transpose of the least-slack ordered entry in the
719-row witness. The arithmetic below uses the interval formulas themselves.
The same two-coordinate inequality survives every perturbation in the boxes.
-/

namespace AEGIS.CvSL138CheckedPairV1

open Finset
open scoped ComplexConjugate
open CvSL138CentredMatrixV1 CvSL138CentredTransferV1 CvSL138GramFormV1
open CvSL138CentreFastV1 CvSL138CentreIntervalV1 CvSL138BoxDataV1
open CvSL138IntegerCheckV1 CvSL138PerturbationV1

theorem allowance_checked : requiredAllowance ≤ allowance :=
  CvSL138AllowanceEvalV1.allowance_of_check CvSL138ModelSumsV2.allowance_ok

theorem transport (E : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - midpoint (tauBox n)| ≤ radius (tauBox n))
    (z : Fin 719 → ℂ) :
    form lowerForm z ≤ form (compressedGap E τ) z :=
  lower_bound E τ hE hτ allowance_checked z

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem diagonal24 :
    enclosed (lowerFast 24 24) ⟨2875366285052457925455686625237736992, 1⟩ = true := by
  decide +kernel

theorem cross :
    enclosed (lowerFast 24 715) ⟨-593414746780915209043797863361807, 1⟩ = true := by
  decide +kernel

theorem diagonal715 :
    enclosed (lowerFast 715 715) ⟨3100131762388299872008881846206548006, 1⟩ = true := by
  decide +kernel

theorem entries :
    553 + 1 / 8 ≤ lowerForm 24 24 ∧ 596 + 1 / 8 ≤ lowerForm 715 715 ∧
    -(1 / 8) ≤ lowerForm 24 715 ∧ lowerForm 24 715 ≤ -(1 / 10) := by
  have a := diagonal24
  have b := diagonal715
  have c := cross
  rw [lowerFast_eq] at a b c
  have ha := abs_le.mp (lower_mem_entry 24 24 _ a)
  have hb := abs_le.mp (lower_mem_entry 715 715 _ b)
  have hc := abs_le.mp (lower_mem_entry 24 715 _ c)
  norm_num [matrixBits] at ha hb hc
  constructor
  · linarith only [ha.1]
  constructor
  · linarith only [hb.1]
  constructor
  · linarith only [hc.1]
  · linarith only [hc.2]

end AEGIS.CvSL138CheckedPairV1
#print axioms AEGIS.CvSL138CheckedPairV1.entries
#print axioms AEGIS.CvSL138CheckedPairV1.transport
