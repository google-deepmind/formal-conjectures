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

import CvSL138ModelRowsV1
import CvSL138AllowanceTailEvalV1
import CvSL138CentreIntervalV1

namespace AEGIS.CvSL138CentreFastV1

open Finset
open AEGIS.CvSL138FixedPointV1 AEGIS.CvSL138IntegerCheckV1
open AEGIS.CvSL138CentreScalarsV1 (precision entryIv tIv)
open AEGIS.CvSL138CentredMatrixV1 (Band lowerForm lowerForm_symm)
open AEGIS.CvSL138CentreEvalV1
open AEGIS.CvSL138ModelRowsV1 (nearCached nearCached_eq farCached farCached_eq)
open AEGIS.CvSL138AllowanceNearDenomV1 (denomData denomData_eq)
open AEGIS.CvSL138AllowanceTailEvalV1 (tailGramFast tailGramFast_eq)
open AEGIS.CvSL138CentreIntervalV1 (enclosed lower_mem_entry)

local notation "P" => precision
local infixl:65 " +ᵢ " => Iv.add
local infixl:65 " -ᵢ " => Iv.sub
local infixl:70 " *ᵢ " => Iv.mul P

def nearFast (i j : Fin 719) : Iv :=
  Iv.sum univ fun b =>
    (applyColumnIv (nearCached b) i *ᵢ applyColumnIv (nearCached b) j).div P (denomData b)

theorem nearFast_eq (i j : Fin 719) : nearFast i j = nearGramIv i j := by
  simp only [nearFast, nearGramIv, normNearIv, nearCached_eq, denomData_eq]

def tailFast (n m : Band) : Iv :=
  tailGramFast n m *ᵢ (c1Iv *ᵢ tIv n *ᵢ tIv m +ᵢ c0Iv)

theorem tailFast_eq : tailFast = tailIv := by
  funext n m
  simp only [tailFast, tailIv, tailGramFast_eq]

def lowerFast (i j : Fin 719) : Iv :=
  Iv.exact P 63 *ᵢ compressIv (fun n m => entryIv n m) i j -ᵢ nearFast i j -ᵢ
  compressIv farCached i j -ᵢ compressIv tailFast i j -ᵢ
  (if i = j then allowanceIv else Iv.exact P 0)

theorem lowerFast_eq (i j : Fin 719) : lowerFast i j = lowerIv i j := by
  unfold lowerFast lowerIv
  rw [nearFast_eq, farCached_eq, tailFast_eq]

/-- One rounded interval for two directed targets. The real form is symmetric,
but pivot compression and outward rounding need not commute with transpose. -/
def checkPair (E : Fin 719 → Fin 719 → Entry) (i j : Fin 719) : Bool :=
  let x := lowerFast i j
  enclosed x (E i j) && enclosed x (E j i)

theorem centre_of_upper (E : Fin 719 → Fin 719 → Entry)
    (h : ∀ i j, i ≤ j → checkPair E i j = true) (i j : Fin 719) :
    |lowerForm i j - ((E i j).mid : ℝ) / 2 ^ matrixBits| ≤
      ((E i j).rad : ℝ) / 2 ^ matrixBits := by
  rcases le_total i j with hij | hji
  · have hp := h i j hij
    simp only [checkPair, lowerFast_eq, Bool.and_eq_true] at hp
    exact lower_mem_entry i j (E i j) hp.1
  · have hp := h j i hji
    simp only [checkPair, lowerFast_eq, Bool.and_eq_true] at hp
    rw [lowerForm_symm i j]
    exact lower_mem_entry j i (E i j) hp.2

end AEGIS.CvSL138CentreFastV1

#print axioms AEGIS.CvSL138CentreFastV1.lowerFast_eq
#print axioms AEGIS.CvSL138CentreFastV1.centre_of_upper
