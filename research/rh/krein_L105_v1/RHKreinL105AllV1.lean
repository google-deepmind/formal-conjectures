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

import RHKreinL105Batch000
import RHKreinL105Batch001
import RHKreinL105Batch002
import RHKreinL105Batch003
import RHKreinL105Batch004
import RHKreinL105Batch005
import RHKreinL105Batch006
import RHKreinL105Batch007
import RHKreinL105Batch008
import RHKreinL105Batch009
import RHKreinL105Batch010
import RHKreinL105Batch011
import RHKreinL105Batch012
import RHKreinL105Batch013
import RHKreinL105Batch014
import RHKreinL105Batch015
import RHKreinL105Batch016
import RHKreinL105Batch017
import RHKreinL105Batch018
import RHKreinL105Batch019
import RHKreinL105Batch020
import RHKreinL105Batch021
import RHKreinL105Batch022
import RHKreinL105Batch023
import RHKreinL105Batch024
import RHKreinL105Batch025
import RHKreinL105Batch026
import RHKreinL105Batch027
import RHKreinL105Batch028
import RHKreinL105Batch029
import RHKreinL105Batch030
import RHKreinL105Batch031
import RHKreinL105Batch032
import RHKreinL105Batch033
import RHKreinL105Batch034
import RHKreinL105Batch035
import RHKreinL105Batch036
import RHKreinL105Batch037
import RHKreinL105Batch038
import RHKreinL105Batch039
import RHKreinL105Batch040
import RHKreinL105Batch041
import RHKreinL105Batch042
import RHKreinL105Batch043
import RHKreinL105Batch044
import RHKreinL105Batch045
import RHKreinL105Batch046
import RHKreinL105Batch047
import RHKreinL105Batch048
import RHKreinL105Batch049
import RHKreinL105Batch050
import RHKreinL105Batch051
import RHKreinL105Batch052
import RHKreinL105Batch053
import RHKreinL105Batch054
import RHKreinL105Batch055
import RHKreinL105Batch056
import RHKreinL105Batch057
import RHKreinL105Batch058
import RHKreinL105Batch059
import RHKreinL105Batch060
import RHKreinL105Batch061
import RHKreinL105Batch062
import RHKreinL105Batch063
import RHKreinL105Batch064
import RHKreinL105Batch065
import RHKreinL105Batch066
import RHKreinL105Batch067
import RHKreinL105Batch068
import RHKreinL105Batch069
import RHKreinL105Batch070
import RHKreinL105Batch071
import RHKreinL105Batch072
import RHKreinL105Batch073
import RHKreinL105Batch074
import RHKreinL105SignedTailV1
import RHKreinL105BridgeV1

/-!
# The `L = 21/20` Krein certificate, assembled

75 batch modules cover [0, 2351/10] and the signed estimate covers the remaining tail.
Evenness extends the estimate to negative frequencies. The bridge gives nonnegativity
of the zeta zero quadratic on every moment-zero packet with `2r < 21/20`.
-/

set_option autoImplicit false

namespace AEGIS.RHKreinL105AllV1
open AEGIS.RHKreinL105CheckerV1 AEGIS.RHKreinL105TailV1 AEGIS.RHKreinL105BatchV1
open AEGIS.RHKreinL105BridgeV1

theorem fcert_finite : ∀ t : ℝ, (((0 : ℚ)) : ℝ) ≤ t → t ≤ (((3000 : ℚ)) : ℝ) → 0 ≤ Fcert t :=
  AEGIS.L105SignedTail.finite_of_prefix (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue b000 b001) b002) b003) b004) b005) b006) b007) b008) b009) b010) b011) b012) b013) b014) b015) b016) b017) b018) b019) b020) b021) b022) b023) b024) b025) b026) b027) b028) b029) b030) b031) b032) b033) b034) b035) b036) b037) b038) b039) b040) b041) b042) b043) b044) b045) b046) b047) b048) b049) b050) b051) b052) b053) b054) b055) b056) b057) b058) b059) b060) b061) b062) b063) b064) b065) b066) b067) b068) b069) b070) b071) b072) b073) b074)

theorem tail_check : tailCheck 120 256 3000 = true := by decide +kernel

theorem zero_quadratic_nonneg_width_21_20
    (g : WeilCompactSmoothGV1) (hmom : WeilMomentConditionsV1 g) (r a : ℝ) (hr : 0 ≤ r)
    (hrL : 2 * r < 21 / 20) (hw : AEGIS.RHDyadicDiagonalV13.HalfWidthAt g r a) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re :=
  zero_quadratic_nonneg_L105 (fun t h0 h1 => fcert_finite t (by simpa using h0) (by simpa using h1))
    120 256 tail_check g hmom r a hr hrL hw

end AEGIS.RHKreinL105AllV1

#print axioms AEGIS.RHKreinL105AllV1.zero_quadratic_nonneg_width_21_20
