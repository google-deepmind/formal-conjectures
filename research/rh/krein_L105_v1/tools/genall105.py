import argparse
import json
from pathlib import Path
from fractions import Fraction as Q
parser = argparse.ArgumentParser()
parser.add_argument('--signed-tail', action='store_true',
                    help='Use the analytic bound from 2351/10 after the initial 75 batches.')
args = parser.parse_args()
R=str(Path(__file__).resolve().parents[1])
B=json.loads((Path(__file__).resolve().parent / 'batches105.json').read_text(encoding='utf-8'))
HDR=(Path(R)/'RHKreinHatAtV1.lean').read_text().split('-/')[0]+'-/\n'
if not B or any(name != f'RHKreinL105Batch{i:03d}' or not indices for i,(name,indices) in enumerate(B)):
    raise ValueError('L105_INVALID_BATCH_MANIFEST')
if args.signed_tail:
    design = json.loads((Path(R) / 'tools/design105F.json').read_text())
    if len(B) != 116 or [k for _, ids in B[:75] for k in ids] != list(range(207)):
        raise ValueError('L105_SIGNED_PREFIX_MISMATCH')
    if Q(design[206]['hi']) != Q(2351, 10) or Q(design[207]['lo']) != Q(2351, 10):
        raise ValueError('L105_SIGNED_CUTOFF_MISMATCH')
    B = B[:75]
imports="\n".join(f"import {nm}" for nm,_ in B)
e=f"b{0:03d}"
for k in range(1,len(B)): e=f"(glue {e} b{k:03d})"
coverage = "cover the interval [0, 3000]"
if args.signed_tail:
    imports += "\nimport RHKreinL105SignedTailV1"
    e = "AEGIS.L105SignedTail.finite_of_prefix " + e
    coverage = "cover [0, 2351/10] and the signed estimate covers the remaining tail"
s=HDR+f"""
{imports}
import RHKreinL105BridgeV1

/-!
# The `L = 21/20` Krein certificate, assembled

{len(B)} batch modules {coverage}.
Evenness extends the estimate to negative frequencies. The bridge gives nonnegativity
of the zeta zero quadratic on every moment-zero packet with `2r < 21/20`.
-/

set_option autoImplicit false

namespace AEGIS.RHKreinL105AllV1
open AEGIS.RHKreinL105CheckerV1 AEGIS.RHKreinL105TailV1 AEGIS.RHKreinL105BatchV1
open AEGIS.RHKreinL105BridgeV1

theorem fcert_finite : ∀ t : ℝ, (((0 : ℚ)) : ℝ) ≤ t → t ≤ (((3000 : ℚ)) : ℝ) → 0 ≤ Fcert t :=
  {e}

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
"""
# The historical 116-batch assembly is SHA-pinned by consolidated_v1.
destination = Path(R) / 'signed' if args.signed_tail else Path(R)
destination.mkdir(exist_ok=True)
(destination / 'RHKreinL105AllV1.lean').write_text(s, encoding='utf-8')
print('written', len(B))
