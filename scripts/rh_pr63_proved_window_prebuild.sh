#!/usr/bin/env bash
# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
# Reuse PR606 exact import closure; compile the already-proved 693/2000 window
# into the same module search path without weakening the official RH target.
set -euo pipefail
ROOT="$(pwd)"
OUT="$1"
WINDOW_SHA="2c3d041b633147ec97c7ef753aa9d157a47bb9f5"
WBASE="$ROOT/.aegis-window/sovereign-omega-v2/formal/bridges/lean"
BASE="$ROOT/.aegis-base/sovereign-omega-v2/formal/bridges/lean"
SRC="$ROOT/AegisRH/PR606/Source"
COMPAT="$ROOT/AegisRH/PR606/Compat"
LOCAL="$ROOT/AegisRH/PR606"
if [[ -v RH_WINDOW_SRC_OVERRIDE ]]; then SRC="$RH_WINDOW_SRC_OVERRIDE"; fi
if [[ -v RH_WINDOW_COMPAT_OVERRIDE ]]; then COMPAT="$RH_WINDOW_COMPAT_OVERRIDE"; fi
OVERLAY="$ROOT/AEGISOverlay"
WIN="$ROOT/AegisRH/SmallWindow"
WORKTMP="${RUNNER_TEMP:-${TMPDIR:-/tmp}}"
ORDER="$WORKTMP/rh-pr63-proved-window-closure.order"
AUDIT="$WORKTMP/rh-pr63-proved-window-axioms.lean"
LOG="$WORKTMP/rh-pr63-proved-window-axioms.log"
test "$(git -C "$ROOT/.aegis-window" rev-parse HEAD)" = "$WINDOW_SHA"
test -f "$WIN/RHSmallWindowCanonicalJoinV1.lean"
test -f "$OVERLAY/RHWindow693Over2000V1.lean"
mkdir -p "$OUT"

# Select the same compatibility source that the preceding PR606 stage compiled.
python3 "$ROOT/scripts/rh_pr63_sources.py" plan --critical-line --target RHSmallWindowCanonicalJoinV1 --target RHRestrictedWeilCriterionV13 \
  "$WIN" "$OVERLAY" "$COMPAT" "$SRC" "$LOCAL" "$WBASE" "$BASE" > "$ORDER"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$OUT:$WIN:$OVERLAY:$COMPAT:$SRC:$LOCAL:$WBASE:$BASE:$ROOT:$ROOT/.li/.lake/build/lib/lean:$BASE_LEAN_PATH"
python3 "$ROOT/scripts/rh_pr63_sources.py" compile "$ORDER" "$OUT"

cat > "$AUDIT" <<'LEAN'
import RHSmallWindowCanonicalJoinV1
import RHRestrictedWeilCriterionV13
-- A stale port with c > 1 can pass #print axioms but cannot typecheck this application.
#check fun (f : WeilCompactSmoothGV1) =>
  AEGIS.WeilFixedLineGammaXSpaceV10.half_fixed_line_digamma_plus_gamma_eq_arch_v10
    f (1 / 2) (by norm_num)
#print axioms AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13
#print axioms AEGIS.RHSmallWindowCanonicalJoinV1.window_one_over_64_of_693_over_2000_v1
#print axioms AEGIS.RHSmallWindowCanonicalJoinV1.universal_zero_quadratic_of_above_693_over_2000_v1
#print axioms AEGIS.RHSmallWindowCanonicalJoinV1.riemannHypothesis_of_above_693_over_2000_v1
LEAN
for module in WeilFixedLineGammaFubiniV10 WeilFixedLineGammaXSpaceV10 \
  WeilFixedLineGammaAssemblyV10 WeilFixedLineCompletedGammaV10 \
  RHSmallWindowCanonicalJoinV1 RHRestrictedWeilCriterionV13; do
  leanchecker -v "$module"
done
lean --trust=0 "$AUDIT" > "$LOG" 2>&1
python3 "$ROOT/scripts/verify_rh_overlay_axioms.py" "$AUDIT" "$LOG"
echo 'RH_PROVED_WINDOW_IMPORT=PASS; LARGE_WINDOW_PREMISE=NOT_ASSUMED'
