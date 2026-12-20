#!/bin/bash
# Run in a clean checkout of leanprover-community/mathlib4 at 8f9d9cff6bd728b17a24e163c9402775d9e6a365
# after lake exe cache get. External proof credited to its original authors.
set -euo pipefail
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
curl -fsSL "https://raw.githubusercontent.com/tadamcz/mean-value-problem/15e07155da81c4bff042981aa031575f2896e341/MeanValueProblem/Resolutions/MeanValueProblem.lean" -o "$tmpdir/Replay.lean"
test "$(git hash-object "$tmpdir/Replay.lean")" = "3f8bde13027409c48ac69a6d1f0390257de1377a"
cat >>"$tmpdir/Replay.lean" <<'LEAN'

namespace Batch092

theorem exact_disproof : ¬ (∀ (p : Polynomial ℂ), 2 ≤ p.degree → ∀ z : ℂ,
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ ‖p.derivative.eval z‖) := by
  intro h
  exact MeanValueProblem.mean_value_problem.disproof (fun p hp z _ => h p hp z)

#print axioms MeanValueProblem.mean_value_problem.disproof
#print axioms exact_disproof

end Batch092
LEAN
lake env lean "$tmpdir/Replay.lean" | tee "$tmpdir/log"
test "$(grep -c 'depends on axioms' "$tmpdir/log")" -eq 2
! grep -E 'sorryAx|native_decide|admit' "$tmpdir/log"
