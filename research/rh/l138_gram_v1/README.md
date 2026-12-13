# Signed 13/8 matrix check

This directory uses the 719 coordinates of the compressed Gram matrix for
the log window of half-width 13/16. It is a separate calculation from L105.
The Git sources come from Aegis-Omega/formal-conjectures PR #101 at
`8ecbb8bad2418edb1aafaf90cf58caf83fc9d7e0`. The allowance comes from
[run 47645691140](https://github.com/Aegis-Omega/formal-conjectures/actions/runs/47645691140)
on `0f63645b9af3d7a7ffa91522f1d0fefef023b5ff`. That workflow checks out the source pin
`140181ebc48fa66fd12911cee10fa95622a0f12a`. That pin and PR #101 use the
same `codex_l138` tree `53db0b50f82fba829a95f99b93d737a0c97c610e`.

## Results and limits

* `CvSL138CheckedPairV1.allowance_checked` applies the released
  `CvSL138ModelSumsV2.allowance_ok` proof to the real perturbation bound.
  `transport` works in all 719 coordinates for every E and τ in the specified boxes.
* The mixed entry at (24,715) has the least slack in the integer comparison
  of the upper triangle with the witness. `entries` checks that entry and both
  diagonal entries by kernel reduction. In particular,
  `-1/8 ≤ lowerForm 24 715 ≤ -1/10`. The coordinates are zero-based.
* `pair_lower` proves a bound of `553 * ‖z 24‖² + 596 * ‖z 715‖²` on
  the real Hermitian form for complex vectors supported on those coordinates.
  `pair_gap` carries it to `compressedGap E τ` for all inputs within the boxes.
  These theorems do not assume `CentreIntervals`.
* `centre_of_upper` needs 258,840 interval evaluations to cover 516,961
  ordered entries. At each pair it tests both directed targets against the
  same enclosure. Only the real form uses transpose symmetry. The rounded
  enclosures can differ. `joinRanges` combines adjacent verified subranges.

The all-pairs Boolean check still needs a Lean proof. The two-coordinate bound
does not establish the full window or the Riemann hypothesis.

## Replay

Use Linux x86-64, Lean 4.33.1, the pinned Lake manifest and an installed Mathlib
at `0df444a360eaa60ab8c11dca51a86af692955474`. Use a checkout containing
the PR #101 commit. For a shallow checkout, fetch the commit first from the
fork. From the repository root, place the pinned release files in a new directory.

```bash
set -euo pipefail
p=research/rh/l138_gram_v1
assets=$(mktemp -d)
url=https://github.com/Aegis-Omega/formal-conjectures/releases/download
while read -r hash name; do
  part=${name#release-}
  tag=l138-models-run-47645691140-${part%.tar.gz}
  curl -fsSL "$url/$tag/$part" -o "$assets/$name"
  printf '%s  %s\n' "$hash" "$assets/$name" | sha256sum -c -
done < "$p/release.sha256"
python3 "$p/replay.py" "$assets"
```

Use `--project PATH` to select a separate, prepared Lake checkout. The script
verifies 26 release digests and the 868 individual object hashes. It compiles
three pinned dependencies and four modules here with `--trust=0`, checks the
printed axioms and runs `leanchecker` on the release endpoint and the four new
modules. This is a targeted replay with imported objects. It does not rebuild
the 868 historical modules or run the full project build.
