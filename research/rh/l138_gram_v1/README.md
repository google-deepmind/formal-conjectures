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

* `CvSL138SuffixV1.tail_ok` checks the whole principal block 704 through
  718 by kernel reduction. This covers 120 pairs and 225 ordered entries.
  The lower bound of each diagonal minus the sum of the upper absolute
  bounds off that diagonal is at least 267. The calculation subtracts one
  unit of radius for every entry, including the diagonal.
* `CvSL138DominanceV1.supported` uses symmetry and the two-term norm
  inequality to convert those row bounds to a complex quadratic bound.
  `CvSL138SuffixV1.lower` gives `267 * ∑ i ∈ block, ‖z i‖^2 ≤ form lowerForm z`
  for every vector supported on the block. `gap` transfers the same bound
  to the perturbed matrix under the stated box hypotheses.
* `CvSL138SuffixV1.assemble` combines a check of rows 0 through 703 with
  the checked suffix once the 225 entries of the witness are identified
  with the block. The lookup outside the block is never used for that proof.

The remaining 704 upper rows include all couplings to the last 15 modes.
A proof of their interval checks and a Lean identification with the packed
witness are still required for this route. The block estimates do not
establish the full window or the Riemann hypothesis.

## Reflection in the full band

The compressed ordering omits 0 and +1. Reversing those 719 coordinates
changes the form. The kernel verifies that the last diagonal entry exceeds
the first by more than 1/400. Reflect the lifted vector x on −360,…,360
instead. For δ = 331193072669257693603099 / 2^112 and x± the two parity
projections, `lower_identity` gives

    form lowerForm z = sector x⁺ + sector x⁻ + δ (‖x₀‖² + ‖x₁‖²).

Here `sector x` subtracts δ times the full squared norm from the centred
form. The mixed term before this correction is exactly the rank-one
expression in `rank_one`. The theorem `gap_bound` transfers the identity
as a lower bound under the entry and tau enclosures.

`mix_bijective` proves that the 360 even and 359 odd coordinates cover
all complex inputs. Given a factor F and nonnegative signed residual row
sums, `weighted` bounds the corrected form below by

    (255 / 2^42) ‖x⁺‖² + (311 / 2^35) ‖x⁻‖².

The residual includes all cross-sector entries. This replay checks the
implication. It does not discharge the 719 residual row inequalities.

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
three pinned dependencies and twelve modules here with `--trust=0`, checks the
printed axioms and runs `leanchecker` on the release endpoint and the twelve local
modules. This is a targeted replay with imported objects. It does not rebuild
the 868 historical modules or run the full project build.
Before compiling, Python also compares the literal submatrix with the
15 rows of `lean/generated/CvSL138Rows704V1.lean.src` from the pinned commit.
The comparison is separate from the Lean proof of the bound, which uses
direct enclosures of the real form.
