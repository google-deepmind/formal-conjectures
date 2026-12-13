# AEGIS #606 → Formal Conjectures fork port

## Original import

The revisions below identify the initial port of `Aegis-Omega/AEGIS-OMEGA#606`.
Use the current PR head for replay. `PORT_MANIFEST.json` records the original import.

- upstream PR: #606
- upstream base: `cfe368ce2ffa0d196a4319c02b956997edf9f3fa`
- upstream exact head: `589adf0480bd4d7c12c9828027ea6228398377f4`
- fork base: `02da1ad1288b4881ea1f8e575fbe84af7db04364`
- imported upstream changed files: 54
- imported Lean bridge files: 50
- imported upstream workflow snapshots: 3
- imported test files: 1

## Replay PR #10170

From the checkout, first verify the fork and the exact revision. Use the PR head for
the AEGIS workflows. The upstream build can also test a synthetic merge commit.

```sh
repo=google-deepmind/formal-conjectures
gh pr view 10170 --repo "$repo" --json headRepositoryOwner,headRefName,headRefOid,baseRefOid
sha=$(gh pr view 10170 --repo "$repo" --json headRefOid --jq .headRefOid)
test "$(git rev-parse HEAD)" = "$sha" || exit 1
git status --short
gh run list --repo "$repo" --event pull_request --commit "$sha" --limit 100
gh run list --repo Aegis-Omega/formal-conjectures --event push --commit "$sha"
```

Match the run, job and attempt to the revision before interpreting a failure.
The two commands list different events. A startup failure with zero jobs gives
no Lean result. Check the run summary’s **Annotations** if the job list
is empty. On fork `main`, the build uses the local Lean matcher. Pages
deployment and the upstream notification are both disabled for that push.
The files in `UpstreamWorkflows/` are historical snapshots.
The active workflows are in [`.github/workflows`](../../.github/workflows).

## Source and proof order

1. [PR606 replay](../../.github/workflows/aegis-pr606-fork-replay-v1.yml) checks
   the exact head, pinned AEGIS base, Li provider, Lean and Mathlib. It selects
   every module in `Source/` and the fork bridge `V13Scratch` as roots.
   [Direct replay](../../.github/workflows/aegis-rh-deepmind-target-direct-v1.yml)
   first checks the official declaration, then targets `RHRestrictedWeilCriterionV13`.
2. Both use `scripts/rh_pr63_sources.py plan --critical-line`. For flat imports
   the four staged Gamma sources with `0 < c` have priority, then `Compat/`,
   `Source/`, this directory and the pinned base. Qualified imports resolve
   from the repository root. Lean reads the headers. The resulting TSV lists
   dependencies before consumers, source paths, SHA-256 and dependency hashes.
   PR606 uses the plan and planner for the cache key and verifies provider
   binaries, output files and sidecars before reusing a module.
3. PR606 checks `Test/WeilAutocorrelationMellinV11Spec.lean` and the kernel
   and axioms of `V13Scratch`. Both routes pass their initial plan as the
   second argument to `scripts/rh_pr63_proved_window_prebuild.sh`. The window
   plan inserts `AegisRH/SmallWindow` and `AEGISOverlay` before `Compat/`
   and the pinned window source before the base. A change in the selected
   source or transitive dependencies of any shared module stops replay.
4. The small-window join proves a conditional implication above `693/2000`.
   For the larger closed endpoint use the [L105 assembly](../../research/rh/krein_L105_v1/README.md#closed-endpoint).
   The official proof check inspects
   [`RiemannHypothesis.riemannHypothesis`](../../FormalConjectures/Millennium/RiemannHypothesis.lean)
   separately. `OFFICIAL_RH_PLACEHOLDER` means its body contains a placeholder.
   Passing the bridge or building the conjecture collection cannot discharge it.

## Regression tests

Run the first command in the Python job and the second after installing the
repository's pinned Lean toolchain. PR606 runs the source-selection tests and the Lean integration suite.

```sh
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/rh_pr63_lean_tests.py -v
```
