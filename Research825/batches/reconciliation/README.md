# Source comparison across all 825 statements · 15 December 2026

[Results](../../checks/source-scan.log) · [Stable inventory](../../index.csv) · [External update for 079](079.md)

The [export revision](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8) matches all 477 expected Git blobs. In the [comparison revision](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33), 806 declarations lie in byte-identical modules. Of 19 in changed modules, 17 retain their open tag. Two changed to solved. The [754 answer](../../Research/Theta/README.md) was already credited. The other, [079](079.md), is recorded separately from the sequential batches. Neither needs a duplicate pull request. The strong BSD declarations 164 and 166 now have explicit finite-generation assumptions. Retain the original signatures in the inventory.

To reproduce from the repository root, run `python3 batches/reconciliation/scan.py PATH_TO_EXPORT_REVISION PATH_TO_COMPARISON_REVISION` with both source directories extracted. The script compares blob identities, declaration tokens and category attributes, disambiguating the BSD namespaces. Run `python3 batches/reconciliation/diagonal.py` for the separate sign-function test. The scan does not check transitive imports, read every external proof or establish that a statement retaining an open tag remains unresolved in the literature. It does not advance the individual research queue.

A [concurrent note on 720](720.md) arrived during this work. Its separate partial status and follow-up are preserved. Run `python3 batches/reconciliation/ternary.py` from the root to reproduce the additional check.
