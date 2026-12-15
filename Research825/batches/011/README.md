# Batch 011 · Green 39 and 40

15 December 2026 · [Previous](../010/README.md) · [Queue](../state.json) · [Index](../../index.csv)

All five entries remain partial. The [source modules](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched both indexed blob hashes. References and failed approaches are in the individual notes. Literature and PR searches were not exhaustive. No external proof was rebuilt and no upstream PR was opened.

| Local ID | Target | Progress |
|---|---|---|
| [056](056.md) | Green 39, factor 1.01 | With high probability every covering set of shifts expands under subtraction of every large probe set. Reflection gives a separate upper probability below 10⁻¹¹⁰ at 40 specific primes. |
| [057](057.md) | Green 39, general exponent | A prime projection reduces the full question to existence of a constant at exponent 1/2. |
| [058](058.md) | Green 40, linear divergence | A bounded density requires large rank overlap across every balanced column cut. |
| [059](059.md) | Green 40, density one | Near equality forces an approximate Steiner packing supported on kernel words. |
| [060](060.md) | Green 40, arbitrary centers | Shifted binary packings give strict savings over the optimized formula in Shapiro's Theorem 1.1 for both length limits. The resulting bounds still grow. |

### Verification

Run `lake build`, `lake env lean batches/011/Excess.lean`, `sh batches/011/replay.sh` and `python3 check_index.py` from the root with Lean 4.16.0 and Python 3.10+. See [six axiom checks](../../checks/Excess.json), [scope](056-lean.md) and [finite output](../../checks/finite011.log). The Lean module proves deterministic representation bounds for lists. It does not formalize the limit statements, the random-set proofs, the coding arguments or the upstream finite-set conversion. The full replay log combines the preceding suite and this batch run separately.

The next local IDs are 061–065. In particular 061 changes the length limit in the linear question. The all-length argument for arbitrary centers in 060 does not resolve it.
