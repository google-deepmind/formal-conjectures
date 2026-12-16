# Batch 015 · Binary sumsets and Gowers norms

16 December 2026 · [Previous](../014/README.md) · [Next](../016/README.md) · [State](../state.json)

| Local ID | Problem | Result |
|---|---|---|
| [076](076.md) | Green 51 | Written exact evaluation by independence polynomials and Boolean inversion, with sharp thresholds near half density |
| [077](077.md) | Green 52 | Partial. A partition dichotomy and exact constants through three translates |
| [078](078.md) | Green 53 | Partial. Block balancing and a Walsh lower bound on any universal function |
| [080](080.md) | Green 56 | Written negative answer at order three for the prime-uniform exponent |
| [081](081.md) | Green 56, fixed prime | Partial. External cubic case and necessary growth of the exponent |

ID 079 had [already received an external answer](../reconciliation/079.md). All four [modules](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched their pinned blobs. The evaluation in 076 does not settle the asymptotic behaviour at general densities.

## Review of 080

| Source condition | Construction or check |
|---|---|
| Universal s followed by a positive C | Choose s = 2 and allow any C |
| Prime greater than s, then prefactor c | Choose p large as a function of C before accepting any positive c |
| Dimension and 1-bounded function | Take n = 2m after c and a unit phase supported on a product of digit sets |
| Normalized real cube average | On the support, the alternating phase cancels. Off it the product vanishes. The threshold is raised to the eighth power. |
| Every polynomial of degree at most two | The decomposition includes constants, pure quadratics and all mixed terms. Independent Cauchy and Gauss-sum arguments suffice. |
| Fixed prime reading | The construction forces growth with p. It does not exclude constants chosen after p. |

An independent review checked the two formulations, the counts in the pivot argument and the normalization. [Eight named checks](../../checks/Digits.json) verify the [digit component](Digits.md) in Lean 4.16.0. The [dependency record](ledger080.json) resolves paths from the project root and checks the written argument's inputs. A complete Lean proof of the indexed theorem's negation remains outstanding. No claim of priority or upstream acceptance is made.

Run `lake build`, `lake env lean batches/015/Digits.lean`, `sh batches/015/replay.sh` and `python3 check_index.py` from the root. See the [finite log](../../checks/finite015.log).
