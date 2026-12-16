# Batch 043 · Local IDs 265–269

16 December 2026 · [Results](../../RESULTS.md) · [Earlier review](../042/README.md)

Five partial results. The source blobs agree with the inventory. The Latin-square reports distinguish full transversals, near-transversals and complete families of mutually orthogonal squares.

| Local ID | Result and exact test | Last submission examination, 16 December |
|---|---|---|
| [265](265.md) | [First gcd jump](Jump43.md) and [translated sieve](sieve.py) | [535](https://github.com/google-deepmind/formal-conjectures/pull/535) has the equivalences. The possibility of a first jump remains. |
| [266](266.md) | [115,338 three-row completions](odd.py) and a distance criterion | [3516](https://github.com/google-deepmind/formal-conjectures/pull/3516) added the question. No general odd-order proof. |
| [267](267.md) | [Prime-order symmetries at order eleven](eleven.py) | [7893](https://github.com/google-deepmind/formal-conjectures/pull/7893) concerns cyclic cases. Asymmetric squares are still outside the argument. |
| [268](268.md) | [Binary extensions](near.py) of order six tolerate seventeen edits at order twelve | [10065](https://github.com/google-deepmind/formal-conjectures/pull/10065) concerns multiplicity. General order twelve remains uncovered here. |
| [269](269.md) | [Defect bound for a projected family](mols.py) | [4449](https://github.com/google-deepmind/formal-conjectures/pull/4449) added the problem. [9511](https://github.com/google-deepmind/formal-conjectures/pull/9511) concerns a pair of squares. A complete family is a stronger requirement. |

No eligible submission in either upstream project. The update search since 05:30 UTC identified no change requiring resubmission. The earlier reference branches in [040](../040/README.md) remain pending.

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite043.log). Both runs produced identical logs. The final near-transversal script was also rerun separately. [Twelve named declarations](../../checks/Jump43.json) passed standalone Lean 4.16.0 checks for ID 265. The transfer to the indexed factorial sum is written. No Lean certificate for the Latin-square arguments.

Next pending local IDs are 270–274.
