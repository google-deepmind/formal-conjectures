# Batch 033 · Rule 30, decimal primes and symbol length

16 December 2026 · [Previous](../032/README.md) · [Queue](../state.json)

| ID | Partial result | Exact experiment | Upstream review |
|---|---|---|---|
| [212](212.md) | Conditional collision bound for center bias | [Spatial census](frequency.py) | [4377](https://github.com/google-deepmind/formal-conjectures/pull/4377) states the problem. The asymptotic estimate remains open. |
| [213](213.md) | Composite blocks beyond any fixed sieve and [nine Lean lemmas](Decimal33.md) | [Prefix and CRT tests](wellin.py) | [5169](https://github.com/google-deepmind/formal-conjectures/pull/5169) states the problem. Composite blocks do not establish or exclude infinitely many prime terms. |
| [214](214.md) | Lower bounds and exact individual lengths | [Signed expansion](wedge.py) | [5546](https://github.com/google-deepmind/formal-conjectures/pull/5546) states all three questions. No general threshold computed. |
| [215](215.md) | Ramification-dependent upper bound in degree three | [Interpolation](bounded.py) | Same PR. The cost depends on the class. |
| [216](216.md) | Uniformity reduces to compression of generic sums | [All coordinate classes modulo six](uniform.py) | Same PR. No compression bound independent of height and prime. |

All three source files matched the pinned Git blobs. No submission of these five partial results qualified. The [batch 032 retrospective](../032/Upstream.md) is a dated snapshot. Since that check, AItoBit's [bibliographic PR 10651](https://github.com/google-deepmind/formal-conjectures/pull/10651) for batch 019 passed the [upstream build](https://github.com/google-deepmind/formal-conjectures/actions/runs/49706037299) and was marked ready for review. The references leave the problem tags unchanged.

Run `lake build`, `lake env lean batches/033/Decimal33.lean`, `sh batches/033/replay.sh` and `python3 check_index.py` from the root. See [axiom lists](../../checks/Decimal33.json) and [finite output](../../checks/finite033.log). The combined log incorporates separately executed replays. Next IDs are 217–221.
