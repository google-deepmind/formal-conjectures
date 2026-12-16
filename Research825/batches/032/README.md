# Batch 032 · Prefix counts, inverse orbits and graph cuts

16 December 2026 · [Previous](../031/README.md) · [Queue](../state.json) · [Upstream review](Upstream.md)

| ID | Partial result | Exact experiment |
|---|---|---|
| [206](206.md) | [Twelve Lean lemmas](Counts32.md) on Antihydra, plus written first-loss counts | [Residue lifts](passage.py) |
| [207](207.md) | BMO 5 cannot hit at a level at most 100 million | [Ternary inverse sieve](bmo5.py) |
| [208](208.md) | An avoiding BMO 8 orbit cannot have a branch tail of period at most seven | [Bounded integer errors](bmo8.py) |
| [210](210.md) | Second cycle for at most six complete chord components and a saturated family | [Tour counts](cycles.py) and [cut search](cuts.py) |
| [211](211.md) | Necessary spatial entropy bound for eventual least periods two or three | [Strip enumeration](rule.py) |

All five indexed questions remain open here. The three source files matched the pinned Git blobs. No submission of these partial results qualifies. The separate [documentation PR for batch 019](https://github.com/google-deepmind/formal-conjectures/pull/10651) concerns IDs 097 and 099.

Run `lake build`, `lake env lean batches/032/Counts32.lean`, `sh batches/032/replay.sh` and `python3 check_index.py` from the project root. [Axiom lists](../../checks/Counts32.json) and [finite output](../../checks/finite032.log) record the scope. The combined log incorporates separately executed replays. Next IDs are 212–216.
