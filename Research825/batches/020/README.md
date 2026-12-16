# Batch 020 · Green 72–74

16 December 2026 · [Previous](../019/README.md) · [Queue](../state.json)

| ID | Result and boundary | Replay |
|---|---|---|
| [102](102.md) | Partial. Six consecutive steps discarding one old point each are impossible. Full grids may change more extensively | [Extensions](eventual.py) |
| [103](103.md) | External affirmative answer. A written argument via Dold gives domain dimension four and a simultaneous version | [Fourier checks](smooth.py) |
| [104](104.md) | Partial. Exact finite counting and sharp examples in dimension three through side six | [Certificates](exact.py) |
| [105](105.md) | Partial. Sharp order in dimensions up to four and a counting bound above that | [Quadratic pencil](order.py) |
| [106](106.md) | Partial. The requested inequality for every fixed dimension up to 200 via lattice indices | [Coefficient enumeration](lattice.py) |

The [deterministic alteration lemma](Plane20.md) supplies a verified finite deletion step. To use it in 106, take the integer parameter to be the ceiling of the reciprocal of the sampling probability. Its reciprocal is asymptotic to that probability, and the strict margin in the expectation ratio absorbs rounding. The lattice estimate, geometric interpretation and limit arguments are separate written steps. The topology input for 103 is external. No upstream submission or priority claim.

Run `lake build`, `lake env lean batches/020/Plane20.lean`, `sh batches/020/replay.sh` and `python3 check_index.py` from the root. See the [axiom audit](../../checks/Plane20.json) and [finite replay](../../checks/finite020.log). The pinned modules for Green 72, 73 and 74 matched upstream at the checked revision.

Next IDs are 107–111.
