# Batch 038 · Local IDs 237–241

16 December 2026 · [Results](../../RESULTS.md) · [Earlier review](../037/Review.md) · [Pre-batch decisions](../034/Review.md)

Five source blobs agree with the inventory. Four entries have partial results. The fifth has an external algorithmic answer. No complete new Lean solution is claimed.

| ID | Evidence and replay | Latest upstream examination on 16 December |
|---|---|---|
| [237](237.md) | [Twin-center mass](dubner.py) and exact coverage through 600,002 | [3654](https://github.com/google-deepmind/formal-conjectures/pull/3654) concerns the statement. No proof of the required lower bound or new computational record. |
| [238](238.md) | Integral rank systems and [97,155 tests](egh.py) in characteristic two | [9395](https://github.com/google-deepmind/formal-conjectures/pull/9395) closed on special cases. Neither the characteristic-zero reference nor these tests cover the target across fields. |
| [239](239.md) | An absolute gap of 1/16 for equitable tight clique partitions and a [block check](energy.py) | [7387](https://github.com/google-deepmind/formal-conjectures/pull/7387) added the statement. Our argument needs a partition. |
| [240](240.md) | Kitamura's external algorithm and a separate [prime-power reduction](exponent.py) | [8097](https://github.com/google-deepmind/formal-conjectures/pull/8097) already proposes the answer. [10584](https://github.com/google-deepmind/formal-conjectures/pull/10584) covers related cases. We did not rebuild the archived proof. |
| [241](241.md) | [Below two](fusible.py), [the endpoint](One.md), [scaled Lean proof](Fusion38.md), [candidate extension](Further.md) and [test](band.py) | [103](https://github.com/google-deepmind/formal-conjectures/pull/103) is earlier work. The indexed theorem needs arbitrary successor pairs. |

All five searches cover Formal Conjectures and openai/math. No qualifying new submission found. The prior registers remain in force for unchanged IDs. A follow-up search of DeepMind PR updates since 04:30 UTC returned 10649, 10663 and 10664. Of these only AItoBit's [10663](https://github.com/google-deepmind/formal-conjectures/pull/10663) affects a previous decision here, ID 227. It remains an open bibliographic update. The other two address Property B and Erdős 1085. This review does not certify external proofs.

Run [replay.sh](replay.sh) with Python 3 and compare [outputs](../../checks/finite038.log). The extra mesh tests 4,096 ticks in [2, 9/4). It uses the binary classification below two and both parents on the grid above two. It checks canonical witnesses except at the last tick, where the designated parents require half ticks. [Nine axiom reports](../../checks/Fusion38.json) cover only the standalone scaled tree model. Lean 4.16.0 built the local project. No compilation of the full upstream mathlib project is implied.

Next pending local IDs are 242–246.
