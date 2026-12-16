# Batch 057 · Local IDs 335–339

16 December 2026 · [Prior review](../056/README.md) · [Results](../../RESULTS.md)

The four upstream source files matched the pinned catalog. IDs 337 and 338 have external affirmative answers. The other three remain partial.

| ID | Evidence and replay | Reason for withholding a solution PR |
|---|---|---|
| [335](335.md) | [Tree medians](bing.py), chart arguments and a category criterion | Higher-dimensional step missing, third-party #7476 addresses the domain. |
| [336](336.md) | [Exact cubic exclusion margins](landau.py) | Unrestricted Taylor tails remain. |
| [337](337.md) | [Kernel moments](kernel.py) and a near-endpoint lower bound | No local formal transport of OpenAI 079. |
| [338](338.md) | [Real-order transfer](three.py) | Core theorem external and #8005 already cites 078. |
| [339](339.md) | [Angular stability](four.py) and a [finite reduction](Bound57.md) | The remaining circumradii are outside the proved subcase. |

Lean 4.16.0 built the standalone model. [Eight named axiom checks](../../checks/Bound57.json) passed. Two [replays](replay.sh) agreed with the [log](../../checks/finite057.log). Neither the geometric construction nor the upstream Mathlib bridge was compiled. No SAT solver was used.

Two AItoBit documentation commits were read back with unchanged Lean text after removing comments. [336](https://github.com/AItoBit/formal-conjectures/commit/b2bc971463a35e376ae1122280a02f026ed3f288) removes the extra Bloch factor from the Landau comment. Third-party #10514 changes different bounds. [337–338](https://github.com/AItoBit/formal-conjectures/commit/cb5901031d39691a2e2e0f5d50f317127494d0e5) corrects the implication and points to external references. These fork branches need an upstream build and human review under the [project contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md). Neither is an upstream PR. The updated searches on both upstreams since 13:03 UTC yielded no change to the prior dispositions through 056.

Next pending local IDs are 340–344.
