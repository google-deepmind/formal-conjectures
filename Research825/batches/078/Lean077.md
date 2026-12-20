# ID 438 · Corrected Lean audit

[CI run 50623430342](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50623430342) succeeded against upstream ecc6eb8fff91580c0a16ad135adae1d1323b2c35. The [workflow](https://github.com/AItoBit/Formal-Conjectures-825/blob/ef12b02b3ed0786c1f653c58f0f7195a0035fbb2/.github/workflows/verify-077.yml) contains the checked [source](../077/Front.lean), compared byte for byte after stripping YAML indentation. SHA-256 139b2c279fc3ca5645b9a6a7a3b72c8ced24109b63f4897d805f18702de8bb0b.

The first version failed on documentation and rewriting. [The second run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50622899007) failed in the one-step equivalence. Its placeholder dependencies are invalid as evidence. Separating the directions in an auxiliary arithmetic fact resolved the failure. With warnings as errors, the successful output was

```
Build completed successfully (9217 jobs).
2026-12-20T12:15:44.9853828Z 'Batch077.step' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T12:15:44.9866376Z 'Batch077.front' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T12:15:44.9869224Z 'Batch077.cone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The lemmas use the exact Gilbreath recurrence, including the positive-order quantifier. They prove a one-step criterion, a reformulation and a conditional propagation theorem. The source conjecture is never used as a premise. The finite Python computation has no kernel certificate here and the all-orders assertion is unresolved. No submission of a solution.
