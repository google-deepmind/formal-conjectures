# Lean checks for 074–076

The proof file contents match those embedded in each successful workflow. These runs used the dependencies of Formal Conjectures at ecc6eb8fff91580c0a16ad135adae1d1323b2c35 and warnings as errors. No upstream problem file with placeholders was needed for these eight lemmas. Each proof is limited to the statement in the linked file. The earlier failed Hills attempt has been superseded. The scan for proof placeholders, new axioms and native_decide covers only the three local files. The dependency lists below are from Lean.

## [FermatLinks.lean](../074/FermatLinks.lean)

[CI run 50616865421](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50616865421) · [workflow](https://github.com/AItoBit/Formal-Conjectures-825/blob/a660bc2bd3de1872c59f9af69faf87d6cff8dbd8/.github/workflows/verify-074.yml)

```text
'Batch074.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch074.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch074.unique_index' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [FibIndices.lean](../075/FibIndices.lean)

[CI run 50617331514](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50617331514) · [workflow](https://github.com/AItoBit/Formal-Conjectures-825/blob/ead83119a98fab2cdd2ac275b522eb188d3623e5/.github/workflows/verify-075.yml)

```text
'Batch075.divisor_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch075.prime_index' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## [Hills.lean](../076/Hills.lean)

[CI run 50618090972](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50618090972) · [workflow](https://github.com/AItoBit/Formal-Conjectures-825/blob/865d27bddc90c42f81ffc14f072823235182af27/.github/workflows/verify-076.yml)

```text
'Batch076.no_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch076.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Batch076.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```
