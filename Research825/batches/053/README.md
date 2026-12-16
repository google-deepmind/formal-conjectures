# Batch 053 · Local IDs 315–319

16 December 2026 · [Prior review](../046/Review.md) · [Previous batch](../052/README.md) · [Results](../../RESULTS.md)

All five results are partial. The three upstream source files agree with the catalog. For 316 the referenced theorem is Erdős 830 part i. The linked reports record sources, third-party PRs, failed approaches and next steps.

| Local ID | Evidence | Reason for withholding a solution PR |
|---|---|---|
| [315](315.md) | [Product bound](coprime.py) above ten to the 109th power using Hagis for mixed parity | No control over arbitrary larger products. |
| [316](316.md) | [Euler family](infinite.py) and failure of fixed prime sieves | Simultaneous primality remains open. |
| [317](317.md) | [Forbidden valuation class](mixed.py) and [Lean proof with explicit hypotheses](Mixed53.md) | Other residues and the Mathlib bridge remain. |
| [318](318.md) | [Multiplication costs](moves.py) with unbounded conjugations | Lower bounds still allow trivializations. |
| [319](319.md) | [16,384 certified primes](gaps.py) in a finite interval | No uniform bound. |

The five Python experiments ran twice with matching [output](../../checks/finite053.log). The local project built on Lean 4.16.0 and all [15 named axiom checks](../../checks/Mixed53.json) passed. The Lean results concern 317 alone.

The [pre-batch review](../034/Review.md), subsequent registers through 052 and RESULTS.md remain the baseline. Both upstream PR update searches since 07:04 UTC returned no changes to earlier decisions. The five AItoBit documentation proposals through 051 still lack the upstream build and human descriptions. No eligible new bibliographic or solution submission was identified. No PR sent.

Next pending local IDs are 320–324. For 320 distinguish eventual validity from the finite interval in 319.
