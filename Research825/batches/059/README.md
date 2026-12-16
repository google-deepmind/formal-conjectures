# Batch 059 · Local IDs 345–349

16 December 2026 · [Prior review](../058/README.md) · [Results](../../RESULTS.md)

The five sources matched the inventory. All five results remain partial.

| ID | Evidence and replay | Reason for withholding a PR |
|---|---|---|
| [345](345.md) | [Curvature sieve](five.py) and [divisibility](Five59.md) | The parameter triangle is unbounded. |
| [346](346.md) | [Composite prefixes and shifted classes](bunya.py) | A disputed estimate fails. The specified shift remains open. |
| [347](347.md) | [Static table count](busy.py) | Reachability fails to decide halting. |
| [348](348.md) | [Cyclotomic obstruction at order 446](butson.py) | A symmetry class survives and arbitrary constructions are unrestricted. |
| [349](349.md) | [Totient exchanges](totient.py) | Factorial divisibility and available exchanges are extra conditions. |

Lean 4.16.0 built the local project. All [six axiom checks](../../checks/Five59.json) passed with propext and Quot.sound. The proof imports Step58 and shows divisibility by 100800. The transfer to the Mathlib statement is written only.

Two fixed-source [replays](replay.sh) agreed with the [recorded output](../../checks/finite059.log). The update searches on both upstreams since 13:03 UTC surfaced no changes to the earlier dispositions through 058. See individual reports for source PRs and author credits. No new PR sent.

Next pending local IDs are 350–354.
