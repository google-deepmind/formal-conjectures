# Earlier results checked on 2026-12-20

Targeted review of six entries in RESULTS.md, using batch 070's decision register and the linked research notes. Checked [Formal Conjectures main](https://github.com/google-deepmind/formal-conjectures/tree/ecc6eb8fff91580c0a16ad135adae1d1323b2c35) and matching PRs in all states including drafts. These are historical checks, separate from the five new reviews. No author-reported Lean build was counted as a rerun.

| Local ID | Upstream record | Decision |
|---|---|---|
| 006 | Wentao Li's [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398), open documentation | Already covers OpenAI's bound for Green 9(ii). The argument in batch 001 applies the external result. No independent formal proof to submit. |
| 009 | AItoBit [#10592](https://github.com/google-deepmind/formal-conjectures/pull/10592), documentation merged Dec 17 | Main cites Cinna Davis. The exponent-100 transfer still depends on the external construction. No duplicate or status change from this check. |
| 209 | AItoBit [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579), documentation merged Dec 15 | Both finite models are now cited. The registry link on the unrestricted result cannot certify finiteness. See the new replay below. |
| 707 | shubhamphal [#9022](https://github.com/google-deepmind/formal-conjectures/pull/9022), open proposed refutation | Local reproduction uses the same two nine-mark rulers obstruction. No second submission. |
| 765 | wiseguy325 [#8687](https://github.com/google-deepmind/formal-conjectures/pull/8687), open proposed refutation | Robert Smith's volume 3,232,819,590 in the local notes differs from that PR's example. Both negate the same uniqueness claim. Our specialized certificate still needs the general statement bridge. |
| 775 | raidwaleed [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492), open proposed proof | The general regularity claim is covered. The registry entry already on main concerns the singleton identity case. No duplicate. |

The same searches in openai/math (green_9_ii, green_13, 677 with 255, Golomb, 2602.02349, 2604.22375) found no matching PR. ID 006 already draws on that project's manuscript 159. No verified change to a release artifact was identified.

## 209 · Finite magma replay

[vlad902's merged source verification](https://github.com/teorth/equational_theories/pull/1544) uses an order-197 reduction of [lukasimons' example](https://github.com/teorth/equational_theories/issues/1538). A new independent table check found 38,809 valid ordered pairs for E677 and 168 failures of E255. In particular, repeated right multiplication of 0 by 0 gives 4, then 3, then 1. This suffices to refute the universal finite implication. Reproduce the arithmetic with Python 3 on [Refutation940.lean](https://github.com/teorth/equational_theories/blob/c680a76783d26778c910823416cc40a48df7518d/equational_theories/Generated/All4x4Tables/Refutation940.lean) in the working directory.

```python
import json, re
from pathlib import Path
src = Path("Refutation940.lean").read_text(encoding="utf-8")
T = json.loads(re.search(r"\[\[[0-9,\[\]\s]+\]\]", src).group())
R = range(197)
assert len(T) == len(R) and all(len(row) == len(R) and set(row) <= set(R) for row in T)
assert all(T[y][T[x][T[T[y][x]][y]]] == x for x in R for y in R)
assert sum(T[T[T[x][x]][x]][x] != x for x in R) == 168
assert (T[0][0], T[4][0], T[3][0]) == (4, 3, 1)
```

[Current §5](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/CONTRIBUTING.md) permits a status-only change citing an established solution without a registry link, subject to waiting on any pending registry submission. [#9923](https://github.com/google-deepmind/formal-conjectures/pull/9923) was closed unmerged. A follow-up should check pending submissions, issue coverage and human review, negate the finite implication faithfully and build the changed module. Neither a fresh upstream build of such a change nor a matching registry check is established by this arithmetic replay.

