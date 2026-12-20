# Batch 077 · Local IDs 435–439

20 December 2026 · [Prior review](../076/README.md) · [Results](../../RESULTS.md)

Five partial results, including a common-fiber criterion and a finite Gilbreath certificate.

| ID | Evidence | Submission decision |
|---|---|---|
| [435](435.md) | Prime-power integer fibers with a shared digit spectrum and 128697 finite pairs. | General spectra remain. The existing link targets higher dimensions. · [Related PR #9470](https://github.com/google-deepmind/formal-conjectures/pull/9470) |
| [436](436.md) | Uniform stabilization of normal closures on small-growth scales. | The strong lower bound remains open. The draft already discusses the variants. · [Related PR #7475](https://github.com/google-deepmind/formal-conjectures/pull/7475) |
| [437](437.md) | Mesh moment criterion and a second moment exceptional-set bound. | The higher moment estimates are missing. · [Related PR #8693](https://github.com/google-deepmind/formal-conjectures/pull/8693) |
| [438](438.md) | Second-column criterion and finite cone through order 148932. | No uniform control of the next prime gap. · [Related PR #174](https://github.com/google-deepmind/formal-conjectures/pull/174) |
| [439](439.md) | Uniform central sieve bound and 999999 even inputs checked. | No proof beyond the finite range. · [Related PR #10751](https://github.com/google-deepmind/formal-conjectures/pull/10751) |

[Earlier audit](earlier.md) includes pre-batch records and the separately rechecked bibliographic PR #10923. In this batch, synsis’s #9470 concerns dimensions at least three. Paul-Lez's draft #7475 distinguishes ordinary from strong growth. ChironTheCentaur’s #8693 deals with the classical linear error bound. Reklle’s #174 introduced the Gilbreath statement. AItoBit's merged #10751 gives implications only. Searches in openai/math under the five problem names found no matching PR. Its Ostmann theorem concerns inverse Goldbach.

[Lean run for Front.lean](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50622899007) checks the finite propagation lemmas and column equivalence with the actual upstream recurrence. The initial attempt failed on a missing module header and a rewrite before beta reduction. Only successful runs with clean printed dependencies can certify these partial lemmas. See the follow-up audit in the next batch for the recorded output. Neither the Python bound nor the entire conjecture is claimed as kernel checked.

[Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite077.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
