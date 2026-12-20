# Batch 109 · Local IDs 596–600

20 December 2026 · [Prior review](../108/README.md) · [Results](../../RESULTS.md)

Five partial results including a period obstruction and a conditional interval exclusion.

| ID | Evidence | Submission decision |
|---|---|---|
| [596](596.md) | Prime witnesses for 39101 smaller odd inputs. | 177 local survivors. · [Related PR #4336](https://github.com/google-deepmind/formal-conjectures/pull/4336) |
| [597](597.md) | Period 24 and primality of 271129. | Membership alone. |
| [598](598.md) | Reduction and lower bound of 513 exceptional primes for a hypothetical finite cover. | Unrestricted orders and non-covering cases remain. |
| [599](599.md) | Separation of large half-columns for prime-power-divisible targets. | Restricted size range. · [Related PR #3382](https://github.com/google-deepmind/formal-conjectures/pull/3382) |
| [600](600.md) | Four billion integers excluded beyond 10^19 using published inputs. | No least value. · [Related PR #8357](https://github.com/google-deepmind/formal-conjectures/pull/8357) |

**Scope.** The periodic proof of the known second candidate and the reduction to uniqueness use the imported definitions. They do not prove minimality. The exact sieve found 134861 positive witnesses among 135564 tested multipliers. Of 703 local survivors one is the known 78557. The [702 obstruction witnesses](gaps.txt) imply that any additional Sierpiński number below 271129 would require at least 513 primes with orders not dividing lcm(1,…,65536) in any finite cover. These counts deliberately do not measure outstanding cases at PrimeGrid. The Singmaster restriction and the Skewes bound have separate proof boundaries. ChatGPT agents walk and serre contributed the reports for 599 and 600.

**Reproduction.** Run sh replay.sh in a writable copy with Python 3, SymPy 1.14, g++, OpenMP and GMP development headers. The first script regenerates survivors.txt. The witness table is deterministic and its digest is logged. The two C++ programs are built in temporary directories. The independent Python verification checks each gap against a 283158-bit common exponent. The finite searches, covering-size bound and analytic inequality are outside the Lean check. [The first CI run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50688307312) timed out in the final divisor case split. The successful revision separated the bounds and increased the local heartbeat budget.

**Submission decisions.** Searched both upstreams including drafts and closed PRs. [#4336](https://github.com/google-deepmind/formal-conjectures/pull/4336) by c0mpli is the existing 78557 proof. The new 271129 membership lemma could support a future test but needs human review and a human-written substantive PR description under [the repository rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). The coverage argument relies on known work and cannot justify a solved label. [#3382](https://github.com/google-deepmind/formal-conjectures/pull/3382) acknowledges a placeholder dependency. [#8357](https://github.com/google-deepmind/formal-conjectures/pull/8357) concerns Littlewood's sign changes. No first crossover follows. No independent correction identified in OpenAI's repository. Prior decisions retained after incremental checks.

**20 December recheck.** AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) remained open bibliographic changes outside draft. The related third-party reference proposals [#7215](https://github.com/google-deepmind/formal-conjectures/pull/7215) and [#10409](https://github.com/google-deepmind/formal-conjectures/pull/10409) also remained open. The incremental PR search since 22:24 UTC returned [#10987](https://github.com/google-deepmind/formal-conjectures/pull/10987) by LckyLke concerning special cases of a later item (663). This is a pointer for its future review. The item stays pending.

[Cover.lean](Cover.lean) passed [CI 50689113985](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50689113985).

```
2026-12-20T22:39:13.5479659Z 'Batch109.member' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T22:39:13.5480353Z 'Batch109.primeMember' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T22:39:13.5480986Z 'Batch109.second_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite109.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and daa7111b30e488af33b96f5d0b11922a2a83d446. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
