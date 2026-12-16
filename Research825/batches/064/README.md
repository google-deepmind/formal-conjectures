# Batch 064 · Local IDs 370–374

16 December 2026 · [Prior review](../063/README.md) · [Results](../../RESULTS.md)

Both source files matched the pinned inventory. All five remain partial.

| ID | Evidence | Reason for withholding a solution PR |
|---|---|---|
| [370](370.md) | [Factorial moments](bigo.py) | A bound at linear order remains unproved. |
| [371](371.md) | [Edited prime sets](extreme.py) | The separation concerns comparison sets. |
| [372](372.md) | [Prime certificates](strict.py) | The full sieve only covers a prefix. Later individual gaps give no coverage guarantee. |
| [373](373.md) | [Weighted sieve](granville.py) | The positive-threshold prime correlation estimate remains open here. |
| [374](374.md) | [Weighted counts](dedekind.py) | The exact formula still enumerates doubly exponentially many objects. |

[Seventeen declarations](../../checks/Tail64.json) compiled with Lean 4.16.0 and Std. [Tail64](Tail64.md) explains the record reductions, separating thresholds and unformalized bridge. Both [replays](replay.sh) produced the same [log](../../checks/finite064.log).

## PR decisions

All-state searches on both upstreams for CramerConjecture, Cramér, DedekindNumber and Dedekind number found the following third-party work in Formal Conjectures.

* 370–373 share the [source introduction #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057). [#9418](https://github.com/google-deepmind/formal-conjectures/pull/9418) by synsis links a proof at fixed multiples of log p. [#10154](https://github.com/google-deepmind/formal-conjectures/pull/10154) by ChironTheCentaur links an RH bound. [#8258](https://github.com/google-deepmind/formal-conjectures/pull/8258) concerns the square-root times logarithm scale. Even that upper bound would be too large.
* 374 has the [original submission #3424](https://github.com/google-deepmind/formal-conjectures/pull/3424) and [correction #3895](https://github.com/google-deepmind/formal-conjectures/pull/3895). joelcanary's [#8257](https://github.com/google-deepmind/formal-conjectures/pull/8257) corrects the text and [#8264](https://github.com/google-deepmind/formal-conjectures/pull/8264) links a formal proof for the separate Kisielewicz formula.

No matching OpenAI PR or independently verified new bibliographic change identified. No upstream submission. Prior decisions through 063 retained after the PR update check.

Next pending local IDs are 375–379.
