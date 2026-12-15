# Batch 012 · Green 40, 41 and 43

15 December 2026 · [Previous](../011/README.md) · [Queue](../state.json) · [Index](../../index.csv)

| Local ID | Target | Result |
|---|---|---|
| [061](061.md) | Green 40, all lengths | Partial. Exact reduction of the upper length limit to redundancy classes and a finite witness criterion |
| [062](062.md) | Green 41, minimum | Written algorithm using finite relation searches. [At least six](five.md) directions below one third |
| [063](063.md) | Green 41, double exponential | External positive. Kitamura's explicit bound gives C=1 and threshold 1/44 by comparison |
| [064](064.md) | Green 41, polynomial | External positive conditional on Korsky's 13 December preprint. Every exponent above one suffices |
| [065](065.md) | Green 43, dyadic primes | Partial. Uniform power 0.98 and a stronger estimate for random lists |

The three [source files](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched their inventory hashes. The 063 and 064 reports distinguish previous work from local deductions. The exact algorithm in 062 has no useful complexity guarantee. No external Lean build was repeated, and no new upstream PR was opened. The literature and PR searches may be incomplete.

Run `lake build`, `lake env lean batches/012/Thirds.lean`, `sh batches/012/replay.sh` and `python3 check_index.py` from the root with Lean 4.16.0 and Python 3.10+. See [six axiom checks](../../checks/Thirds.json), [Lean scope](062-lean.md) and [finite results](../../checks/finite012.log). The full log combines the prior suite and the new batch, run separately. No claim of priority or upstream certification is made.

Next local IDs are 066–070. The interval in 065 is dyadic. Its probability estimate does not give the uniform bounds in 067–069.
