# 050 · A standalone Lean minimum

[Algorithmic answer](050.md) · [Lean source](APMinimum.lean) · [Seven named checks](../../checks/APMinimum.json)

The function `APMinimum.answer N k` is a terminating search over lists. Its bound is deliberately coarse. It supplies a second proof for all inputs, independent of the connected search and the periodicity argument.

For a list $A$ put $f(x)$ equal to the number of integers $i$ with $0\le i<x$ lying in at least one $[a,a+N)$ for $a\in A$. Adding a list entry increases this count by at most $N$. Thus $f(x)\le |A|N$ even with duplicate entries. If $a\in A$ and $0\le d\le N$, all $d$ intervening sites are counted, so $f(a+d)=f(a)+d$. Induction along a progression preserves every required step under entrywise application of $f$. Distant points may coalesce harmlessly.

The interval $[0,kN]$ supplies a list of length $U=kN+1$. Every competing list of length at most $U$ therefore has a compressed competitor of the same list length with entries at most $UN$. The recursive enumeration includes all such lists. The minimum over it and the initial interval is attained. Removing duplicates preserves coverage, hence it cannot lower the winning length. This proves both existence of a duplicate-free winner and the lower bound against *all* lists, including unbounded entries.

## Relation to the catalog

In [the source definitions](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L44-L45), finite length $k$ requires the indicated set of terms and extended cardinality $k$. For positive step $d$, the map $i\mapsto a+id$ is strictly increasing on $0\le i<k$, so the cardinality condition follows. For $k>0$ the first term must belong to the list. For $k=0$ the empty progression works with any start, and $N=0$ has no requested steps. The list predicate uses precisely these cases and enumerates $d=j+1$ for $0\le j<N$. A duplicate-free list determines a finite set of the same size, and each finite set admits such an enumeration.

This last paragraph is a written identification of the models. Lean 4.16.0 verified the standalone theorem and its dependencies. The Mathlib conversion to the exact upstream declaration and the fixed-$N$ recurrence are not certified by that build. The bounded enumeration is much slower than [cover.py](cover.py) and is intended for the proof, with small inputs only for evaluation.

The [evaluation file](Evaluate.lean.example) reproduces [seven examples](../../checks/eval009.log). The initial right-recursive scan exhausted the interpreter stack. The checked implementation passes the current winner as an accumulator instead. Its list of candidates can still grow exponentially.
