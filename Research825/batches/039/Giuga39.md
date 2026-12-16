# 244 · Four factors at every step of a product recurrence

[Indexed question](../../catalog/Paper/244.md) · [Lean source](Giuga39.lean) · [Main report](244.md)

**Partial theorem.** Set $P_0=6$ and $P_{k+1}=P_k(P_k+1)$. For every k, each of
$$
 P_k-1,\quad P_k+1,\quad 2P_k-1,\quad 2P_k+1
$$
belongs to some Giuga sequence of value one. The last two occur together. The witnesses need not be the same for the four factors. No primality requirement applies.

## The cleared equation

For a duplicate-free list s of integers greater than one, let P be its product and C the sum of products with one position deleted. Prepending t sends these to $tP$ and $tC+P$, respectively. These are exactly the recursions for `prod` and `cof`. Dividing $C=P+1$ by P gives the [indexed rational identity](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/GiugaSequences.lean#L38-L47) at value one. A list satisfying `Valid` has the same product and reciprocal sum as its finite set of entries because no entry repeats. This interpretation and the transport to Mathlib are on paper.

## Where the factors come from

A seed has $C+1=P$, $P\ge6$ and every entry at most $P-2$. Start with 3 and 2. A new term $P+1$ preserves the seed condition by `grow`. A new term $P-1$ yields a Giuga sequence by `close`. Consequently one can include $P+1$ by growing once before closing at the next product. The formulas give the sequences $\{2,3,5\}$ and $\{2,3,7,41\}$ in the first step.

To append two terms $P<t<u$, the new cleared deficit after t is $t-P$. After both terms the desired deficit is minus one. Equivalently
$$
 u(t-P)+1=tP,\qquad (t-P)(u-P)=P^2-1.
$$
The theorem `doubleClose` certifies the first criterion. Thus any divisor $d$ of $P^2-1$ with $1\le d<P$ yields $t=P+d$ and $u=P+(P^2-1)/d$. In particular $d=P-1$ gives $t=2P-1$ and $u=2P+1$ by `adjacent`, producing $\{2,3,11,13\}$ at the first step. The general divisor reformulation is written, the special choice is checked in Lean.

The theorem `four` combines these constructions and proves $P_k\ge k+6$. Merely continuing to grow never yields a Giuga sequence because the deficit has the opposite sign. These four families leave gaps, including 4. To go further, identify seeds or longer completions covering a prescribed integer rather than factors selected from the current product.

Lean 4.16.0 checked seven named theorems with only `propext` and `Quot.sound` in the axiom lists. Replay with `lake env lean batches/039/Giuga39.lean`. The statements use natural-number arithmetic throughout. No general answer to Problem 9 is asserted.
