# 056 · Lean check for representation counts

[Main investigation](056.md) · [Excess.lean](Excess.lean) · [Catalog statement](../../catalog/GreensOpenProblems/056.md)

For a positive modulus $p$, enumerate the elements of $A$ and $T$ in lists of natural representatives without repetitions. The program takes all ordered pairs, reduces sums modulo $p$ and counts each residue $x$ with its multiplicity $r_x$. The list implementation even permits repeated inputs if they are counted with multiplicity throughout. Write $k=|A|$, $t=|T|$, $U=|\{x:r_x=1\}|$ and $D=\sum_x r_x(r_x-1)$. The latter counts **ordered** pairs of distinct representations of one residue.

* `length_sums`, `total_step` and `total_counts` justify counting all $kt$ pairs by their output residue.
* `bounds` gives $2p\le kt+U$ and $D+Mp\le Mkt$ whenever $1\le r_x\le M$ everywhere. The second inequality follows by summing $r_x(r_x-1)\le M(r_x-1)$.
* `budget` proves the natural division identity for $101k/100$ rounded down. Interpreting the real decimal in the target as the exact rational $101/100$ is a written step.
* `near_tiling` assumes coverage, $k^2\le p$, $t\le k+\lfloor k/100\rfloor$ and a multiplicity cap $M$. It proves $2p\le kt+U$, $99p\le100U$ and $100D\le Mp$. To apply it one may take $M=\max_x r_x$. For the catalog choice $k=\lfloor\sqrt p\rfloor$ the size assumption holds.

From the project root run `lake env lean batches/011/Excess.lean`. All six declarations compiled with Lean 4.16.0 and each axiom list was a subset of `propext`, `Quot.sound` and `Classical.choice`. The conversion from upstream finite sets of modular integers to lists and the probability limit have not been formalized. These necessary conditions alone do not rule out covers.
