# 088 · A sharp integer graph bound for the translated progressions

[Investigation](088.md) · [Lean source](Steps17.lean) · [Indexed statement](../../catalog/GreensOpenProblems/088.md)

For a finite set of m vertices with E unordered edges and independence number at most D, every nonnegative integer t satisfies

$$
2tm\le 2E+D t(t+1).
$$

At t = 1 this is the deletion estimate. When D is positive choose $t=\lfloor m/D\rfloor$. The bound is sharp for general graphs, as witnessed by the disjoint union of D cliques of sizes t and t+1 totalling m, allowing empty parts. There is no assertion that a particular square-difference graph realizes equality.

## What the proof checks

Use a **reflexive** adjacency relation R. A list with every forward pair unrelated is automatically duplicate-free. The cost of the ambient vertex list is the sum of its closed degrees, equal to $m+2E$ for a simple graph with a loop added to every vertex and with no repeated vertices in the list. Choose a minimum closed-degree vertex a of degree d. Its closed neighbourhood contributes at least $d^2$ to the cost, and degrees in the remainder can only decrease. The remainder has independence number at most $D-1$, since one may prepend a to any independent list in it. The induction closes with

$$
d^2+t(t+1)\ge (2t+1)d,
$$

because the difference factors as $(d-t)(d-t-1)$ over the integers. This proves the claimed integer bound before specializing the adjacency relation.

In `square`, adjacency includes differences of zero. The test scans roots r from 0 to $x+y$. The theorem `square_spec` proves both directions since $r\le r^2$ for every natural r. Then `square_cap` turns any upper bound on the size of duplicate-free square-difference-free subsets of $[0,M)$ into the required list bound. The shift by one to $[1,M]$ preserves every difference. For distinct natural indices either orientation of a square difference gives a positive square in the ordered difference set of the original integer formulation.

## Application and proof boundary

Let $A\subseteq[1,N]$ have size m. Fix positive M and q. For each integer shift $1-q^2(M-1)\le b\le N$, take the row of indices $0\le j<M$ for which $b+q^2j\in A$. There are $T=N+q^2(M-1)$ rows. Each point of A enters exactly M rows. If $E(q)$ counts unordered pairs in A with absolute difference $q^2r^2$ for $0<r^2<M$, each such pair contributes to exactly $M-r^2$ rows, by choosing the smaller index. Hence the total closed cost is at most $Mm+2ME(q)$.

Given these count hypotheses and the size bound D, `aggregate` and `transfer` yield

$$
2tMm\le 2ME(q)+TDt(t+1).
$$

For example, already t = 2 gives a stronger estimate than t = 1 if $Mm>2TD$. The shift counts and the identification with the original integer difference set are written arguments. The Lean proof does not establish a power saving for D, rebuild the external theorem or discharge the original asymptotic signature.

Run `lake env lean batches/017/Steps17.lean` from the repository root with Lean 4.16.0. All nine named declarations compiled with axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`.
