# 124 · Counting placements that respect a residue partition

[Research report](124.md) · [Lean source](Torus24.lean) · [Indexed question](../../catalog/GreensOpenProblems/124.md)

**Partial.** Let m and n be positive integers, with no coprimality assumption. Of the toroidal placements of side mn, exactly
$$
T(m)T(n)^m
$$
send rows congruent modulo m to columns congruent modulo m. The modular factorization underlying the count is verified in Lean. Counting and the asymptotic comparison are written deductions.

## Mixed radix

Write a row uniquely as $i+ma$, with $0\le i<m$ and $0\le a<n$. The residue requirement says that the queen's column is
$$
p(i)+m q_i(a)
$$
with $0\le p(i)<m$ and $0\le q_i(a)<n$. For any $s\in\{-1,0,1\}$, column plus s times row equals
$$
g(i)+m f_i(a),\qquad g(i)=p(i)+si,\qquad f_i(a)=q_i(a)+sa.
$$
No correction for wraparound is needed because the comparisons use integer divisibility.

* If g is injective modulo m and each $f_i$ is injective modulo n, a collision modulo mn first forces identical i by reduction modulo m. Cancelling m then forces identical a.
* Conversely, injectivity on the full board implies injectivity in each fibre by comparing two rows of the same low digit. This gives every residue modulo n in each fibre. If $g(i)-g(j)=mw$, choose b with $f_j(b)\equiv f_i(0)+w\pmod n$. The rows $i$ and $j+mb$ now collide, forcing $i=j$.

The case $s=0$ ensures a permutation since there are as many rows as possible columns. The two other cases ensure distinct diagonals as in the upstream `IsToroidalQueens`. Taking canonical column digits makes the representation unique. Thus choosing a placement on side m and then m independently labelled placements on side n gives the displayed count.

## Verification boundary

The Lean predicates `Distinct` and `Blocks` compare bounded natural indices by divisibility of integer differences. Functions are total but only their relevant finite ranges enter the claims. `capacity` and `reaches` establish the required finite surjectivity. `lift`, `fibre` and `base` handle one projection, and `factor` combines all three. The model even allows noncanonical integer outputs. Counting requires the canonical representatives described above. Run `lake env lean batches/024/Torus24.lean` from the root. The six named checks compiled with Lean 4.16.0 and used only dependencies from `propext`, `Classical.choice` and `Quot.sound`. The conversion to the upstream permutation types and the cardinality argument are outside this check.

## Why this family alone cannot supply the equivalent

For fixed $m>1$ with $T(m)>0$, let n tend to infinity through the positive integers coprime to six. Then mn is also coprime to six by the classical existence criterion cited in the [source](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/97.lean). By [Bowtell and Keevash, Theorem 1.2](https://arxiv.org/abs/2109.08083), $\log T(n)=n(\log n-3+o(1))$. Subtracting the corresponding estimate at mn gives
$$
\log\frac{T(m)T(n)^m}{T(mn)}=-mn\log m+o(n).
$$
Hence these placements form an exponentially small fraction. Capturing the leading count demands control of placements mixing the residue classes.
