# Entries 750–754 · The arithmetic sum attached to theta

[Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234) · [Lean definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Exact C++ check](theta.cpp)

## 750–753 · Finite verification

For an odd prime $p$, the summand is $(-1)^{j+1+\lfloor hj/p\rfloor}$ with $1\le h,j<p$. As $p\nmid hj$, replacing $h$ by $p-h$ changes the floor to $j-1-\lfloor hj/p\rfloor$. Even $j$ therefore give zero after summation. For odd $j$, the parity formula $(-1)^u=1-2u+4\lfloor u/2\rfloor$ makes the inner sum
$$
p-1-2F(p,p,j,0)+4F(p,2p,j,0),\qquad
F(n,m,a,b)=\sum_{0\le i<n}\left\lfloor\frac{ai+b}{m}\right\rfloor.
$$
The extra term at $i=0$ in each floor sum vanishes. Remove the integer parts of $a/m,b/m$ using the triangular sum and the constant sum. With $0\le a,b<m$ write $an+b=tm+r$, $0\le r<m$. For $t=0$ the residual sum vanishes. Otherwise $a>0$. For every level $1\le j\le t$, exactly $n-\lceil(jm-b)/a\rceil=\lfloor(an+b-jm)/a\rfloor$ indices reach it. Reversing the level order gives $F(t,a,m,r)$. This strictly reduces the denominator.

The program sieves all odd primes through 20,000 and independently checks the literal double sum through 257, covering 54 primes. Arithmetic is signed 64-bit. The original sums in absolute value are bounded by $p^2$, and each nonnegative floor sum by $p^2$. The recurrence only shrinks the residual sum. The integer products in the algorithm fit with ample margin at this limit.

| Row | Required gap | Domain tested | Tests | Smallest gap | Last failure at or below threshold |
|---|---|---|---:|---|---|
| 750 | $S(p)$ | $2<p\le20000$ | 2261 | 2 at 3 | None |
| 751 | $S(p)-p$ | $5<p\le20000$ | 2259 | 3 at 7 | 5 |
| 752 | $S(p)-2p$ | $233<p\le20000$ | 2211 | 10 at 293 | 233 |
| 753 | $S(p)-3p$ | $3119<p\le20000$ | 1818 | 105 at 4139 | 3119 |

The thresholds in the last three rows cannot be lowered by one. The range above 20,000 is not covered by this computation.

## 754 · Eventual growth

[Mira Leung's submission](https://github.com/google-deepmind/formal-conjectures/pull/9343) points to a [Lean development](https://github.com/miraleung/formal-conjectures-proofs/tree/1c0bc1e398939d7f6bb512efbb0c844a60a33041/arxiv-2501-03234) and [registry record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000021&version=1). We checked the target and traced the final deduction in the bridge file. We have not rebuilt the external proof.

For a prescribed natural number $n$ the bridge uses the larger of $\lceil\exp(\exp(250))\rceil+1$ and $\lceil\exp(20(n+1))\rceil+1$. Its key analytic estimate is $S(p)/p\ge 0.05\log p$ for primes in that range. The second threshold then gives $S(p)/p\ge n+1$, hence the strict inequality in row 754. This implication leaves a large gap between the finite computations and the analytic bound for rows 750–753.
