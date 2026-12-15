# ID 052 · Digit products for the minimum

[APBlocks.lean](APBlocks.lean) imports the [list minimum](../009/APMinimum.lean). Write $f_k(M)$ for `APMinimum.answer M k`. The seven theorems use that definition, with no change to the original search or bound.

* `mono_steps` proves monotonicity in the number of required differences.
* `digit` extends the witness selection to difference zero for a positive step budget and positive length. For this auxiliary case one repeats a single mark. The actual covered differences are positive.
* `digit_length` and `digit_cover` count a list of pairs and verify coverage. For $1\le d<(M+1)(N+1)$ write $d=r+(M+1)q$ by Euclidean division. Choose starting marks $a,t$ for $r,q$ in the two factors. The progression starts at $a+(M+1)t$ and stays inside the list of all $x+(M+1)y$. Its entries may have several representations. Only an upper bound on the number of distinct marks is needed.
* `digit_bound` applies optimality to give $f_k((M+1)(N+1)-1)\le f_k(M)f_k(N)$ for positive $M,N$.
* `dyadic` gives $f_k(2M+1)\le k f_k(M)$ for $M>0$.
* `power_bound` gives $f_k((M+1)^r-1)\le f_k(M)^r$ for $M>0$ and all $r\ge0$.

All three bounds include $k=0$. Requiring positive digit budgets matters. The empty list covers a zero budget, so a product with such an empty factor can lose all the marks needed by the other factor.

## Written consequences

For fixed $k>0$ and $2^j\le N<2^{j+1}$, monotonicity and the dyadic estimate place $f_k(N)$ between $f_k(2^j)$ and $k f_k(2^j)$. Also any eventual lower bound $f_k(N)\ge C N^s$ with $C>0$ and $s\ge0$ implies $f_k(M)\ge(M+1)^s$ for **every** $M\ge1$. Apply the power estimate and take $r$-th roots, using $(M+1)^r-1\ge(M+1)^r/2$ for $r\ge1$. The converse is immediate. This isolates what a single exceptionally small finite cover could refute for a proposed fixed exponent. It does not show convergence of the exponents in ID 053.

## Verification

From the repository root with Lean 4.16.0 run

```sh
lake build APMinimum
lake env lean batches/010/APBlocks.lean
```

All seven `#print axioms` outputs use subsets of `propext`, `Quot.sound`, and `Classical.choice`. The written real-variable consequences and the transfer from duplicate-free lists to the upstream finite sets and `Set.ContainsAP` remain outside this Lean check. See [the earlier encoding audit](../009/050-lean.md).
