# 345 · Divisibility for five consecutive square values

[Catalog](../../catalog/Wikipedia/345.md) · [Research](345.md) · [Lean proof](Five59.lean) · [Run definition](../058/Step58.lean)

For all integer x and a, if $(x+n)^2+a$ is a square for $n=0,1,2,3,4$, then **$100800\mid a$**. No sign hypothesis on x or a is used.

The proof reduces both inputs modulo each of 3, 5, 7 and 8, enumerates all residue pairs and tests every one of the five values for being a square modulo that modulus. In each table the only possible residue of a is zero. Then use that at least one of the five arguments $t=x+n$ belongs to any chosen residue class modulo any positive k at most five. In fact one can take $n=(z-x)\bmod k$ to hit z. For $y^2=t^2+a$, the following implications are checked by exhausting residues of t and y modulo the stronger divisor.

| Known divisor of a | Chosen t | Stronger divisor |
|---|---|---|
| 3 | 0 modulo 3 | 9 |
| 5 | 0 modulo 5 | 25 |
| 8 | 0 modulo 4 | 16 |
| 16 | 2 modulo 4 | 32 |
| 32 | 0 modulo 4 | 64 |

In the last row $t^2$ is 0 or 16 modulo 64. Adding 32 to either residue would give a nonsquare. The product $9\cdot25\cdot7\cdot64=100800$ follows by coprimality. The checked integer identity uses coefficients $-11,18,1,23$ on the quotients of a by those four moduli to produce $a/100800$.

With the previous sign result, a nonzero offset must therefore be at most $-100800$. All finite residue tests at fixed moduli together cannot prove the desired vanishing. Any nonzero multiple of their common multiple gives the same local tests as zero.

Lean 4.16.0 with Std compiled the six named declarations, including `Five59.big`. Their only axiom dependencies were propext and Quot.sound. The identification of the previous run predicate with the Mathlib formulation remains written. This restriction does not exclude arbitrary nonzero multiples.
