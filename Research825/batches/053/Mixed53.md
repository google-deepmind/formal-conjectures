# 317 · Common prime factors forced by the power of two

[Catalog](../../catalog/Wikipedia/317.md) · [Lean certificate](Mixed53.lean) · [Research note](317.md)

The biconditional allows either orientation. By symmetry write the even member as $a=2^k A$ with $k\ge1$ and A odd, and the odd member as B. Opposite parity ensures distinctness and the sum of the members is odd. A zero member is impossible by the equality of divisor sums to $a+B$ and $\sigma(0)=0$.

## Standalone model

Supply the lists s,t of odd prime factors and their exponents in A,B, respectively. Within each list the primes are distinct. Independent choices of the exponent of each prime enumerate divisors exactly once, so by distributivity the sum of divisors is the product of the geometric sums. Thus the two divisor equations and oddness give the inputs of `Pair`. This passage from Mathlib is written. The proof in Std works for any lists satisfying the model, with the odd bases allowed to be composite and repeated.

The product of geometric sums on each odd list must be odd. A geometric sum through exponent e at an odd base is odd precisely when e is even. Factoring these powers gives $A=u^2$ and $B=v^2$. The empty list has both value and sum one, so this also treats an even member that is a power of two.

Put $M=2^{k+1}-1$. The sum $a+B= M\sigma(A)$ is a multiple of M. Doubling and subtracting $MA$ gives
$$M\mid u^2+2v^2.$$
For any positive divisor d of M such that the congruence $i^2+2j^2=0\pmod d$ forces both residues zero, d divides u and v. The Lean proof checks this implication on all residue pairs modulo 5, 7 and 13. It then proves both of the following restrictions by induction on j.

* If $k=4j+3$ then A and B share 5.
* If $k=3j+2$ then A and B share 7.

In these cases the odd parts in fact share the square of the named prime, directly from divisibility of the roots. The named Lean conclusions assert divisibility of the odd parts by the prime.

## Further written implications

For $k\ge2$, M is 7 modulo 8, so it has a prime divisor p congruent to 5 or 7 modulo 8. Otherwise every factor is 1 or 3 modulo 8 and the product cannot be 7. By the supplementary laws for quadratic residues, $-2$ is a nonsquare at p, so p divides both roots. In particular any coprime witness would need $k=1$.

There is also a condition on B alone for each such p. Since $p^2\mid a+B=\sigma(B)$ and $\sigma(p^e)\equiv1\pmod p$, some other prime power $r^f$ exactly dividing B must contribute a factor of p to its geometric sum. Either $r\equiv1\pmod p$ and $p\mid f+1$, or the order of r modulo p is a nontrivial odd divisor of $f+1$. For p = 5 the second possibility is impossible since the order divides 4. Thus B must contain a prime $r\equiv1\pmod5$ to exponent at least four whenever $k=4j+3$.

The modular test alone is insufficient. At k = 3 take $A=B=25$. Then $15\mid25+2\cdot25$ but $\sigma(B)=31\ne225$. The missing step is controlling all simultaneous odd-prime contributions to both divisor sums. Lean 4.16.0 compiled fifteen named declarations (including the four additional checks in the research note) with no dependencies beyond propext, Classical.choice and Quot.sound. The prime classification and order argument in this last section are outside that certificate.
