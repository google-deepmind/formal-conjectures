# IDs 370–373 · Restricting four prime-gap problems to records

[Lean file](Tail64.lean) · [370](370.md) · [371](371.md) · [372](372.md) · [373](373.md) · [Upstream](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/CramerConjecture.lean)

Let $g_n=p_{n+1}-p_n$ and $r_n=g_n/(\log p_n)^2$, starting at $p_0=2$. Call n a record from b when $g_i<g_n$ for every $b\le i<n$, with $n\ge b$. These are records of **raw gap length**. The first occurrence wins a tie.

## Transfer

The denominators are positive and increasing. Hence for $i\le j$ with $g_i\ge g_j$ we have $r_i\ge r_j$. Any lower threshold event $r_j\ge c$ or $r_j>c$ passes back to i. Within $[b,j]$ take the first index attaining the maximum gap. In particular any failure of 372 occurs also at a record from **4**. A record taken from zero could fall among the excluded indices.

For the other three statements, use unboundedness of the raw gaps. Indeed $(B+2)!+2$ through $(B+2)!+B+2$ are all composite, so some consecutive primes straddle this interval. Given any desired starting index N choose j with a gap exceeding all gaps before N. If a lower threshold event occurs arbitrarily late, take an occurrence at $n\ge j$. The first maximum on $[0,n]$ must occur at an index at least N, hence yields a record occurrence beyond the requested cutoff. The reverse implication is immediate. Negating the equivalence handles eventual upper bounds.

| ID | Equivalent test |
|---|---|
| 370 | Some fixed real constant bounds the ratios at every sufficiently late record. |
| 371 | For each $a>1$ the record ratios are eventually at most a. For each $b<1$ arbitrarily late records have ratio at least b. |
| 372 | Every record from 4 has ratio strictly less than one. |
| 373 | For every $c<G=2e^{-\gamma}$ arbitrarily late records have ratio at least c. |

Here “eventually” means there exists N such that the property holds at each relevant index at least N. “Arbitrarily late” reverses the order to every N followed by some qualifying index at least N. The cutoffs may depend on the threshold. In 370 positive denominators and nonnegative numerators convert the big-O norm inequality to the displayed test. In 371 the two independent thresholds are exactly $1+\varepsilon$ and $1-\varepsilon$ with $\varepsilon>0$.

## Compatibility

Either 371 or 372 implies 370, by taking upper bound two or one respectively. For 373 versus 371 choose $1<a<b<G$. The eventual upper bound a conflicts with the frequent lower bound b. For 373 versus 372 take $c=1$. The strict inequality $G>1$ follows from $\gamma\le H_6-\log 6$ by the decreasing harmonic-minus-log sequence, and $H_6=49/20<\log12$. For the last estimate expand $\log((1+t)/(1-t))$ in odd powers of t. Keeping two terms for $\log 2$ and one for $\log(3/2)$ gives $\log12>6(1/3+1/81)+2/5>49/20$.

## Verification boundary

Lean 4.16.0 with Std compiled seventeen named declarations using only standard dependencies. The proofs cover the abstract record transfer, both quantifier orders, and the implications with the necessary order laws and separating thresholds as explicit inputs. The prime-gap, logarithmic, Euler-constant and Mathlib filter identifications above are written. No uniform estimate or unbounded family of near-extremal prime gaps follows from a finite record list.
