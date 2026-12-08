# Three disjoint blocks of five consecutive integers: the least endpoint

**Sven Hardy Benson (Svyable)** — research note with AI assistance, 2026-12-08.

**Status:** proved by explicit exact arithmetic and finite enumeration; publication-priority and independent expert review pending. Lean candidate not yet compiled. This is not a solution of Erdős #930 or an infinitude result for #363.

## Theorem

Put B(a) = a(a+1)(a+2)(a+3)(a+4). For integers 1 ≤ a, a+5 ≤ b, b+5 ≤ c and c+4 ≤ 52, the integer B(a)B(b)B(c) is a square if and only if (a,b,c) belongs to {(4,13,48),(5,13,48)}. In particular, 52 is the minimum possible largest endpoint of three disjoint positive five-element intervals with square product.

## Proof

For existence, direct multiplication gives:

- B(4) = 6720, B(5) = 15120, B(13) = 742560, B(48) = 311875200.
- B(4) B(13) B(48) = 1556258246000640000 = 1247500800².
- B(5) B(13) B(48) = 3501581053501440000 = 1871251200².

For completeness, let K(a) be the squarefree part of B(a). For squarefree u,v write u ⊙ v = uv/gcd(u,v)², the product with common prime factors removed. A product of three blocks is a square exactly when K(a) ⊙ K(b) = K(c).

A prime p > 26 divides at most one integer in [1,52], namely p itself, and does so to exponent one. Hence no chosen interval can contain any of 29,31,37,41,43,47, the primes between 26 and 52. The eligible starts and squarefree parts are therefore:

| a | K(a) | a | K(a) |
|---:|---:|---:|---:|
|1|30|14|1785|
|2|5|15|9690|
|3|70|16|3230|
|4|105|17|67830|
|5|105|18|21945|
|6|210|19|1009470|
|7|385|20|8855|
|8|165|21|1771|
|9|4290|22|19734|
|10|15015|23|299|
|11|10010|24|91|
|12|910|32|19635|
|13|46410|48|442|

For each ordered pair a < b in the table, compute K(a) ⊙ K(b) and retain only table entries c > b with that kernel. This gives exactly four increasing triples:

(2,20,21), (4,13,48), (5,13,48), (8,10,24).

The first and last violate disjointness. The middle two meet every hypothesis and both end at 52. This completes the finite proof. The table and its pair test are reproduced by the accompanying verifier. As a separate exhaustive check, the substitution (a,b-4,c-8) is a bijection with increasing triples from 1 through 40, so there are exactly C(40,3) = 9880 admissible triples. Testing each product using integer square root yields the same two solutions.

## Relation to published work and novelty limitation

Bennett and van Luijk, *Squares from blocks of consecutive integers: a problem of Erdős and Graham*, Indag. Math. 23 (2012), 123–127, [DOI](https://doi.org/10.1016/j.indag.2011.11.002), [author manuscript, §3](https://personal.math.ubc.ca/~bennett/BeVL-Oct18-2011b.pdf), explicitly report no known solutions for common block length 5 and at most 3 blocks. The two triples above answer that specific existence question, with an exact minimum endpoint. Their theorem for infinitely many configurations uses at least five blocks; our result is finite and does not extend that infinitude conclusion.

Yıldız and Gürel, *On a Problem of Erdős and Graham*, Bull. Braz. Math. Soc. 51 (2020), 397–415, [DOI](https://doi.org/10.1007/s00574-019-00158-9), report examples of length six and seven and extend the earlier parametrizations. Their full paper was not accessible in this audit. Further prior-art review, including this paper and private or recent computational examples, is needed before claiming first discovery. Also see [Skałba (2003)](https://doi.org/10.4064/cm98-1-1), [Erdős #363](https://www.erdosproblems.com/363) and [#930](https://www.erdosproblems.com/930). For #930 the result forces the three-interval threshold, if it exists, to be at least 6; it does not prove any threshold exists.

## Reproduction

- Run `python3 research/erdos930/three-five-blocks/verify.py` from the repository root. The direct square-root check and independently implemented trial-division parity check must agree.
- With the repository's pinned Lean v4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run `lake env lean research/erdos930/three-five-blocks/ThreeFiveBlocks.lean`. The module uses ordinary `decide` and prints the axioms of each public theorem. It imports Mathlib only; no open conjecture or admitted lemma is imported from Formal Conjectures. Compilation has not yet been performed, so this Lean file is a candidate, not a verified result.

## Attribution and review

Project direction and maintainer: Sven Hardy Benson (GitHub Svyable), consistent with existing research manuscripts. ChatGPT (GPT-6.2) assisted with the search, arithmetic checks, statement, proof text, code, and prior-art search. No independent human or registry review is claimed. A date-stamped public Git commit preserves this record; it is not a DOI, editorial acceptance, or proof of priority. Cite the immutable commit together with the title, date, and AI disclosure. Corrections and earlier references are explicitly invited.
