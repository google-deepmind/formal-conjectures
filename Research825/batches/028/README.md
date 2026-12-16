# Batch 028 · Triple phases in five SIC dimensions

16 December 2026 · [Previous](../027/README.md) · [Queue](../state.json)

| ID | d | Lower bound B per pair | Lower bound T over triples | Quadratic conductor | First order passing three tests |
|---|---:|---:|---:|---:|---:|
| [186](186.md) | 69 | 501 | 1892307060 | 280 | 280 |
| [187](187.md) | 70 | 512 | 2048435200 | 284 | 284 |
| [188](188.md) | 71 | 523 | 2214612120 | 8 | 24 |
| [189](189.md) | 72 | 534 | 2391311808 | 73 | 292 |
| [190](190.md) | 75 | 568 | 2994780000 | 76 | 76 |

The last column reports necessary arithmetic tests. It does not assert realizability. None of the following restrictions assumes sparsity, symmetry or a cyclic group action on the vectors.

## External evidence

All five [indexed specializations](../../catalog/OpenQuantumProblems/README.md) occur in [Yaoling Yang's solution](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/SICLean/Solution.lean). Each proof uses the all-dimensions theorem with an explicit positive numeral. We compared the five names, dimensions, definitions and corresponding lines in the [verification record](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/VERIFICATION.md). See the [common source audit](../027/README.md) and [PR 7600](https://github.com/google-deepmind/formal-conjectures/pull/7600). These external answers were not recompiled here.

## Two powers of the same phases

For background on SIC triple products see [Huangjun Zhu, Section 5](https://doi.org/10.1016/j.aop.2015.08.005). Put $N=d^2$ and let G be the vector Gram matrix. For distinct i,j put $u_{ij}=\sqrt{d+1}G_{ij}$. Fix i,j and consider the unit phases
$$
z_k=u_{ik}u_{kj}u_{ji}\qquad(k\ne i,j).
$$
They are invariant under rephasing vectors. Reversing the orientation conjugates the product.

The [two frame identities](../027/README.md) imply $G^2=dG$ and $H^2=2dH/(d+1)$ for the entrywise square H of G. In the ij entries subtract the two diagonal contributions, divide by the respective nonzero entry and restore the normalization. This gives
$$
\sum_k z_k=A=(d-2)\sqrt{d+1},\qquad \sum_k z_k^2=-2.
$$

### Counting phases outside the cube roots

Writing x for the real part of z, one has
$$
8\Re(z-z^2)=8(x-2x^2+1)=9-(4x-1)^2.
$$
Every cube root contributes zero. Each other term contributes at most 9. Thus at least $B=\lceil8(A+2)/9\rceil$ phases per pair are outside the cube roots. Counting unordered pairs and observing that each unordered triple contributes to three pairs gives at least $T=\lceil N(N-1)B/6\rceil$ such triples.

### If every phase for a fixed pair is an m-th root

1. The first sum generates the real quadratic field of $\sqrt{d+1}$ in these dimensions. Its discriminant D must divide m by the conductor theorem for quadratic fields. For squarefree part q of d+1, D is q when q is 1 modulo four and 4q otherwise.
2. An odd m would let the automorphism taking each root to its square send A to −2. But $A^2$ is a rational integer greater than four for $d\ge4$. Hence m is even.
3. Suppose $m=2p^a$ for a prime p dividing d+1, with positive a. All squares are then roots of order dividing $p^a$. Send a primitive such root to one modulo p, using $\Phi_{p^a}(1)=p$. The second identity gives $d^2-2\equiv-2\pmod p$, contradicting coprimality. The case m=2 fails directly since every square is one.

[phases.py](phases.py) computes B by comparing integer squares and verifies that the preceding integer fails. It computes T, D and the least m surviving all three tests up to 1000. [Phases28.lean](Phases28.lean) checks the strict arithmetic inequality, the common-divisor contradiction, the cleared polynomial identity on integers and the ceiling step. The Gram and cyclotomic arguments remain written. See [named checks](../../checks/Phases28.json) and [finite output](../../checks/finite028.log). Run `lake build`, `lake env lean batches/028/Phases28.lean`, `sh batches/028/replay.sh` and `python3 check_index.py` from the root.

Next IDs are 191–195.
