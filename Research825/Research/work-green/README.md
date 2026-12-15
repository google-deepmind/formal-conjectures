# Green problems 2, 4, 5 and 16

Status on 15 December 2026 — partial. The reference declarations are at [Formal Conjectures, revision 91804c04](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems). Entry numbers below use the order of the supplied 825-row JSON file.

## 001 · Restricted sums

[Green 2](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/2.lean) asks whether, for every sufficiently large $n$ and **every** $n$-element integer set $A$, a subset of size at least $(\log n)^{100}$ avoids sums in $A$ of **distinct** elements. Write $M(A)$ for the maximum.

**Verified subcase.** For every $n\ge1$,

$$M(\{1,\ldots,n\})=\lfloor n/2\rfloor+1.$$

Take $S=[\lceil n/2\rceil,n]\cap\mathbb Z$. Two distinct elements sum to at least $2\lceil n/2\rceil+1>n$. For the reverse direction, if an admissible set has no element at most $n/2$, it lies in that same interval. Otherwise fix $x\le n/2$ in the set. Every other member $y$ satisfies $y>n-x\ge\lceil n/2\rceil$. There are at most $\lfloor n/2\rfloor$ such $y$. This proves both inequalities. The allowance of repeated summands would change the even case. This proof appears as GreenSearch.interval_exact in GreenSearch.lean, using duplicate-free lists of integers.

More generally, if $A$ is a finite integer set with upper bound $m$, the subset where $2x>m$ works. This is GreenSearch.upper_part_bound. It can be empty, for example on a set of strictly negative integers. Applying the same argument to $-A$ helps in that case, yet on $A=\{1,2,4,\dots,2^{n-1}\}$ the two bounds give at most one element, while all distinct sums are outside $A$. The missing step is a lower bound uniform over arbitrary sets.

[Sanders](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6F2D1E5B15357F3FBCFCFDF6E0440A49/S0008414X1900049Xa.pdf/the-erdosmoser-sum-free-set-problem.pdf) and [Beker, 2026](https://doi.org/10.1093/imrn/rnag235) give a logarithm raised to a power $1+c$ for some positive $c$. The abstracts checked do not supply the exponent 100. No claim of novelty is made for the interval subcase.

## 002 · Alternating groups

[Green 4](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/4.lean) calls for a maximum product-free set at each degree. [Green's own list, p. 4](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=4) marks the question solved. [Keevash, Lifshitz and Minzer](https://arxiv.org/abs/2205.15191) describe all maximizers for sufficiently large degrees. The repository separately asks for a value at every degree. The distinction matters for small groups.

For any finite group, $S$ product-free and $x\in S$ imply $S\cap xS=\varnothing$, so $2|S|\le|G|$. The empty set also satisfies the bound. The program enumerates the even permutations in one-line notation, with points indexed from zero. It checks ordered products, including squares. The resulting maximum sizes are as follows.

| Degree | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Maximum | 0 | 0 | 0 | 1 | 4 | 18 |

These are finite computations. The generic optimizer proved below can search each degree, but this gives no structural characterization for the remaining degrees or proof in the upstream module.

## 003–004 · Exponent and special linear groups

[Green 5](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/5.lean) asks for a supremum over all finite nontrivial groups. The upper bound above rules out every exponent strictly greater than one by considering cyclic groups of growing order. Green's list cites the known admissible exponent $11/14$. No result here decides sharpness.

The special linear variant asks for all primes $p$. Enumerating determinant-one matrices in row-major order gives maxima 3 for $p=2$ and 8 for $p=3$. The enumeration checks the group size $p(p^2-1)$. The universal optimizer applies to a supplied multiplication table, but there is no formal identification here with Mathlib's special linear groups.

## 021 · A four-variable equation

[Green 16](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/16.lean) excludes $x+3y=2z+2w$ on four distinct elements. GreenSearch.solution_free_optimum proves the exactness of finite search on the entire interval for every $n$, including zero. The test allows no repeated variables in a forbidden tuple. The first 25 positive arguments give the sizes

    1 2 3 4 5 5 5 6 6 6 6 6 6 7 7 7 8 8 8 9 9 10 10 10 10

The calculation uses zero-based coordinates and adds one for the returned witness. Translation preserves the equation because both sides have coefficient sum four. This does not establish a new asymptotic result or fill the upstream answer.

## Reproduction and proof boundary

Run in this directory with Lean 4.16.0 and Python 3.10 or later.

~~~sh
lean GreenSearch.lean
python3 small_cases.py > replay.json
cmp witnesses.json replay.json
~~~

GreenSearch.lean uses only Std. The unmodified compiler output is in green-check.txt, with the version and exit status added. The declarations audited by #print axioms use only propext, Classical.choice and Quot.sound. No build of Formal Conjectures was performed for this subproject. All names refer to the local GreenSearch namespace. The finite optimizer takes an admissibility test and a list. A candidate is explored only if the enlarged set remains admissible and duplicate-free. Given a feasible target $T$, follow the inclusion branch precisely when the next element is in $T$ and has not been chosen before. Heredity ensures this is permitted. At termination all elements of $T$ have been included. Returning the longer feasible result at each branch therefore attains the maximum. This argument is formalized by best_sound, best_bound and optimize.

The Python program separately encodes each forbidden subset by a mask. With one vertex still missing from a mask, that vertex can be removed from the available choices. It prunes a branch when even including every remaining vertex cannot improve the best witness. It checks every returned witness directly and cross-checks the solver against direct subset enumeration for all 2,047 nonempty subsets of $[-5,5]\cap\mathbb{Z}$ in problem 2. Numerical results have not been independently certified in Lean. The generic Lean algorithm and the Python implementation are different programs.

