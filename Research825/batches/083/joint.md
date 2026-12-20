# A joint consequence for all five entries

On paper, conditional on the [external Schanuel bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel.lean), **the five real targets of 465–469 are jointly algebraically independent**. This uses the rank bound on finite tuples, with no new claim of priority. It gives a common proof, separate from the finite checks.

Write L = log π. The rational independence of 1 and iπ and their exponentials e and −1 give transcendence degree at least two for ℚ(iπ,e). Adjoining i is algebraic, so e and π are independent. If L were rational it would equal a/b with a,b positive integers since π>1. Then e^a=π^b contradicts this independence. The triple (1,iπ,L) is now rationally independent. Its exponentials e,−1,π give independence of e,π,L by the same rank bound and algebraicity of i.

Apply the bound a third time to

    1, iπ, L, e, eL, πL.

The imaginary part eliminates iπ from any rational relation. The five remaining entries are distinct monomials in e,π,L. Their independence over ℚ follows from algebraic independence of those three numbers. Counting the first argument 1 is essential. The exponentials of the six terms are e,−1,π,e^e,π^e,π^π. With i adjoined the generated field is therefore

    ℚ(i, e, π, L, e^e, π^e, π^π).

It has transcendence degree at least six. Replacing π by eπ leaves this field unchanged since e is nonzero. After discarding algebraic i the six displayed real generators remain algebraically independent. Discarding e yields the claim. In particular any nonconstant rational polynomial in the five targets takes a transcendental value. Indeed substitution into a nonzero univariate polynomial produces a nonzero polynomial by total degree.

The same counting argument permits appending any finite list of further distinct monomials in e,π,L other than 1,L,e,eL,πL. The new exponentials each add at most one generator while the rank increases by the full number of additions. The exclusion of repeated monomials is necessary. For instance attaching the argument L a second time adds π again. No independence of arbitrary analytic expressions follows.

**Joint exact experiment.** [joint.py](joint.py) reads all five certified intervals. It eliminates 51,520,374,360 nonzero integer linear forms on 1 and these five numbers, with coefficients from −30 to 30. Each value is scaled by 10^90 and rounded down from its lower endpoint. The absolute error of a sum is at most 30 times the sum of the five outward-rounded widths. On splitting the six weights into triples, binary search compares the closest right sums to each negated left sum. Each list has a unique zero, so checking the next neighbor as well handles the discarded all-zero vector. The [lower bound](joint.log) is positive. Finite height and degree one do not imply algebraic independence.
