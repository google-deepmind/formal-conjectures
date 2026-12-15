# Entries 259–261 · Knuth's stable marriage questions

[Source statements](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/KnuthStableMarriage.lean) · [Knuth's article](https://doi.org/10.1006/jagm.1996.0020) · [Exact computation](exact.cpp)

## 259 · Minimum

[Han Wu's proof and Lean sources](https://github.com/mimaowang/knuth-minimum-proposals/tree/f00b3fb59b8e13d7e2c57041714ca1a9ec58d154) give the lower bound $(n+1)H_n-n$ with a characterization of equality. See [PR 10552](https://github.com/google-deepmind/formal-conjectures/pull/10552) and the [registry reference from that submission](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000077&version=1). This is an external proof. We compared the conventions and the target, but did not rebuild the external library.

Here is the key reduction in that argument. Let $R_i$ count applicant $i$'s proposals and $I_i$ indicate sole application to the final school. Postpone applicant $i$ until the other $n-1$ have been assigned. The unique empty school remains empty until the process stops. The order of proposals does not change final ranks or proposal sets by the proposer optimality theorem. Given that $i$ reaches step $t$ of their list, the remaining $n-t+1$ entries are uniform. The next one is the vacant school precisely on the event $R_i=t,I_i=1$. Hence
$$
\Pr(R_i\ge t)=(n-t+1)\Pr(R_i=t,I_i=1).
$$
Summing first over $t$ gives $\mathbb E[R_i(1+I_i)]=(n+1)\Pr(I_i=1)$. The expected number of sole applicants is $H_n$ by the vacancy count in Section 1 of the linked proof. Thus the remaining estimate is $\mathbb E\sum_i R_i I_i\le n$. Wu proves it by grouping the signed terms from overlapping rejection paths as sums over forests. The determinant for each regrouped contribution is nonnegative by continuation from the identity. Sections 2–6 of the linked source contain that essential counting argument.

## 260 and 261 · Maximum and uniqueness through size four

A row in the program lists proposers in order of a receiver's preference. Its inverse maps proposer to rank. Relabel proposers so receiver zero has the identity ordering. This preserves expected totals by proposer optimality and the uniform law. Permuting the other receivers also preserves totals, so enumerate their rows in nondecreasing lexicographic order, with repetition. The normalized profile is cyclic exactly when it contains all rotations of the identity once each. Counts below are counts after these two normalizations, not counts of isomorphism classes.

At each step choose the least free proposer. An exhausted free proposer would imply every receiver has a holder, which is impossible. A history of revealed prefixes has multiplicity equal to the product of the factorials of their remaining lengths. Branching to any one of the eligible receivers divides this integer by the remaining length of the chosen list. Keep the highest ranked proposer and free the displaced one, if any. Terminal histories partition all $(n!)^n$ complete profiles. The program checks this mass exactly and uses integer arithmetic for both comparisons.

| Size | Normalized profiles | Completions per profile | Minimum | Maximum | Profiles at maximum |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 4 | 5/2 | 5/2 | 2 |
| 3 | 21 | 216 | 13/3 | 53/12 | 1 |
| 4 | 2600 | 331776 | 77/12 | 4319/648 | 1 |

The maximizer is cyclic at sizes three and four. The size-two tie explains the restriction in 261. This computation gives no upper bound for general $n$.
