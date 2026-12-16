# 288–289 · Separating multiplicity from location

[Simple on the line](../../catalog/Paper/288.md) · [Distinct in the strip](../../catalog/Paper/289.md) · [Lean source](Zeros47.lean)

**Partial reduction.** ID 289 is equivalent to almost all zeros being simple anywhere in the strip. ID 288 is equivalent to ID 289 together with negligible multiplicity off the critical line. Neither negligible-loss estimate is established here.

## Exact decomposition

In each interval $(T,2T]$ with $T>0$, use one row per distinct complex zero in the open critical strip. Separate zeros with equal imaginary parts remain separate rows. A row stores whether its real part equals $1/2$ and the natural number $m-1$ where $m$ is the analytic multiplicity. Write N for total multiplicity, D for the number of rows, A for the number of simple rows and S for the number of simple rows on the line. Let E be the sum of all extras, R the number of rows with positive extra, B the number of simple rows off the line and O the total off-line multiplicity.

The theorem `losses` proves
$$
 N-D=E,\qquad N-A=E+R,\qquad N-S=E+R+B.
$$
Since $R\le E$, the theorem `sharpBounds` gives
$$
 N-D\le N-A\le 2(N-D),\qquad
 \max(N-A,O)\le N-S\le O+2(N-D).
$$
A double zero on the line attains the factor two. A pair of simple zeros off the line reflected across it gives $E=0$ and $N-S=N$. Thus even symmetry and exact distinctness alone cannot force the on-line conclusion as a matter of counting. These are models of counts, with no assertion of the existence of either configuration for zeta.

## Quantifiers and transfer

For any family of finite windows and nested high-input predicates, `Small` means that for every natural k, beyond some cutoff, k times the loss is at most the total. Theorems `distinctIff` and `lineIff` establish the two equivalences with this quantifier order. They do not require positivity of the total or a fixed upper bound on the multiplicities. For the reverse implication in `lineIff`, take the larger of the excess cutoff at accuracy $4k$ and the off-line cutoff at $2k$.

For the [indexed definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/RiemannZetaZeros.lean#L50-L70) choose real T and the cutoff predicate $T>b$ for natural b. In the closed rectangle over each positive dyadic interval zeta has no pole, and its zeros are isolated because it is analytic there and not identically zero. Compactness gives finitely many zeros, each of finite positive order. Hence the [finite-support sum](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean#L37-L38) is the sum of the row multiplicities. For nonpositive T use empty lists.

For either loss, define the real error at every T to be the loss divided by N when N is positive and zero otherwise. The desired inequality then holds even at empty windows. The integer tests imply convergence to zero by choosing $k>1/\varepsilon$. Conversely the existential error in the original statement bounds the loss by its absolute value times N, giving every positive integer test eventually. Natural cutoffs suffice by the Archimedean property. This translates the exact all-positive-T requirement, including isolated small exceptions.

**Verification scope.** Lean 4.16.0 compiled the standalone file with Std. The ten named declarations reported only propext, Quot.sound and Classical.choice among their dependencies. The analytic passage to finite lists and comparison to the real atTop filter above are written arguments outside the compiled model. The same count identities apply to other functions once finite positive multiplicities in each window have been justified.
