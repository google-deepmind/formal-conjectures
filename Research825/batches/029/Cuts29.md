# 192–195 · A gap above minimum support on even numbers of parties

[Lean source](Cuts29.lean) · [8,4](192.md) · [8,6](193.md) · [8,10](194.md) · [10,6](195.md)

**Necessary condition.** For $2k$ parties of local dimension $d\ge1$, the computational support size of an AME state is either $d^k$ or at least $d^k+2^k$. For $k\ge4$ a further written argument improves the excess to $3\cdot 2^{k-1}$. This excludes a range of sparse searches. It leaves unrestricted existence untouched.

| Local ID | $(2k,d)$ | Minimum if attainable | Next possible lower bound |
|---|---|---:|---:|
| 192 | (8,4) | 256 | 280 |
| 193 | (8,6) | 1296 | 1320 |
| 194 | (8,10) | 10000 | 10024 |
| 195 | (10,6) | 7776 | 7824 |

## From amplitudes to fibres

Put $m=d^k$. Scale every squared amplitude by m. For every choice of k coordinates and every assignment to them, the weights of the matching configurations sum to one. This follows by taking a diagonal entry of the corresponding maximally mixed reduced density matrix. All choices of the coordinates are covered by the party permutations in the [pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/OpenQuantumProblems/35.lean#L210-L249).

All nonzero weights lie in $(0,1]$. Let u count the words of weight one and let F contain the f words with weight strictly between zero and one. For each cut the u unit words occupy distinct fibres and exhaust their weights. The remaining $t=m-u$ fibres each contain at least two elements of F, so $f\ge 2t$. If F is empty, the support has size m. Otherwise any word of F has another word of F agreeing with it on any prescribed list of at most k coordinates. Extend the distinct coordinates in the list to a balanced cut and use the fibre containing the word.

## A decision tree

In any nonempty family with that agreement property, choose two distinct words, which exist by the empty list test. Choose a coordinate where they differ. Split on whether this coordinate equals its value at the first word. Both children are nonempty. Every word in either child retains the agreement property for lists of length at most $k-1$ within that child when $k>0$, by adjoining the splitting coordinate to the test. At k zero there are still two words. Induction therefore gives $f\ge2^{k+1}$. The excess over m is $f-t\ge f/2\ge2^k$.

The tree estimate is sharp for the agreement property alone. Binary words free on $k+1$ coordinates and fixed elsewhere have size $2^{k+1}$ and always permit a flip outside the tested coordinates. They need not realize the AME marginals. Off-diagonal cancellation and equal row weights are additional constraints.

## Verification boundary

The Lean predicates use a list of words, an entry function and the assumption that distinct words differ at some coordinate. Take each element of F once. The proof uses only the agreement property, with repeated indices permitted in a list. The arithmetic theorem then uses the fibre counts. The reduction from complex amplitudes to the fibre identities and the translation to the upstream finite types are written mathematics. No AME witness or general nonexistence proof follows.

## Refinement using the purity of the fractional block

For k equal to four or five the excess in the nonminimal branch is at least **20 or 40**, respectively. This refinement combines the decision tree with the purity argument in [193](193.md). It is written mathematics beyond the Lean statement.

Write $D=2^k$. Each symbol occurring in F at a fixed coordinate occurs at least D times by applying the decision tree with one fewer test to that fibre. Thus either $f\ge3D$, already giving excess at least $3D/2$, or the fractional words use at most two symbols at each site. In the latter case relabel them locally as binary and normalize the fractional amplitudes alone to obtain a pure $2k$-qubit state.

For every balanced cut the original unitary matrix, after scaling by $\sqrt m$, splits into u isolated unit entries and a t by t unitary block on the fractional rows and columns. Indeed each unit entry exhausts its entire row and column, leaving zero cross terms. Thus the qubit state's reduction is diagonal on precisely t basis words, with eigenvalue $1/t$ on each. In particular $1\le t\le D$ and the mean normalized half purity is $D/t$. This conclusion needs row orthogonality in addition to the classical support counts.

Use the Pauli sums $A_j$ and normalized purity sums $B_i$ of [193](193.md), replacing eight by $n=2k$. For odd t every product of Z operators on j sites, $1\le j\le k$, has expectation an odd integer divided by t, by extending the sites to a half cut. Hence $A_j\ge\binom nj/t^2$ for these j. For even t use zero.

Let $C_{ij}=\binom{n-j}{i-j}$ with zero for $i<j$, and $R_{ij}=4^{i-k}C_{n-i,j}-C_{ij}$ for $i>k$. Complementary purities give $A_{k+1}=\sum_{j=0}^k R_{k+1,j}A_j$, followed by
$$
 A_{k+2}=\sum_{j=0}^k a_j A_j,\qquad
 a_j=R_{k+2,j}+R_{k+2,k+1}R_{k+1,j}.
$$
With $b=a_k$, nonnegativity forces
$$
 a_0+b\binom nk (D/t-1)\ge\sum_{j=1}^k (bC_{kj}-a_j) A_j.
$$
[gap.py](gap.py) recomputes all coefficients, checks the penalties are nonnegative and tests each integer t with the parity bound. It gives $t\le12$ at k = 4 and $t\le24$ at k = 5. At k = 4 the parity term is needed to eliminate 13. Since $f\ge2D$, the claimed gaps follow. In particular the 8-party dimension-ten support is either 10000 or at least 10020. The separate bounds in 192 and 193 are stronger for their respective dimensions. Nothing here proves that a boundary case is attainable.

## Excluding binary residual support for k at least four

Assume F is nonempty and the excess $f-t$ is less than $3\cdot2^{k-1}$. Then $f\le2(f-t)<3\cdot2^k$. Each nonempty fibre in F of a single coordinate has at least $2^k$ words by the same tree argument at depth $k-1$. Thus every coordinate takes at most two values on F.

Fix any assignment to $k-1$ coordinates occurring in F. Its total scaled weight within F is the number of its occupied extensions in F to any one additional coordinate, since each occupied k-tuple in F has weight exactly one. This number is independent of the additional coordinate and lies in $\{1,2\}$. If it is one, every remaining symbol is determined, contradicting the agreement property. Thus both values occur for every additional coordinate. Every coordinate therefore uses two symbols on F. Relabel these locally by zero and one. Within any k-coordinate projection one may flip any one bit of an occupied pattern while retaining the other bits. Hence every binary pattern occurs.

Restrict the original amplitudes to F, relabel as above and renormalize. For every balanced cut each of the binary rows was already exhausted by entries of F in the original tensor. Thus their mutual inner products are unchanged before renormalization, since all deleted entries on those rows were zero. All these rows have equal squared norm. Consequently this restriction would be an AME state of $2k$ qubits.

Here is the obstruction. For a subset S of qubits write its reduced density matrix in the tensor basis of the identity and the three Pauli matrices. These four matrices are orthogonal with squared Hilbert–Schmidt norm two. Thus $2^{|S|}\operatorname{tr}(\rho_S^2)$ is the sum of squared expectations over Pauli strings supported inside S. Expectations of nonidentity strings of weight at most k vanish by maximal mixing. For $|S|>k$ the purity equals that of the complement by the singular values of the pure-state coefficient matrix, hence equals $2^{-(2k-|S|)}$. At size $k+1$ the scaled purity is four, so strings supported on exactly that subset contribute three after subtracting the identity. At size $k+2$ the scaled purity is sixteen, yet the identity and the $k+2$ different subsets of size $k+1$ already contribute $1+3(k+2)>16$ when $k\ge4$. This contradiction proves the stronger bound used in the table.

Run `lake env lean batches/029/Cuts29.lean` from the root. All four declarations compiled with Lean 4.16.0 and each axiom list was contained in `propext` and `Quot.sound`. The exclusion of binary residual support and the improved table values are written arguments only.

## Conditioning once more for the four indexed cases

For k equal to four or five the excess is at least $9\cdot2^{k-2}$, improving 24 and 48 to **36 and 72**. The first of these improvements uses the external nonexistence of a seven-qubit AME state.

By the preceding argument, if F is nonempty some coordinate in F takes at least three values. Fix any one of its values that occurs. In that slice every projection to $k-1$ remaining coordinates still has total scaled weight zero or one in each cell. The agreement property persists through lists of length $k-1$. If all remaining sites used at most two symbols, the same extension argument on $k-2$ coordinates would force every binary $(k-1)$-tuple to occur on every such projection. Restricting the amplitudes to the slice and normalizing then gives a pure AME on $2k-1$ qubits. Indeed the compared rows of the original balanced flattening all include the fixed site on the row side, so they retain their full inner products. Their column indices now range over k remaining sites. This argument needs no square matrix for the restricted tensor.

Seven qubits are excluded by [Huber, Gühne and Siewert](https://arxiv.org/abs/1608.06228). For nine use the [shadow calculation in 195](195.md) with nine sites. Write $a_j$ for the sum of squared expectations on exactly a given support of size j. It is independent of the chosen support by induction, since $\sum_{l\le j}\binom jl a_l=2^{\max(0,2j-9)}$ from complementary purities. The first shadow $\sum_j(-1)^j(27-4j)\binom9j a_j$ would be −1152, impossible by positivity.

Thus each of at least three slices itself has some site with at least three values. Each resulting subslice has at least $2^{k-1}$ words by the tree bound after fixing two coordinates. This proves $f\ge9\cdot2^{k-1}$ and gives the claimed excess by halving. See [gap.py](gap.py). Together with the stronger individual results the relevant lower bounds are 512, 1584, 10036 in the nonminimal branch of 194, and 9504 for 195. The extra arguments here have not been formalized.
