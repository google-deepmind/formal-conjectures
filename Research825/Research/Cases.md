# Partial results by collection

These are written arguments in restricted cases. Numbers refer to the index. None of the following general questions is marked as settled here.

## 128 and 129 · Hilbert–Smith

In [the source formulation](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/HilbertProblems/5.lean), faithfulness and the Hausdorff property of the space already imply the Hausdorff property of the group. For two distinct elements choose a point at which their actions differ. Pull back disjoint neighborhoods by the continuous orbit map at that point.

For an action on the real line by a **compact** group, any increasing element fixes every point. Indeed its positive iterates stay in a compact orbit. If it moves a point up, the iterates increase to a limit fixed by continuity. More directly, within that orbit there are no distinct comparable points related by an increasing element of the orientation-preserving subgroup. To see this, the orientation-preserving subgroup is closed by testing the order of the images of 0 and 1, so its orbit has a smallest element. Every increasing element maps that orbit onto itself and fixes its minimum. Transitivity then makes the orbit a singleton. The same proof applies to an open interval. A faithful compact group on the line therefore embeds in the two-element group of orientations, and as a finite Hausdorff group is a zero-dimensional Lie group. This proves 128 for this action class and rules out a faithful action of the infinite compact additive group of $p$-adic integers in 129 on the line. In dimension zero a connected manifold is a singleton, so any faithful acting group is trivial.

## 148 and 149 · A class of differential equations

Consider a rational formal power series $f=\sum a_j z^j$ satisfying
$$f^{(s)}=\sum_{i=0}^{s-1} c_i f^{(i)} + P(z)$$
where $s\ge1$, the $c_i$ are rational constants and $P$ is a rational polynomial. This is a special case of the [rational differential equation](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/LittProblems/1.lean) with denominator one. Under either integrality hypothesis, **$f$ is a polynomial**.

Put $b_j=j!a_j$ and let $J$ be zero for $P=0$, or one more than its degree otherwise. Coefficient comparison gives
$$b_{j+s}=\sum_{i<s}c_i b_{j+i}\quad (j\ge J).$$
If the coefficients $c_i$ vanish, the conclusion is immediate. Otherwise let $t$ be the least index with $c_t\ne0$. For every sufficiently large prime $p$, the $c_i$ are $p$-integral and $c_t$ is a unit. In row 148 the superlinear hypothesis gives $\omega(p)\ge p+s$ eventually. In row 149 we discard primes dividing $N$ when $N>0$. When $N=0$, the Lean convention $1/0=0$ gives integer coefficients. Thus in either case the coefficients through index $p+s-1$ are $p$-integral.

We have $b_p,\ldots,b_{p+s-1}=0$ modulo $p$ by the factorial factor. For $j=p-1,p-2,\ldots,J$ solve the recurrence for $b_{j+t}$ modulo $p$. Each needed later term is zero by the initial block or a previous step. In particular all the fixed rational numbers $b_{J+t},\ldots,b_{J+s-1}$ vanish modulo every sufficiently large prime. Their numerators must be zero. The recurrence now propagates these exact zeros forward over the rationals. The finitely many remaining coefficients have a common positive denominator, proving the requested localization, and a polynomial is algebraic. The proof does not cover arbitrary nonlinear or variable-coefficient equations.

## 167 and 168 · Two unforced flows

The [whole-space formulation](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Millennium/NavierStokes.lean) requires finite energy. For zero initial data choose the zero velocity and pressure. The energy is zero at all times and its required strict upper bound can be 1.

On the unit torus let $F$ be any trigonometric polynomial with real values and period one. Take $u_0(x)=F(x_2)e_1$. Multiply each Fourier coefficient of frequency $k$ by $\exp(-4\pi^2\nu k^2t)$ and call the resulting function $F_t$. Put $v(x,t)=F_t(x_2)e_1$ and $p=0$. Each mode solves the heat equation and the finite sum is smooth, also across $t=0$. The velocity and pressure are spatially periodic. Since the only velocity component is independent of $x_1$, divergence and the entire transport term vanish. This supplies nonconstant periodic examples. Such flows generally have infinite total energy on the whole space.

## 172–177 · Mutually unbiased bases

The [relative-unitary condition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/OpenQuantumProblems/13.lean) says that cross-basis inner products have squared magnitude $1/d$. The traceless diagonal matrices in each basis have complex dimension $d-1$. Two such spaces are orthogonal for the Hilbert–Schmidt inner product, because the rank-one basis projections have cross inner product $1/d$. Their direct sum lies in dimension $d^2-1$. This gives the upper bound $d+1$.

For a prime power $q$ choose a nontrivial additive character $\chi$ of the field $\mathbb F_q$ by composing a nonzero prime-field linear functional with a primitive root of unity. On the coordinate basis indexed by that field put $W(a,b)e_x=\chi(bx)e_{x+a}$. These $q^2$ unitaries are orthogonal in the trace inner product. Indeed, differing shifts contribute zero on the diagonal, while equal shifts with differing modulations give the sum of a nontrivial character, which vanishes by translation. Their products satisfy $W(a,b)W(c,d)=\chi(bc)W(a+c,b+d)$.

On each of the $q+1$ lines through zero in the field plane the operators commute because $bc=da$. They have a common orthonormal eigenbasis and span its full diagonal algebra by dimension. The traceless parts for different lines are orthogonal by the trace calculation. Subtracting $I/q$ from each rank-one basis projection now gives the unbiasedness condition. This proves equality in prime-power dimensions. Tensoring equally indexed bases across the prime-power factors multiplies the squared overlaps, hence gives at least one plus the smallest prime-power factor in the factorization into coprime prime powers.

| Entry | Dimension | Lower bound | Upper bound |
|---|---:|---:|---:|
| 172 | 6 | 3 | 7 |
| 173 | 10 | 3 | 11 |
| 174 | 12 | 4 | 13 |
| 175 | 14 | 3 | 15 |
| 176 | 15 | 4 | 16 |

These basic bounds leave the five maxima undetermined.

## 178 · Error models

For the [Knill–Laflamme condition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/OpenQuantumProblems/14.lean), $c(0,n)=n$ and $c(e,0)=0$ whenever the parameters are admissible. A line corrects every model for $n>0$. The following upper bound also appears in [PR 10287](https://github.com/google-deepmind/formal-conjectures/pull/10287). See also [Scalar compressions and asymptotically optimal tough error models](https://yuxuanzhang1995.github.io/assets/pdf/agentic/tough-error-models-v1.pdf).

For $1\le e\le n^2$, put $D=e^2+1$ and divide the $n$ coordinates into $D$ blocks of sizes differing by at most one, allowing empty blocks. Label one block by zero. Label the others by the $e^2$ vectors consisting of $u_i$ and, for $i<j$, $u_i+u_j$ and $u_i+\mathrm i u_j$, where the $u_i$ are standard unit vectors in $\mathbb C^e$. Define $A_i$ diagonal, with entries equal to coordinate $i$ of each block label.

The outer products of the nonzero labels form a basis of Hermitian matrices over the reals. The coordinate labels supply the diagonal units, and subtracting these from the other outer products supplies both Hermitian off-diagonal directions. Thus the complex span of $A_i^* A_j$ includes each nonzero-label block projection, by solving for arbitrary values at the independent outer products. The identity gives the remaining block. Enlarge the error span to dimension $e$ if necessary. A correcting code must compress each block projection to a scalar multiple of its own projection. At least one such scalar is nonzero since their sum is one. Rank comparison with that block gives $c(e,n)\le\lceil n/D\rceil$. Consequently $c(e,n)=1$ for $1\le n\le e^2+1$.

For $e=1$ the bound is sharp for every $n\ge1$. Diagonalize $A^*A$ for a generator $A$, and choose a median eigenvalue. Pair the lowest eigenvector with the highest, the next lowest with the next highest, and so on. In each pair choose a unit vector with Rayleigh quotient equal to that median, possible by convexity. Include the middle eigenvector for odd $n$. The disjoint supports make both the ordinary and mixed matrix elements orthogonal across choices, so the compression is scalar on a space of dimension $\lceil n/2\rceil$.
