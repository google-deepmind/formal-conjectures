# 241 · The initial successor pair at every depth

[Indexed theorem](../../catalog/Paper/241.md) · [Lean source](Fusion38.lean) · [Related analysis](241.md)

**Scope.** The theorem `origin` proves the entire scaled implication for $x=0$, $y=1/2$ and every interval index. The scaling bridge below is written on paper. This is a standalone argument for the first gap, not a proof of the general conjecture.

## Encoding

Take any even power of two D, meaning $D=2^k$ with $k\ge1$. The predicate `F D Q` means that Q is a numerator on this grid with a fusion tree whose every vertex is on the same grid. A leaf has numerator zero. Children A and B produce Q under exactly the inequalities $A<B+D$, $B<A+D$ and the equality $2Q=A+B+D$.

Dividing all numerators by D therefore gives a valid [rational fusion tree](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/FusibleNumber.lean#L35-L40). In reverse, take a **whole tree** witnessing fusibility. Every vertex is nonnegative and dyadic by induction. Finiteness lets us clear every denominator at once, also taking D divisible by $2^{n+1}$ for the desired interval n. Merely clearing the denominator of the root would not justify the conversion.

## The structural invariant

The Lean theorem `shape` proves these two statements simultaneously.

* Below D, the gap $D-Q$ is a power of two, and Q is either zero or at least $D/2$.
* For $D\le Q<3D/2$, there are powers of two $h\le g\le D/2$ with $3D-2Q=g+h$.

The lower range follows because one child must be zero. In the upper range, two children below D contribute their two gaps. Otherwise sort the children $A\le B$ with $B\ge D$. If $A=D/2$, halve the two powers from the invariant on B. The sum is even and divisibility by four follows from the fusion equation. Thus if the smaller power is one, the larger must also be one by parity, which contradicts divisibility by four. If $A>D/2$, the dyadic bound gives $A\ge3D/4$. At equality the larger power for B is $D/2$ and the smaller divided by two is the whole new gap. Above equality one gets $A\ge7D/8$ and $B=D$. The theorem `splitGap` splits a single even power into two equal powers. Conversely `ladder` builds any numerator below D whose gap from D is a power of two, by repeated fusion with zero.

## Extracting the required child

At $x=0$ the lower invariant and the construction of $1/2$ force $y=1/2$. Let $t=D/2^{n+1}$ and $Q=Dq$. The indexed half-open interval becomes
$$
 t<3D-2Q\le 2t.
$$
Since $g+h$ lies in this interval and both are powers of two, $g=t$. Indeed $g<t$ forces $g+h\le t$, while $g>t$ forces $g+h>2t$. Thus the requested numerator $2Q+t-2D$ is precisely $D-h$, covered by `ladder`. Keeping just a single power in the upper invariant would fail already at $q=9/8$, obtained from $1/2$ and $3/4$.

Lean 4.16.0 compiled all nine theorems with axiom lists contained in `propext`, `Quot.sound` and `Classical.choice`. Replay with `lake env lean batches/038/Fusion38.lean`. The next formal obligation is to transport `F` and the interval to Mathlib rationals. A general proof would additionally need to control fusion trees over arbitrary successor gaps.
