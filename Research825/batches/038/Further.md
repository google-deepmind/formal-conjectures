# 241 · A candidate extension below 9/4

**Written candidate awaiting a full audit.** This would extend the [previous result](One.md) to all $x<5/4$. It is neither the unrestricted conjecture nor a Lean certificate.

For a positive dyadic $E\le1/2$ let $k$ satisfy $2^{-k-1}<E\le2^{-k}$. Write $a_i(E)$ for the exponents of its binary ones in increasing order starting with index zero, extended by infinity after the last bit. The proposed classification is
$$
 9/4-E\text{ is fusible}\quad\Longleftrightarrow\quad w(E)\le a_k(E)+3.
$$
Here w counts ones. For $k=1$ this is the [classification below two](241.md) with $2-q=E-1/4$. If the latter is a power both tests pass, otherwise its leading exponent is $a_1(E)$ and its weight is $w(E)-1$.

## Reduction to the next band

For $k\ge2$ take $x=5/4-2^{-k}$ with successor $y=5/4-2^{-k-1}$. Write $\delta=E-2^{-k-1}$, and choose a power of two s with $s/2<\delta\le s$. Then $s=2^{-k-1-n}$ for the exact interval index n of the conjecture. The requested parent has deficiency $E'=2E-s$ relative to $9/4$, in band $k-1$. When $\delta<s$ the transformation deletes the second bit and shifts the rest one place left. Thus $w(E')=w(E)-1$ and $a_{k-1}(E')=a_k(E)-1$ with the usual infinity convention. At equality both tests pass immediately. The criterion therefore transfers in both directions. By induction on k it suffices for fusibility, since the prescribed other parent $5/4-s$ is fusible and the difference between the two parents is $1-2(E-s)\in[0,1)$.

## Necessity by induction on the fusion tree

The previous two bands follow from [241](241.md) and [One](One.md), the latter using the reduction above. Let $k\ge3$, $q=9/4-E=a\sim b$ with $a\le b$. Put $A=2-a$, $B=2-b$. Then $A+B=1/2+2E$ and $a>q-1>1$. Adding a power of two creates at most one extra one in any binary prefix, since a carry replaces a run by a single bit.

* If $B>0$ and $A\le1/2$, then $A>1/4$ and $B\ge2E$. Hence $w(A)\le4$ and $w(B)\le k+2$. Removing the leading half gives $w(E)\le k+5\le a_k(E)+3$ whenever E is not a power, as $a_k(E)\ge2k+1$. Powers pass trivially.
* If $B>0$ and $A>1/2$, write $A=1/2+\alpha$ with $w(\alpha)\le2$. Now $2E=B+\alpha$. For leading exponent p of B we have $w(B)\le p+2$. The prefix of $B/2$ through p is empty, so that of E has at most two ones. Thus $a_k(E)\ge p+1$ and $w(E)\le p+4$.
* Otherwise $b\ge2$. Write $A=1/2+\alpha$, $w(\alpha)\le2$. Put $D=9/4-b=1/4-\alpha+2E$, so $E<D\le1/4$. Its band index j is at most k and the criterion holds for D by induction.

In the last case if $\alpha\ge1/4$ write $\alpha=1/4+r$ with r zero or a power. Then $2E=D+r$. If $j<k$, each binary prefix of $2E$ has at most one extra bit compared with D. Therefore $a_k(E)\ge a_j(D)+1$ and $w(E)\le w(D)+1$, which suffice. If $j=k$ and D is a power then E has at most two bits. Otherwise $r<E\le2^{-k}$ and $2E>2^{-k}$, giving
$$
 D=(2^{-k}-r)+H,\qquad 0<H<r.
$$
The summands have disjoint bits. Passing to $2E$ replaces the leading run by one bit at exponent k. Therefore the weight does not increase and $a_k(E)\ge a_k(D)$ since $k\ge3$ and the remaining bits are retained before shifting.

If $\alpha<1/4$, then $\alpha\le3/16$, so $D>1/16$ and $j\le3$. For $k=3$ we even have $D>3/16$, so $j<k$ in all cases. Compute $2E=D+\alpha-1/4$. Adding at most two powers and deleting the leading quarter creates at most one extra bit in each prefix through exponent two or later. This includes the case $D+\alpha=1/2$, when $2E=1/4$. Earlier prefixes of $2E$ are empty. Again $a_k(E)\ge a_j(D)+1$ and $w(E)\le w(D)+1$. This completes the candidate proof.

## Finite check

A mesh of spacing $2^{-14}$ gives 3,947 positives among 4,096 candidates. The smaller parent is always below two, so the loop keeps a fixed list of those choices. Finer parent denominators require the analytic argument.

~~~python
r=14
M=1<<r
def below(v):
    d=2*M-v
    return d.bit_count() <= r+3-(d-1).bit_length()
def crit(v):
    d=9*M//4-v
    k=r-(d-1).bit_length()
    f=d
    for _ in range(k):
        if not f: return True
        f^=1<<(f.bit_length()-1)
    return not f or d.bit_count()<=r-f.bit_length()+4
A={v for v in range(M+1, 2*M) if below(v)}
parents=sorted(A)
n=0
for q in range(2*M,9*M//4):
    valid=crit(q)
    assert valid==any(2*q-M-a in A for a in parents)
    if valid:
        n+=1
        A.add(q)
assert n==3947
~~~

The next check is an independent review of the prefix inequalities including sparse powers and the transitions across bands. The argument does not treat $x=5/4$.
