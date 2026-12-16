# 241 · The first band above two

The [binary classification](241.md) also gives the [indexed conclusion](../../catalog/Paper/241.md) at $x=1$, for **every** n. This extension is written only. No independence from prior literature or formal verification is claimed.

Write $w$ for binary weight and set $w(0)=0$. For a positive dyadic $D\le1$ let $k(D)$ be the unique nonnegative integer with $2^{-k(D)-1}<D\le2^{-k(D)}$. By the classification,
$$
 2-D\text{ is fusible}\quad\Longleftrightarrow\quad w(D)\le k(D)+3.
$$
This includes powers of two, where both versions of the test hold. In particular any $D\le1/8$ with weight at most six passes. In $(1,5/4)$ the fusibles are exactly $5/4-t_i$ for $t_i=2^{-i-3}$, $i\ge0$. Indeed the residual after removing $1/2$ from the deficiency lies strictly between $1/4$ and $1/2$ and has at most two bits. Thus $y=9/8$.

For $2\le q<17/8$ put $P=17/8-q$ and $t=t_n$ so $t/2<P\le t$. Then
$$
 d=2P-t\in(0,t],\qquad z=2-d.
$$
The required inverse parent is exactly z. We prove it fusible by induction on a fusion tree for q. In the converse direction a fusible z immediately gives q by fusion with $5/4-t$, since $z-(5/4-t)=3/4+t-d\in(0,1)$.

## Both parents below two

Write $q=a\sim b$, $a\le b$. Both parents exceed one since $a>q-1$. Suppose $b<2$, and write $A=2-a$, $B=2-b$. Then $A\ge B>0$ and $A+B=3/4+2P$. If $P=t$, d is already a power of two, so assume $P<t$.

* If $A\le1/2$, both deficiencies exceed $1/4$ and have weight at most four. The sum lies strictly between $3/4$ and one. Removing the two leading bits leaves $2P$ of weight at most six. Removing its leading bit t gives d.
* If $1/2<A<3/4$, write $A=1/2+e$ with $w(e)\le2$. Thus $e\le3/16$. Now $e+B=1/4+2P<1/2$ so $1/16<B<1/2$ and $w(B)\le6$. Removing $1/4$ and then t from the sum leaves d with at most six bits.
* If $A\ge3/4$, write $A=3/4+r$ with r zero or a power of two. Since $r<2P<2t$, we have $r\le t$ and $B=t-r+d\ge d$. Also $w(d)\le w(B)$. Indeed if $B<t$ then $d<r$ and the bits of d lie below the multiple $t-r$ of r. At $B=t$ we have $d=r$. For $t<B<2t$, use $d=r+(B-t)$, restoring at most the bit removed. Thus $k(d)\ge k(B)$ suffices.

## A parent at or above two

If $b\ge2$, then $1<a\le 2q-3<5/4$, so $a=5/4-t_i$. We have $b=2-2P+t_i$ and $t_i\ge2P>t$, hence $i<n$. Since $2\le b<q$, the induction hypothesis applies at b.

If $i=0$, then $17/8-b=2P$ has band index $n-1$, so the induction hypothesis gives $2-2d$ fusible. Its fusion with one gives z.

Otherwise $2\le b<2+1/16$, so the band index at b is zero and
$$
 d_b=1/8-2t_i+4P,\qquad 2-d_b\text{ is fusible}.
$$
The first two terms form a nonnegative multiple of $2t_i$ and $0<4P\le2t_i$. Thus $w(4P)\le w(d_b)$ by disjoint bits or the power-of-two endpoint. Removing the leading bit of $2P$ gives $w(d)\le w(4P)$, again including equality $P=t$. Since $d\le d_b$, the binary classification gives the result.

## Exact check

This independent mesh check counts 504 positive values among 512 candidates and 13,824 unordered witnesses with both parents below two, plus 503 with a higher parent. For a fixed q the two parents must sum to $2q-1$, and both are smaller than q by legality. The mesh counts are checks only. The proof covers arbitrarily fine parent denominators.

```python
M = 2**12
def ok(v):
    d = 2*M-v
    return d.bit_count() <= 15-(d-1).bit_length()
def inverse(q):
    p = 17*M//8-q
    return 2*M-2*p+(1<<(p-1).bit_length())
A = {v for v in range(M+1, 2*M) if ok(v)}
counts = [0,0]
answers = 0
for q in range(2*M,17*M//8):
    z = inverse(q)
    valid = z in A
    witnesses = [2*q-M-a for a in A if 2*q-M-a in A and 2*q-M-a>=a]
    assert bool(witnesses)==valid
    if valid:
        answers+=1
        for b in witnesses:
            counts[int(b>=2*M)]+=1
        A.add(q)
assert (answers, counts)==(504, [13824, 503])
```

A direct repetition at $x=9/8$ fails because the inverse parent may itself be above two. The next step is to apply this new band test to that parent, keeping track of the second leading bit rather than just the first.
