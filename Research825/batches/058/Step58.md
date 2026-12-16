# 344 · Orienting a nontrivial integer Büchi run

[Catalog](../../catalog/Wikipedia/344.md) · [Research](344.md) · [Lean source](Step58.lean)

A run of length $M\ge2$ with $a\ne0$ must have $a<0$. Reversing the terms and negating their arguments when necessary puts the run at a positive starting argument $z$. Its nonnegative square roots have strictly decreasing **odd** gaps, ending at a gap of at least three. In particular the first gap is at least $2M-1$.

## Proof

Use nonnegative integer roots $u,v$ at successive arguments $t,t+1$ with $t\ge0$. Since $v^2-u^2=2t+1$, we have $v\ge u+1$. Comparing the difference with $2u+1$ gives $u\le t$, so $a\le0$. If the starting argument is negative, negate both arguments of the first pair and exchange them before this comparison. With $a\ne0$, zero cannot occur as an argument since its putative square would be negative. Thus a run starting negative ends negative. Reversing it gives $z=-(x+M-1)>0$ with the same offset a. A zero **root** remains possible.

A unit gap forces $u=t$, impossible for negative a. The product $(v-u)(v+u)$ is odd, so every gap is odd. For a third root w suppose $w-v\ge v-u=d$. Then
$$
2=w^2-2v^2+u^2\ge (v+d)^2-2v^2+(v-d)^2=2d^2,
$$
a contradiction. Induction on the length using the tail now gives the first-gap bound. In particular $(v-u-1)/2\ge M-1$. Also $2z+1=(v-u)(v+u)\ge(2M-1)^2$, hence $z\ge2M(M-1)$. This last inequality is a written consequence.

## Scope of verification

Lean 4.16.0 with Std compiled eleven declarations. The axiom lists contain only propext and Quot.sound. The predicate `Run` expands range membership to $0\le n<M$ on naturals and requires a nonnegative integer witness at each index. Any integer square has a nonnegative witness by replacing the root with its negative when needed. Conversely such a witness gives a square. The identification with the upstream Mathlib definition is written. The proof uses all lengths $M\ge2$ and preserves the offset a under reversal. It does not bound M uniformly in x and a. The upstream example at $M=4$ has gaps 17, 9 and 7, consistent with these restrictions.
