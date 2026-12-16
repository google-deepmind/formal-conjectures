# 361 · One candidate per residue for a prescribed return time

[Catalog](../../catalog/Wikipedia/361.md) · [Research](361.md) · [Lean source](Loop62.lean) · [Shortcut iteration](../061/Orbit61.md)

Let T be the shortcut map, with odd output $(3x+1)/2$. Fix a positive return time k, not necessarily minimal, and a positive start $x=r+2^kq$ with $0\le r<2^k$. Let s count the odd inputs among the first k shortcut steps from r. The [affine identity](../061/Orbit61.lean) gives the same count from x and
$$
T^k(x)=T^k(r)+3^s q.
$$

**Exact criterion.** A return $T^k(x)=x$ occurs if and only if $3^s<2^k$ and $T^k(r)=r+(2^k-3^s)q$. For necessity, $3^s x\le2^k T^k(x)$ gives the weak slope inequality, strict by parity. The rest follows by substitution. Thus a test takes each residue and, when the slope is admissible and $T^k(r)\ge r$, checks divisibility of $T^k(r)-r$ by $2^k-3^s$. Keep the resulting quotient only if it gives a positive start. Rounding down without checking divisibility is insufficient. Every larger start of the same residue drops after k steps, while every smaller one rises.

**Additional bound.** For $z<d2^k$ we have $T^k(z)<d3^{s_k(z)}$. Indeed an even first input gives $T(z)<d2^{k-1}$, and an odd first input gives $T(z)\le3d2^{k-1}-1$. Apply induction. Taking $d=1$ gives, on a positive return,
$$
0<r\le r+(2^k-3^s)q=T^k(r)<3^s.
$$
The strict lower endpoint uses $T^k(0)=0$. Consequently $x(2^k-3^s)<3^s(2^k-r)$ by multiplying out. This last inequality is a written consequence.

The trivial cycle has k = 2 and starts 1 and 2, both satisfying these tests. The obstruction for ID 361 must concern starts above two. The [upstream definition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/CollatzConjecture.lean) also demands distinct entries over the period and counts local minima m. Every such cycle supplies a return. Conversely any return has a least positive return time, with distinct entries before it since an earlier repetition would give a shorter return by iterating both repeated states to the original endpoint. Taking the actual count then supplies m. Bounded k only gives a finite search and these tests do not rule out unbounded k.

Lean 4.16.0 with Std compiled thirteen declarations using Orbit61. The axiom reports contain at most propext, Classical.choice and Quot.sound. The identification with upstream iteration, the least-period argument and the local-minimum count are written only.
