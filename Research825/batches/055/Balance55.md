# 326 · A weighted gap criterion and a failed converse

[Statement](../../catalog/Wikipedia/326.md) · [Research](326.md) · [Lean source](Balance55.lean)

Fix a window of consecutive primes with central index $n\ge K$, counting from zero. Set $c=p_n$, $L_i=p_{n-i}$ and $R_i=p_{n+i}$ for $0\le i\le K$. Define outward gaps $u_i=L_i-L_{i+1}$ and $v_i=R_{i+1}-R_i$ for $0\le i<K$. Strict increase gives the two equations in `Window` with natural subtraction. Their values beyond the window do not matter. Splitting off the last index of the catalog sum gives the recursion `shellSum`.

For a gap sequence g put
$$
D_k(g)=\sum_{i=0}^{k-1}g_i,\qquad W_k(g)=\sum_{i=0}^{k-1}(k-i)g_i.
$$
The second quantity satisfies both $W_{k+1}(g)=(k+1)g_0+W_k(\mathrm{shift}(g))$ and $W_{k+1}(g)=W_k(g)+D_{k+1}(g)$. Hence adding the two outward distances at successive radii yields
$$
\sum_{i=1}^{k}(L_i+R_i)+W_k(u)=2kc+W_k(v).
$$
Thus the order-k test is exactly $W_k(u)=W_k(v)$. If balance holds at k, it also holds at k+1 precisely when $L_{k+1}+R_{k+1}=2c$. Consecutive differences of the weights recover D, and consecutive differences of D recover the individual gaps. This proves that simultaneous balance through K is equivalent to identical outward gap sequences through the window. Order zero is automatic.

Requiring mirrored gaps for an individual order would overrestrict the search. On the consecutive primes 71, 73, 79, 83, 89 the two gap lists are (6,2) and (4,6). Their weights at order two both equal 14, while the first gaps differ. The exact test in Lean uses trial division by every integer from 2 through the candidate minus one. Its list filter certifies the displayed prime window under that definition.

Lean 4.16.0 with Std compiled ten declarations. The three example checks have no axiom dependencies and the other seven use at most propext, Classical.choice and Quot.sound. The identification with Mathlib's primality predicate, indexed prime sequence and finite sums is written only. This reformulation supplies no infinitude theorem. For each fixed k the outstanding task is to realize equal weighted sums in arbitrarily late consecutive prime windows. Different orders may use different centers.
