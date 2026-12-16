# 359 · From one descent to a whole progression

[Catalog](../../catalog/Wikipedia/359.md) · [Research](359.md) · [Lean file](Orbit61.lean)

Let C be the ordinary Collatz step and T the shortcut dividing the odd output by two immediately. Let $s_k(x)$ count how many of the first k shortcut inputs are odd. For all natural x, k and q the following identities hold:
$$
s_k(x+2^k q)=s_k(x),\qquad
C^{k+s_k(x)}(x+2^k q)=T^k(x)+3^{s_k(x)}q.
$$
Here superscripts on maps denote iteration. One shortcut costs one ordinary step on even inputs and two on odd inputs since $3x+1$ is then even. A shift by $2^{k+1}q$ preserves the first parity and changes the first shortcut output by $2^k q$ or $2^k(3q)$ respectively. Induction proves the identities.

If $T^k(x)<x$, **no extra slope hypothesis is needed**. Indeed $2T(x)\ge 3^{x\bmod 2}x$, hence $2^k T^k(x)\ge3^{s_k(x)}x$. Strict descent implies $3^{s_k(x)}<2^k$. The identity therefore certifies ordinary descent along the entire progression. As a checked example,
$$
C^{96}(27+2^{59}q)=23+3^{37}q.
$$
This drops below the starting value for every natural q. It does not show convergence of every number in that progression by itself.

The theorem `descent` proves that convergence of every positive start is equivalent to strict ordinary descent from every start above one. The reverse implication uses positivity and strong induction. What is missing is coverage of all starts. One cannot simply impose a fixed bound K on the shortcut descent times. For $K\ge2$ start at $2^K-1$. The first K shortcuts have odd inputs and give $3^i2^{K-i}-1$ at times $0\le i\le K$, a strictly increasing list. This last obstruction is written.

Lean 4.16.0 with Std compiled fifteen declarations. Their axiom lists use at most propext and Quot.sound. The model uses natural remainders for parity and recurses on the iteration count. Its identification with the [upstream](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/CollatzConjecture.lean) definitions uses the equivalence of evenness and zero remainder modulo two and the recursion for function iteration. The bridge to Mathlib was not compiled.
