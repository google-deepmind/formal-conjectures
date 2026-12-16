# 265 · Exact growth law for the Kurepa gcd

[Indexed question](../../catalog/Paper/265.md) · [Lean source](Jump43.lean) · [Previous divisibility bounds](../042/Kurepa42.md)

**Partial theorem.** Write $F_n=n!$, $L_n=!n$ and $g_n=\gcd(F_n,L_n)$. Define

$$
A_n=F_n/g_n,\qquad B_n=L_n/g_n + A_n,\qquad J_n=\gcd(n+1,B_n).
$$

All divisions are exact. The theorem `exactJump` proves $g_{n+1}=g_n J_n$ for every natural number $n$. The earlier bound $J_n\mid n+1$ alone leaves many possible values. The new formula decides which multiplier actually occurs.

## Proof and prime powers

By construction $g_nA_n=F_n$ and $g_nB_n=L_{n+1}$. Removing the common gcd and adding $A_n$ to the second reduced argument gives $\gcd(A_n,B_n)=1$. Thus

$$
g_{n+1}=g_n\gcd((n+1)A_n,B_n)=g_n\gcd(n+1,B_n).
$$

In particular $p^e$ divides the quotient $g_{n+1}/g_n$ exactly when it divides both $n+1$ and $B_n$. This criterion works for any natural base, even a composite one.

The theorem `saturation` gives a further restriction. If $d\mid J_n$ and $d^e\mid F_n$, then $d^e\mid g_n$. Indeed $d$ divides $B_n$, so $d^e$ is coprime to $A_n$. It therefore divides the other factor in $F_n=g_nA_n$. For a prime entering the multiplier, the old gcd must already contain the full power of that prime present in the old factorial.

## What a first failure must look like

Suppose $n\ge4$ and $g_n=2$. Any proper divisor $d>1$ of $n+1$ divides $n!$. If it divides $J_n$, saturation forces $d\mid 2$, hence $d=2$. Now $2^2\mid n!$, and saturation would give $4\mid 2$, impossible. Therefore every divisor of $J_n$ is either 1 or $n+1$.

The theorem `firstRise` adds the assumption $g_{n+1}\ne 2$. Necessarily $J_n=n+1$, every positive divisor of $n+1$ is 1 or $n+1$, and

$$
g_{n+1}=2(n+1),\qquad n+1\mid L_{n+1}.
$$

Thus any first departure after the [checked initial interval](../042/Kurepa42.lean) occurs at a prime and has exactly the displayed size. The [pinned source](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/Kurepa.lean) already contains the global equivalences among the three conjectures. These local formulas still leave the prime obstruction open. At a new prime $p=n+1$, one must exclude $B_n\equiv0\pmod p$.

## Scope and replay

The standalone file repeats the recursive natural-number definitions of the previous batch. The identification of the recursion $L_0=0$, $L_{n+1}=L_n+n!$ with the upstream finite sum follows by appending the last term. This transport to Mathlib and the connection with the earlier interval certificate are written arguments. The divisor characterization of primality appears explicitly in the checked statement.

Lean 4.16.0 with Std compiled `lean Jump43.lean`. All 12 named declarations were audited. The axiom lists contain only propext and Quot.sound, with no dependencies for positivity of the factorial.
