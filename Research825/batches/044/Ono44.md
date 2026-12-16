# 274 · Reduction to everywhere positive integral polynomials

[Indexed question](../../catalog/Paper/274.md) · [Lean source](Ono44.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/PartitionParity.lean#L202-L211)

**Conditional result.** Fix any positive integer $q$, for example 24. It suffices to prove both parity assertions for nonconstant integer-coefficient polynomials $f$ that are positive at **every** natural input and have all nonconstant coefficients divisible by $q$. The constant term can vary. This restricted assertion would imply both parities infinitely often for every polynomial in ID 274, even after restricting the input to any prescribed progression $r+kn$ with $k>0$.

## Two substitutions

Let $g$ be integer-valued at natural inputs, and let $D>0$ clear its coefficient denominators. Write $P=Dg$. For each progression the integer polynomial $P$ satisfies

$$
P(r+Dkn)=P(r)+D Q(n),\qquad Q\in\mathbb Z[X].
$$

The theorem `difference` proves this by induction on the construction of $P$ from constants and the variable using addition and multiplication. The product step uses

$$
(a+Du)(b+Dv)=ab+D(u(b+Dv)+av).
$$

Cancelling $D$ gives $h(n)=g(r+Dkn)=g(r)+Q(n)$, with integer constant $g(r)$. Thus `clearDenominator` produces an integral polynomial on a subprogression of the requested progression. No division in a ring of polynomial functions is needed.

Now choose $R$ large enough that $h(m)>0$ for every $m\ge R$. A second application of the same identity gives

$$
f(n)=h(R+qn)=f(0)+q S(n),\qquad S\in\mathbb Z[X].
$$

It follows that $S(0)=0$. This specialization fixes one output residue modulo $q$ while retaining an unbounded input sequence. The witness $n$ for $f$ yields the input parameter $D(R+qn)$ for the original progression. This parameter is at least $n$, preserving unboundedness of the witness set.

For example, take $g(x)=x(x-1)/2$, $r=1$, $k=3$ and $D=2$. Then $h(n)=18n^2+3n$. At $R=1$ and $q=24$ the resulting polynomial is $21+936n+10368n^2$. Both nonconstant coefficients are multiples of 24. This identity supplies no parity prediction on its own.

## Lean interface and remaining gap

The file represents integral polynomials by the inductive predicate `Integral` on functions from naturals to integers. The input is an integer sequence $g$ with $Dg$ integral in this sense. The theorem `restricted` treats an arbitrary predicate on natural values. Apply it separately to the predicates that the partition number is even or odd. The unrestricted integral-coefficient version is `reduce`.

The following bridges to the pinned Mathlib statement are written arguments. A common denominator exists because the coefficient list is finite. The input values are integers by hypothesis. A nonconstant eventually positive rational polynomial has positive leading coefficient and tends to positive infinity, encoded by `Grows`. This remains true under both substitutions. A subset of the naturals is infinite exactly when unbounded, encoded by `Often`. Natural floor of an integer is its truncation at zero, encoded by `Int.toNat`.

The open obligation is to establish the parity assertions on the restricted class. Fixing an output residue does not make the polynomial image cover the corresponding arithmetic progression. For degree at least two it can be sparse. Results counting parities on all inputs in the residue class therefore do not by themselves prove the hypothesis.

Lean 4.16.0 with Std compiled `lean Ono44.lean`. All seven named declarations were audited. The axiom lists contain only propext and Quot.sound, with no dependencies for `advance` and `along`. The proof uses no partition identities and does not import the upstream module.
