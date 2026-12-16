# 213 · Counting multiples of three in decimal prefixes

[Indexed question](../../catalog/Other/213.md) · [Research report](213.md) · [Lean source](Decimal33.lean)

**Partial result.** A string of $3k$ consecutive appended primes with the same nonzero residue modulo three produces exactly $k$ new prefixes divisible by three. Each is composite. The residue at the end of the string equals the starting residue. The result holds regardless of how many decimal width changes occur in the string.

## Exact transfer

Write $p_i$ for the prime at zero-based index $i$, so $p_0=2$. With $a_0=2$, the [upstream definition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Other/SmarandacheWellinPrime.lean) appends $p_{n+1}$ using its decimal digit count $d(p_{n+1})$. The standalone hypothesis `Step` is exactly

$$a_{n+1}=a_n 10^{d(p_{n+1})}+p_{n+1}.$$

The results allow arbitrary widths and arbitrary suffixes, imposing only the assumptions explicitly given in each theorem. Specializing $d$ to the upstream width and $p$ to the increasing prime sequence is a mathematical substitution. This is separate from an elaborated Mathlib adapter.

## Two forms of the obstruction

Since $10\equiv 1\pmod 3$, each append adds the residue of the suffix. Thus for three equal nonzero residues, the three new prefixes traverse each residue exactly once. The Lean theorem `blocks` iterates this statement. Its count covers indices $n+1$ through $n+3k$, excluding the prefix already present at index $n$. Growth gives $a_i\ge 2+2i$, so three is a proper divisor at every positive index it divides.

Even a **pair** of consecutive suffixes of equal nonzero residue forces a multiple of three among the old prefix and the two new ones. Indeed, while avoiding zero the only available transition from residue one adds one, and from residue two adds two. The suffix residues would have to alternate. This gives `lateComposite` under the hypothesis that equal nonzero pairs occur arbitrarily late.

[D. K. L. Shiu, *Strings of congruent primes* (2000)](https://www.cambridge.org/core/journals/journal-of-the-london-mathematical-society/article/abs/strings-of-congruent-primes/72849BC6261272AEC21BBEA94E2CAFBE) supplies the external input for residue one modulo three. It yields infinitely many composite prefixes as well as arbitrarily long windows with the exact one-third count. This says nothing decisive about primality of the remaining terms. A single modulus cannot exclude composite numbers coprime to it, and these special windows need not cover a tail.

## Checks

From the repository root run `lake env lean batches/033/Decimal33.lean`. Lean 4.16.0 checked all nine named theorems with axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The external number theory theorem and the original infinitude-of-primes claim are outside these checks.
