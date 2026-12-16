# ID 398 · A binary certificate and integer descent

[Target](../../catalog/Wikipedia/398.md) · [Lean proof](Basis69.lean) · [Previous computation](../068/rank.py) · [ICARM 4239](https://elliptic-rank.icarm.cloud/curve/4239)

The curve and points are credited to Elkies, Klagsbrun and Li. Acknowledgment to ICARM and NSF grant DMS 2425401. This file checks part of the argument for the same witness studied under ID 394. ID 398 asks only for existence of a reduced rational elliptic curve of rank at least 32.

## Verified computation

I reran the previous computation and matched the 32 values in `rows` to the third components of `chosen`, in order, before elimination. Bit i counts from the least significant bit, with point indices starting at zero. The same convention indexes selected rows in `inverse`. For each i the i-th inverse mask selects original rows whose XOR is exactly 2ⁱ. The kernel checks all 32 equations by ordinary `decide`, independently of the algorithm for constructing the masks.

The lemma `independent` states that for **every** 32-bit unsigned integer c, if each row has zero binary dot product with c, then c = 0. Linearity in the row transfers these zero tests to all 32 unit vectors. The bound c < 2³² is essential since the tests ignore higher bits.

The theorem `descent` allows an arbitrary predicate R on vectors of 32 integer coefficients. Its two hypotheses are that each relation gives an annihilated vector of parity bits and that even relations may be divided by two. The binary result forces every coefficient to be even. Induction on an upper bound for the absolute value of each coefficient then forces zero. This also handles negative coefficients, for which integer division alone need not strictly decrease the absolute value without evenness.

Run `lean Basis69.lean` using Lean 4.16.0 and Std. All eight theorem dependency checks reported subsets of `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining bridge to the curve

Take R to mean that the indicated linear combination of points is the identity. The first missing Lean step is connecting each literal row to the homomorphism obtained by reduction at its good prime followed by multiplication by half the group order. An order congruent to 2 modulo 4 gives a two-element target for that map. The original computation also found 13 points modulo 7. Injectivity on rational 2-torsion at this good odd prime would rule out a nonzero rational point of order two and justify the halving hypothesis. These curve-level facts, the model and points, and the conversion from integer independence to the upstream rank statement remain outside this Lean verification. No exact rank or complete formal solution is claimed.
