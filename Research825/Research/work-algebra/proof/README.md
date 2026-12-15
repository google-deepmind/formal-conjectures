# Entry 209 · A finite counterexample to E677 ⇒ E255

**The implication is false.** The operation of order 377 was reported by [lukasimons on 7 December 2026](https://github.com/teorth/equational_theories/issues/1538). This directory independently reconstructs the numerical witness and provides a standalone Lean kernel certificate. The construction and the priority of the negative answer belong to the cited source.

The upstream project also [merged a Lean verification for a smaller witness of order 197](https://github.com/teorth/equational_theories/pull/1544) on 9 December 2026. The open tag in the exported catalogue is stale.

The [catalogue entry](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Other/EquationalTheories_677_255.lean) asks whether, for every **finite** type with a binary operation, the law

\[
x = y \diamond (x \diamond ((y \diamond x) \diamond y)) \quad (\forall x,y)
\]

implies

\[
x = ((x \diamond x) \diamond x) \diamond x \quad (\forall x).
\]

## Verification argument

Use the carrier `Fin 377`. For each legal left argument \(y\), `Table.lean` supplies an integer \(T_y\). For a right argument \(x\), take the nine bits of \(T_y\) beginning at position \(9x\), counting from the least significant bit, and reduce modulo 377. This defines a total operation even without any assumption about the table. The packed constants are all that the Lean proof needs from the construction.

The Boolean predicate in `Basics.lean` tests E677 in the stated argument order. `Blocks.lean` checks the 377 right arguments in every row, using 47 consecutive blocks of eight rows and one last row. Each of the 142,129 comparisons contributes to the conjunction. `Chain.lean` proves that successive checks cover their concatenated interval and that their conjunction yields equality on arbitrary indexed elements. For E255, the products at the point 0 are

\[
0 \diamond 0 = 27,\qquad 27 \diamond 0 = 11,\qquad 11 \diamond 0 = 50\ne 0.
\]

A single failure suffices. `Witness.lean` packages the operation and laws as `E677.counterexample` and refutes the universal cardinal-indexed assertion as `E677.refutation`. A universal implication quantified over arbitrary finite carriers would in particular apply to this carrier, so this answers the original question.

## Reproduction

Use the Lean version in `lean-toolchain`. From this directory run

```sh
sh verify.sh
```

The only imports are the included modules and Lean's implicit core library. The Boolean blocks use kernel reduction. The original source catalogue and Mathlib are unnecessary for this certificate. The file `Bridge.lean.example` separately illustrates how to specialize the exact Formal Conjectures proposition. It is not compiled by this check and needs a matching checkout and a rebuild under the checkout's toolchain.

Optional regeneration and independent arithmetic cross-check

```sh
python3 generate.py
sh verify.sh
```

The generator checks coverage, valid ranges, row permutations, all E677 pairs and all 377 E255 inputs. E255 fails precisely on labels 0 through 274 in the reconstructed table. The SHA-256 digest of the decimal table, with a single space between entries and a final line feed in each row, is `b19ebe34159e7744809ed4812fae52d0c69adffff3d00c03bfadd7839092e148`. The generator and the digest provide an independent comparison with the source data. Neither is trusted by the Lean proof. No minimality claim is made for 377.


## Optional interface audit

After running the main checker, run `LEAN_PATH=. lean Audit.lean`. Its first example checks the exact two equations on the finite witness. Its second derives a contradiction from the universal implication on all types admitting a finite enumeration. The enumeration used for the counterexample is the identity on the 377 labels.
