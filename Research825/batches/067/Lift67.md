# ID 386 · A square criterion for uniqueness above the triple

[Catalog entry](../../catalog/Wikipedia/386.md) · [Lean proof](Lift67.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/DiophantineTuple.lean) · [Dujella on the regular extension](https://web.math.pmf.unizg.hr/~duje/quint.html)

For a positive integral Diophantine triple, choose natural roots with
\(r^2=ab+1,\ s^2=ac+1,\ t^2=bc+1\). Write \(B=a+b+c+2abc\).
The standard candidate is \(d_+=B+2rst\). The lemma `productSquare` certifies that the upstream radicand equals the square of rst.

## What was proved

* `regular` constructs a larger extension for every such triple. The witnesses for the three new squares are \(at+rs, bs+rt, cr+st\), in order. This construction needs no ordering.
* For \(a\le b\le c\), the lemma `median` uses \(b^2(ac+1)\le(ab+1)(bc+1)\), multiplies by \(s^2\), and reflects the inequality between squares to obtain \(abc+b\le rst\). Consequently \(B\le c+2rst\).
* For any \(d>c\), `criterion` proves
  \[
  d=d_+ \quad\Longleftrightarrow\quad |d-B|^2=4(ab+1)(ac+1)(bc+1).
  \]
  The bound on B rules out the other sign. Computing only the truncated natural subtraction \(d-B\) would lose information about candidates below B. The code uses the sum of both truncated differences instead. At the boundary, the triple (1,3,8) gives B = 60 and roots (2,3,5). Both 0 and 120 satisfy the identity, so the size condition matters.
* `reduction` transfers this equivalence to the universal assertion over larger extensions. The unresolved step is proving that the three new square constraints force the displayed identity, or producing a larger extension that violates it. One next step is to bound the nonzero discrepancy along the simultaneous Pell recurrences for the three witnesses.

## Scope of verification

Lean 4.16.0 with Std compiled `Lift67.lean`. Each of the seven theorem checks reported only `propext` and `Quot.sound`. The code works with explicit roots and new pair constraints. Passing from the upstream three-element finite set to sorted positive entries, identifying the product of roots via Mathlib's `Nat.sqrt`, and translating `Joins` back to the four-element finite set are paper-level bridges. The upstream module was not compiled here. No uniqueness theorem or new result on the status of the conjecture is claimed.
