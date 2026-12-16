# Catch-Up · A sharp endgame interval

[ID 226](226.md) · [Lean file](Game35.lean) · [Indexed statement](../../catalog/Paper/226.md) · [Original evaluator](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/CatchUpConjecture.lean#L112-L171)

Write S for the **sum** of the remaining tokens, m for their maximum when nonempty and d for the current player's deficit. For a finite set of positive tokens the following three shortcuts are valid.

| Deficit | Value from the current player's perspective | Lean declaration |
|---|---|---|
| $S-m < d < S$ | Win | `topBand` |
| $d = S$ | Draw | `exactDraw` |
| $d > S$ | Loss | `beyond` |

For the first line save m for last. All earlier picks together still leave the mover strictly behind, so the opponent cannot interrupt before the winning final pick. In fact the theorem allows any remaining m meeting the displayed inequalities. In the equality case at S every legal pick preserves equality on the remaining position until the final tie.

**Failure at the other endpoint.** At $d=S-m$, the rule switches sides on equality. Saving m for last will then hand it to the opponent when there are other tokens. The theorem `strictBoundary` evaluates three examples at this endpoint by kernel reduction.

| Tokens | d | Outcome |
|---|---:|---|
| 2, 3 | 2 | Loss |
| 1, 2 | 1 | Draw |
| 1, 2, 3 | 3 | Win |

Thus no fixed outcome can be assigned to that endpoint. The examples concern intermediate positions, not initial positions in the conjecture.

## Representation and scope

The file encodes loss, draw and win as 0, 1 and 2. Negation sends x to $2-x$. The maximum capped at two on a list of these codes is the best outcome and the cap has no effect on a well-formed evaluation. Use a duplicate-free list in any order and fuel at least its length. Each pick erases one member, so the fuel-zero comparison is then reached only when the list is empty. Enumerating all members and taking the maximum makes reordering immaterial by induction on the list length, since erasing corresponding members preserves equality of the underlying sets.

The theorem `reduce` converts `full`, which retains both scores and the first-pick flag, into `gap`. The hypotheses require that the mover is no higher than the opponent and that a first move starts at equality. They hold initially and are preserved recursively. Once a token x is picked, the new deficit is $|d-x|$. The perspective reverses exactly when $x\ge d$, including any first move. The early loss test is retained. This accounts for consecutive picks by one player.

The theorem is a standalone evaluator reduction. The interpretation of the encoding, permutation invariance and transport to Mathlib's Finset implementation above are written arguments. A useful next formal step is an induction identifying the encoded outcome with the original `CatchUp.valueAux`. The interval omits the initial deficit zero on every nonempty positive set.

Lean 4.16.0 compiled all eight named checks with `#print axioms` lists contained in `propext`, `Quot.sound` and `Classical.choice`. Replay from the project root with `lake env lean batches/035/Game35.lean`.
