# 205 · Exact parity classes and a limit on finite-prefix arguments

[Indexed question](../../catalog/Other/205.md) · [Research report](205.md) · [Lean source](Parity31.lean)

**Verified partial result.** Under $H(x)=\lfloor 3x/2\rfloor$, the first k parities determine the starting integer modulo $2^k$, and every k-bit string occurs for exactly one residue. Moreover for every k there is a starting integer y with
$$
y\equiv 8\pmod {2^k},\qquad b_y(3k+1)<0,
$$
where $b_y$ uses the same score recurrence as the indexed problem, starting at zero. Thus a proof valid for every start with the observed finite parity history of 8 cannot establish perpetual nonnegativity. The specific initial value is essential. The statement makes no assertion of a negative score for 8 itself.

## Checked argument

The function `orbit x k` is $H^k(x)$. The function `bits x k` stores the parities at times zero through $k-1$ with the newest first, using true for even. The function `score x k` adds two for each even value and subtracts one for each odd value over precisely those k times. The theorem `transfer` identifies the orbit and score at 8 with all sequences satisfying the four original recurrence hypotheses.

The lifting identity in `shift` is
$$
 H^k(x+2^k q)=H^k(x)+3^k q.
$$
It follows by induction because the increment at the last division is still even. By `oddFactor`, the parity of $3^k q$ is that of q. Applying the formula to quotient and remainder gives `digit`. At each step the old residue and the next parity recover the next binary digit, so `cylinder` gives the equivalence between equal traces and equal residues. The theorem `lift` constructs either choice of the next parity using x or $x+2^k$. Starting from zero and repeating this, `realizes` produces a representative smaller than $2^k$ for every k-bit trace. Two such representatives with equal traces agree by the remainder criterion.

The theorem `score_eq` proves that equal traces have equal scores. The theorem `extension` preserves k initial parities while reducing the score by t over t additional steps. At each step it chooses the odd continuation. Taking $t=2k+1$ suffices for `obstruction` because the score after k steps is at most $2k$.

## Boundary

The bijection yields exact uniformity of parity histories if one randomizes the starting residue uniformly. For fixed start 8, there is only one residue at every depth. A statement about typical starts does not control that nested sequence. One would still need to rule out visits to the negative-score classes specifically for this sequence, or produce one negative prefix at 8.

Run `lake env lean batches/031/Parity31.lean` from the repository root. All ten named declarations compiled with Lean 4.16.0 and each axiom list was contained in `propext`, `Quot.sound` and `Classical.choice`. The argument is for the arithmetic recurrence. No machine simulation or nontermination theorem is formalized.
