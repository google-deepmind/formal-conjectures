# 206 · Equivalent tests for every prefix of Antihydra

[Lean source](Counts32.lean) · [Count statement](../../catalog/Other/206.md) · [Score statement](../../catalog/Other/205.md) · [Research report](206.md)

**Verified reductions.** For the orbit starting at eight, an exact test can be made immediately after each even value. Let $a_0=8$, $a_{m+1}=\lfloor 3a_m/2\rfloor$ and let $b_m$ denote the integer score before processing $a_m$. It starts at zero and changes by $+2$ on even values and $-1$ on odd ones. Then the count inequality holds at every prefix if and only if

$$
\forall m,\quad a_m\equiv 0\pmod 2,\ b_m\ge 0
\quad\Longrightarrow\quad 2^{b_m+3}\nmid a_{m+1}-1.
$$

Here $m$ itself can have either parity. This criterion still requires control over infinitely many states.

## How the tests work

1. **Counting.** Write $E_n,O_n$ for the numbers of even and odd entries at times $0,\ldots,n-1$. The Lean function `positions` filters `List.range n` by residue modulo two. The theorem `faithful` proves that every qualifying index occurs exactly once. Equal orbit values at different times count separately. The theorems `partition` and `exactBalance` give $E_n+O_n=n$ and $b_n=2E_n-O_n$. The theorem `indexed` proves the equivalence with the full quantifiers, constructing the score from counts in one direction. These identities also cover the empty prefix.
2. **Sparse times.** Even without the orbit recurrence, $O_n\le 2E_n$ at every time is equivalent to $E_{3k+1}\ge k+1$ for every $k\ge 0$. Indeed $E_n$ is nondecreasing, so this one test covers $3k+1,3k+2,3k+3$. This is `sparse`.
3. **Odd runs.** If $x$ is odd then $2(\lfloor 3x/2\rfloor-1)=3(x-1)$. Cancelling three in powers-of-two divisibility gives `oddShift`. The theorem `exhaust` shows that $2^j\mid a_n-1$ with $a_n>0$ forces $j$ consecutive penalties from index $n$. Positivity matters because natural subtraction truncates at zero.
4. **Exact obstruction.** If the displayed test fails, the even step takes credit to $b_m+2$ and the next $b_m+3$ penalties bring it to $-1$. Conversely, `runs` proves by induction that $b_n\ge 0$ and $2^{b_n+1}\nmid a_n-1$. Initially this is $2\nmid 7$. An even step uses the displayed test. At an odd step nondivisibility first rules out zero credit, then transfers to the next index by `oddShift`.

## Verification boundary

Run `lake env lean batches/032/Counts32.lean` from the repository root. Lean 4.16.0 checked all twelve named theorems and their `#print axioms` lists contain only members of `propext`, `Quot.sound` and `Classical.choice`. The standalone representation uses residue predicates and duplicate-free lists. The equivalence with the upstream Mathlib notation for filtered interval cardinalities has been compared mathematically. No Mathlib adapter was compiled. Neither universal test has been established for the given start.
