# Batch 003 · Green 14 · 15 December 2026

[Queue](../state.json) · [Index](../../index.csv) · [Previous batch](../002/README.md)

All five targets ask for **equalities**. Each published lower bound passed a standalone Lean check. This batch also rules out families of counterexamples and gives a conditional constraint on every surviving word. The unrestricted upper bounds remain open in this notebook.

| Local row | Target | Seed length | Red points | Most seed reds retained after deleting an endpoint / interior point of a hypothetical good word | Reflection centres required¹ |
|---|---|---:|---:|---:|---:|
| [015](015.md) | W(3,23) = 516 | 515 | 59 | 50 / 52 | 19 |
| [016](016.md) | W(3,24) = 593 | 592 | 64 | 55 / 57 | 25 |
| [017](017.md) | W(3,25) = 656 | 655 | 74 | 65 / 67 | 119 |
| [018](018.md) | W(3,26) = 727 | 726 | 78 | 69 / 71 | 177 |
| [019](019.md) | W(3,27) = 770 | 769 | 79 | 70 / 72 | 177 |

¹ Conditional on the palindromic computations of Ahmed, Kullmann and Snevily (AKS). Retention bounds are upper limits, with no assertion of attainability.

## Statements and sources

The [pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/14.lean#L51-L65) take the natural infimum of all forcing lengths. The [five targets](https://github.com/google-deepmind/formal-conjectures/blob/24fc04406e4499e8d972cea132361e7fa540a082/FormalConjectures/GreensOpenProblems/14.lean#L265-L303) and neighbouring lower bounds still have the same source blob, `06f6c8b666e4121b970a7835ee79cf24dc0c39c3`. Each good word on 1 through n avoids red triples and blue r-term arithmetic progressions, always with positive step. A set of the specified cardinality cannot arise from step zero. Red is colour 0, blue is colour 1.

The forcing set is nonempty by the ordinary two-colour van der Waerden theorem applied at length r, since r ≥ 3. Restriction gives upward closure. Hence its infimum is its least element. A good word of length N−1 proves the lower bound. Equality still requires proving that **every** colouring on N points fails.

[AKS, Table 2 and Appendix A.1](https://arxiv.org/pdf/1102.5433#page=32) supply the numerical lower witnesses. [Run lengths](runs.json) alternate blue and red, starting with blue. [Python](verify.py) reconstructs each word, matches its mask to [Lean](GreenMasks.lean) and uses [two enumeration orders](../002/waerden.py) to test all progressions. A set bit i represents red at i+1. The [kernel argument](../002/MixedMasks.lean) excludes runs by intersecting bit shifts. Boolean functions on the naturals restrict to the finite interval and finite colourings extend by padding. Transport to Mathlib finsets and the infimum is a written argument. We did not build the upstream project or verify another author's Lean submission.

The literature search included the AKS paper, SAT work and later records. In particular [Chowdhury, Codel and Heule, §6.3](https://www.cs.cmu.edu/~mheule/publications/NFM23.pdf#page=13) broke the conjectures at 29 and 30, which does not decide these five lengths. A targeted search of papers and both upstream PR lists found no checked resolution of the five equalities. [DeepMind PR 9594 by synsis](https://github.com/google-deepmind/formal-conjectures/pull/9594) already addresses all five lower bounds. No separate upstream contribution is proposed here.

## Losing seed reds

Let S be the one-based red set of the published seed. For a hypothetical good N-word v, let Dᵢv delete position i and close the gap. Our [finite computation](../../checks/repair86.log) gives

- at least **nine** points of S missing from the red set of Dᵢv for i = 1 or N,
- at least **seven** missing for every interior i.

The number of added reds is unrestricted. The estimates also hold for the reversed seed by reflecting v and the gap. The deletion itself need not preserve goodness. All constraints are imposed on the original N points.

### Exhaustive search argument

[repair.cpp](repair.cpp) inserts a blue placeholder in each gap of the seed. Original reds can only be removed, and every other point, including the placeholder, can become red at no charge. Deleted seeds stay blue. Added reds stay red. Each node tests whether a good target compatible with the choices so far can still be reached.

1. Initially list every red triple by its first two terms. A live triple must lose at least one seed red. Branch on every such point, decreasing the budget. A deletion creates no red triple, so the search continues down the same list. If the budget is zero or no seed is eligible, this branch fails.
2. Once triple-free, scan all positive-step r-progressions. If none are all blue, the current word is a counterexample and the program reports it. Otherwise one point of the first all-blue progression must be added. Branch on each nonseed position of that progression. A deleted seed cannot be added back on that branch.
3. After adding x only triples through x need to be listed. For another red y the possible third terms are 2y−x, 2x−y and the integral midpoint. Enumerate the other pair in increasing order and stay within the board. The list includes every new triple. Backtracking restores each choice.
4. Any fixed feasible target follows at least one branch by choosing a deletion or addition consistent with it. Each step permanently fixes another position along a path. Thus the finite tree covers all admissible targets. Branches may overlap. The **664,843,584 nodes** across **3,262 gaps** count calls, not distinct colourings.

The executable also compares its decision with direct enumeration for all seed masks on 3 through 10 points, blue lengths 3 through 5 and budgets 0 through 3. All 24,480 comparisons agree. This checks the implementation on small boards. The large searches are C++ computations outside Lean.

## A shared reflection pair

A restriction independent of the seed comes from [AKS Definition 5.3](https://arxiv.org/pdf/1102.5433#page=18) and [Table 6](https://arxiv.org/pdf/1102.5433#page=21). Write (p,q) for the published palindromic pair. In particular, lengths p+1 and q+1 admit no good palindrome. This external SAT input was **not** recomputed. The implication below is kernel-checked as `GreenMasks.sharedOrbit` with that hypothesis explicit.

Take any good word in a window admitting no good palindrome. Pair points under reflection in the window centre. A potential red triple has at least one red representative in every pair it uses. A potential blue r-progression has at least one blue representative in every pair it uses. Neither progression has to be monochromatic in the original word.

**Claim.** Some potential red triple and potential blue r-progression meet the same mixed pair. The triple uses its blue member.

Keep equal pairs unchanged. Paint a mixed pair red precisely when either member belongs to some potential blue r-progression. This gives a palindrome. An all-blue r-progression in it would be potential, so any mixed pair it meets would have been painted red. It would therefore be all blue already in the original word, impossible. The palindrome must have a red triple. That triple is potential and some member was originally blue, since the original word is good. Its mixed pair was painted red, so it meets a potential blue progression as claimed.

Apply this argument to all contiguous windows of lengths p+1 and q+1. Their centres are distinct because the lengths have opposite parity. A good N-word would therefore require the claim at (N−p)+(N−q) distinct centres here. [centres.py](centres.py) checks examples of the conclusion directly on the shorter AKS seeds, with [these counts](../../checks/centres.log). This does not certify the palindromic thresholds. The surviving words could meet all of these conditions.

## Reproduction and limits

Run from the root with Lean 4.16.0, Python 3 and a C++17 compiler.

```sh
python3 check_index.py
sh verify.sh
python3 batches/003/centres.py
FULL_REPAIR=1 sh verify.sh
```

The [routine run](../../checks/replay.log) compares the [word checks](../../checks/words003.log) and [smaller budgets 6 and 4](../../checks/repair64.log). The last command adds the longer search. The latter was run separately with `python3 batches/003/verify.py --seeds` as input to `repair 8 6`. The [named audit](../../checks/GreenMasks.json) and [Lean 4.35.0 replay](../../checks/GreenMasks435.log) cover 17 declarations. The only dependencies reported are drawn from `propext`, `Classical.choice` and `Quot.sound`. No local proof of the five equalities is claimed.
