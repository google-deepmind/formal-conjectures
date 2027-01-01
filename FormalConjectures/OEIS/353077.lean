/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# A353077: lexicographically earliest perfect difference sets modulo n*(n-1)+1

A353077 is the triangle read by rows whose `n`-th row is the lexicographically earliest solution
for `n` integers in `0..p-1` whose `n*(n-1)` differences are congruent to `1..p-1` (mod `p`),
where `p = n*(n-1)+1`; if no solution exists, the `n`-th row consists of `n` copies of `-1`.
For example row 4 is `[0, 1, 3, 9]` (`p = 13`), and rows 7, 11, 13, 15, 16 consist of `-1`'s.

Comment from Martin Becker, May 18 2025: "Rows k with k-1 not a prime power are precisely the rows
with -1 values for k <= 2*10^10. Cf. the Gordon (2020) link." This is the cyclic case of the
prime power conjecture for planar difference sets (D. Gordon, *On difference sets with small
lambda*, arXiv:2007.07292). The entry reports it as verified for `k ≤ 2*10^10`; the open problem is
the same statement for every `k`, which is what is stated below.

Formalization notes.
* A row is a solution when its `n` residues modulo `p` have their `n*(n-1)` differences
  `a_i - a_j` (`i ≠ j`) congruent to `1, …, p-1`, i.e. every nonzero residue modulo `p` occurs
  exactly once as such a difference. The residues are then automatically distinct (a repeated
  value would give the difference `0`), so a solution is a set `S` of `n` elements of `ZMod p`
  in which every nonzero `d : ZMod p` is `x - y` for exactly one ordered pair `(x, y)` of
  distinct elements of `S`. Lexicographic minimality is irrelevant to whether a row is `-1`.
* "k-1 is a prime power" uses Mathlib's `IsPrimePow` (`q ^ m` with `q` prime and `m ≥ 1`).
  The statement is taken for `k ≥ 3`: rows 1 and 2 (`[0]` and `[0, 1]`, with `k-1 = 0` and `1`)
  are degenerate, and with the convention `1 = q^0` row 2 agrees with the comment while row 1
  (where `k-1 = 0`) is outside any reading of it. Every row `k ≥ 3` is covered.

*References:*
- [A353077](https://oeis.org/A353077)
- D. M. Gordon, *On difference sets with small lambda*, [arXiv:2007.07292](https://arxiv.org/abs/2007.07292)
- J. Singer, *A theorem in finite projective geometry and some applications to number theory*,
  Trans. Amer. Math. Soc. **43** (1938), 377-385.
-/

@[expose] public section

namespace OeisA353077

/-- The `n`-th row of A353077 is not `-1`'s: there are `n` residues modulo `p = n*(n-1)+1`
whose `n*(n-1)` ordered differences are congruent to `1, …, p-1`, each exactly once. -/
def HasSolution (n : ℕ) : Prop :=
  ∃ S : Finset (ZMod (n * (n - 1) + 1)), S.card = n ∧
    ∀ d : ZMod (n * (n - 1) + 1), d ≠ 0 →
      (S.offDiag.filter (fun q => q.1 - q.2 = d)).card = 1

/-- Row `4` of A353077 is `[0, 1, 3, 9]`: these residues form a perfect difference set
modulo `13`. -/
@[category test, AMS 5]
theorem hasSolution_four : HasSolution 4 :=
  ⟨{0, 1, 3, 9}, by decide, by decide⟩

/-- Becker's comment as a conjecture for all rows: for `k ≥ 3`, row `k` of A353077 consists of
`-1` values if and only if `k - 1` is not a prime power. This is the cyclic case of the prime
power conjecture for planar difference sets. -/
@[category research open, AMS 5 51]
theorem not_hasSolution_iff :
    ∀ k : ℕ, 3 ≤ k → (¬ HasSolution k ↔ ¬ IsPrimePow (k - 1)) := by
  sorry

/-- Singer's theorem: if `k - 1` is a prime power then a cyclic perfect difference set of size
`k` modulo `k * (k - 1) + 1` exists, so row `k` does not consist of `-1` values. This is the known
direction of `not_hasSolution_iff`. -/
@[category research solved, AMS 5 51]
theorem hasSolution_of_isPrimePow (k : ℕ) (hk : IsPrimePow (k - 1)) : HasSolution k := by
  sorry

end OeisA353077
