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
# Erdős Problem 1088

*References:*
- [erdosproblems.com/1088](https://www.erdosproblems.com/1088)
- [HHKK26] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, *Subexponential bounds for
  distinct-distance subsets*. Hexagon preprint 2611.00766 (2026).
- [Ei26] F. Eibl, *Distinct distances in high dimension: a square-root bound for Erdős problem
  1088* (2026).
  https://github.com/friedrich-eibl/math/tree/c2a54916a1a28c0a976295b43a87c046ef9e7064/erdos-1088
-/

@[expose] public section

open Filter
open scoped EuclideanGeometry

namespace Erdos1088

variable {d : ℕ}

/-- A finite set of points has all pairwise distances distinct. -/
def PairwiseDistancesDistinct (A : Finset (ℝ^d)) : Prop :=
  distinctDistances A = Nat.choose A.card 2

/-- The finite set `S` contains an `n`-point subset with all pairwise distances distinct. -/
def HasSubsetWithDistinctDistances (n : ℕ) (S : Finset (ℝ^d)) : Prop :=
  ∃ A : Finset (ℝ^d), A ⊆ S ∧ A.card = n ∧ PairwiseDistancesDistinct A

/--
The set of cardinalities `m` such that every `m`-point subset of `ℝ^d` contains an `n`-point
subset with all pairwise distances distinct.
-/
def cardSet (d n : ℕ) : Set ℕ :=
  { m | n ≤ m ∧ ∀ S : Finset (ℝ^d), S.card = m → HasSubsetWithDistinctDistances n S }

/--
The least `m` such that every `m`-point subset of `ℝ^d` contains an `n`-point subset with all
pairwise distances distinct.
-/
noncomputable def f (d n : ℕ) : ℕ := sInf (cardSet d n)

/-- `f d n` is the least cardinality with the required distinct-distance property. -/
@[category API, AMS 51]
theorem f_isLeast (d n : ℕ) : IsLeast (cardSet d n) (f d n) := by
  sorry

/--
Let $f_d(n)$ be the minimal $m$ such that any set of $m$ points in $\mathbb{R}^d$ contains a set of
$n$ points for which any two determined distances are distinct. Erdős Problem 1088 asks to
estimate $f_d(n)$. In particular, is it true that, for every fixed $n \geq 3$,
$$
f_d(n) = 2^{o(d)}
$$
as $d \to \infty$?

The little-$o$ condition is stated after taking the base-$2$ logarithm.

Yes. Howe, Huffman, Kohlmeyer and Kruer proved $f_d(n) \leq 2^{O_n(\sqrt{d} \log d)}$ [HHKK26].
-/
@[category research solved, question, AMS 51]
theorem erdos_1088 :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ)) := by
  sorry

/--
For every fixed $n \geq 3$ there is a constant $C_n$ such that $f_d(n) \leq 2^{C_n \sqrt{d}}$
for all $d \geq 1$.

This was proved in [Ei26]. It removes the $\log d$ factor from the bound of [HHKK26].
-/
@[category research solved, AMS 51]
theorem erdos_1088.variants.sqrt_bound :
    ∀ n ≥ 3, ∃ C : ℝ, ∀ d ≥ 1, (f d n : ℝ) ≤ 2 ^ (C * Real.sqrt d) := by
  sorry

end Erdos1088
