/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 850
*Reference:* [erdosproblems.com/850](https://www.erdosproblems.com/850)
-/

@[expose] public section

namespace Erdos850

/--
Can there exist two distinct integers $x$ and $y$ such that $x,y$ have the same prime factors,
$x+1,y+1$ have the same prime factors, and $x+2,y+2$ also have the same prime factors?
-/
@[category research open, question, AMS 11]
theorem erdos_850 :
    ∃ x y : ℕ, x ≠ y ∧ x.primeFactors = y.primeFactors
      ∧ (x + 1).primeFactors = (y + 1).primeFactors
      ∧ (x + 2).primeFactors = (y + 2).primeFactors := by
    sorry

/--
For two consecutive values the answer is yes: Makowski observed that $x = 75$ and $y = 1215$
work, since $75 = 3 \cdot 5^2$, $1215 = 3^5 \cdot 5$, $76 = 2^2 \cdot 19$ and
$1216 = 2^6 \cdot 19$.

[Ma68] Makowski, A., _On a problem of Erdős_. Enseign. Math. (2) (1968), 193.
-/
@[category research solved, AMS 11]
theorem erdos_850.variants.two_consecutive :
    ∃ x y : ℕ, x ≠ y ∧ x.primeFactors = y.primeFactors
      ∧ (x + 1).primeFactors = (y + 1).primeFactors :=
  ⟨75, 1215, by decide, by decide +kernel, by decide +kernel⟩

/--
**Erdős–Woods conjecture.** There is a $k$ such that if $x, y$ are positive integers and
$x + i$ and $y + i$ have the same prime factors for every $0 \le i < k$, then $x = y$.
A negative answer to the main problem is this statement with $k = 3$. Shorey and Tijdeman
show that the explicit abc-conjecture implies it.

Unconditional Lean 4 formalizations now resolve this variant:
- An earlier independent Lean 4 proof (with explicit $k = 5$, via `openai/math`) is at
  `https://github.com/JonahGao786/erdos-woods-lean` (Zenodo DOI `10.5281/zenodo.25417516`).
- An independent Lean 4 (`v4.36.0`) proof matching this statement verbatim via `lsernau/abc-lean`
  (`Theorems.erdos_woods`, commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, independently
  verified at `https://math.mit.edu/~drew/abc-lean/`) is at
  `https://github.com/Magicalliuning/erdos-woods-850-lean`
  (commit `f7bf300ebd4220424ed8830c3d0855ccffba5665`).

[ShTi16] Shorey, T. N. and Tijdeman, R., _Arithmetic properties of blocks of consecutive
integers_. arXiv:1612.05438 (2016), Section 7.
-/
@[category research solved, AMS 11]
theorem erdos_850.variants.erdos_woods :
    ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y →
      (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y := by
  sorry

end Erdos850
