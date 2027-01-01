/-
Copyright 2027 The Formal Conjectures Authors.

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
# Nathanson heights in finite vector spaces

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Joshua Batson.
Origin: [University of Minnesota Duluth REU 2007](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: J. Batson, *Nathanson heights in finite vector spaces*, J. Number Theory **128** (2008),
no. 9, 2616-2633.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Batson2008Nathanson
open scoped Topology

/-- The Nathanson height: the least sum of nonnegative coordinate representatives of a nonzero
vector in the subspace (Section 1). -/
def nathansonHeight {p n : ℕ} (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℕ :=
  sInf {k | ∃ v ∈ V, v ≠ 0 ∧ ∑ i, (v i).val = k}

/-- The limiting height of an integer vector (Section 5). It takes the punctured liminf of the
sum of fractional parts, then the infimum over one period. -/
def limitingHeight {n : ℕ} (a : Fin n → ℤ) : ℝ :=
  sInf ((fun x : ℝ ↦
    Filter.liminf (fun t : ℝ ↦ ∑ i, Int.fract ((a i : ℝ) * t)) (𝓝[≠] x)) ''
      Set.Ico (0 : ℝ) 1)

/-- **Unnumbered conjecture** (Section 7, p. 16). For every fixed codimension, the normalized
Nathanson-height range approaches the limiting-height range at rate `O(p ^ (-1 / n))`. -/
@[category research open, AMS 11]
theorem conjecture_section_7 (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    (fun p : Nat.Primes ↦
      Metric.hausdorffDist
        {x : ℝ | ∃ a ≠ (0 : Fin (m + 1) → ℤ), limitingHeight a = x}
        {x : ℝ | ∃ V : Submodule (ZMod (p : ℕ)) (Fin n → ZMod (p : ℕ)),
          Module.finrank (ZMod (p : ℕ)) V = n - m ∧
            (nathansonHeight V : ℝ) / (p : ℕ) = x})
      =O[Filter.comap (fun p : Nat.Primes ↦ (p : ℕ)) Filter.atTop]
        (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-(1 : ℝ) / n)) := by
  sorry

end REUF2F.Batson2008Nathanson
