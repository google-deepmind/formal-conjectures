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
# Leading Digits of Mersenne Numbers

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Zhaodong Cai, Matthew Faust, A. J. Hildebrand, Junxian Li, and Yuan Zhang.
Origin: [Illinois Geometry Lab
2016](https://iml.math.illinois.edu/research/publications-products-from-igl-research-groups/).
Reference: Z. Cai, M. Faust, A. J. Hildebrand, J. Li, and Y. Zhang, *Leading digits of Mersenne
numbers*, preprint; arXiv:1712.04425v3 (2018; first version 2017).
-/

@[expose] public section

namespace REUF2F.Cai2021Leading
open scoped Topology
open Finset

/-- The base-ten leading digit `D` of a positive natural number ((2.1)). The junk value at zero
is zero. -/
def leadingDigit (m : ℕ) : ℕ :=
  m / 10 ^ Nat.log 10 m

/-- **Conjecture 2.7** (with Definition 2.2). Among consecutive Mersenne numbers, every
positive-length tuple of leading digits has limiting frequency equal to the product of the
Benford frequencies.

All starts `1 ≤ n ≤ N` count, including blocks extending beyond `N`, and
`Nat.nth Nat.Prime (n - 1)` represents `p_n`, with `p_1 = 2`. -/
@[category research open, AMS 11]
theorem conjecture_2_7 {k : ℕ} (hk : 1 ≤ k) (digits : Fin k → ℕ)
    (hdigits : ∀ i, 1 ≤ digits i ∧ digits i ≤ 9) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (#{n ∈ Finset.Icc 1 N | ∀ i : Fin k,
            leadingDigit (mersenne (Nat.nth Nat.Prime (n + i.val - 1))) = digits i} :
          ℝ) / (N : ℝ))
      Filter.atTop
      (𝓝 (∏ i : Fin k, Real.logb 10 (1 + 1 / (digits i : ℝ)))) := by sorry

end REUF2F.Cai2021Leading
