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
# Possible Sizes of Sumsets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Isaac Rajagopal.
Origin: [University of Minnesota Duluth REU
2025](https://sites.google.com/view/gallian-reu/additional-information/program-bibliography).
Reference: I. Rajagopal, *Possible sizes of sumsets*, Discrete Anal. (2026), Paper No. 2, 24 pp.;
doi:10.19086/da.165102.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Rajagopal2026Possible
open scoped Pointwise
open Finset

/-- The range `R(h,k)` of cardinalities of `h`-fold sumsets of `k`-element integer sets
(Definition 1.1). -/
def sumsetSizeRange (h k : ℕ) : Set ℕ :=
  {n | ∃ A : Finset ℤ, #A = k ∧ #(h • A) = n}

/-- The forbidden triangular set `Delta_{h,k}` (Definition 1.2). -/
def forbiddenDelta (h k : ℕ) : Set ℕ :=
  {n | ∃ l : ℕ,
    l < Nat.min h k - 2 ∧
      h * k - h + 1 + l * h + 1 ≤ n ∧
        n ≤ h * k - h + 1 + l * h + (h - 2 - l)}

/-- **Conjecture 1.6**. For `k > h`, the range `R(h,k)` is exactly the standard interval with
the triangular forbidden set `Delta_{h,k}` removed. -/
@[category research open, AMS 11]
theorem conjecture_1_6_predicted_range (h k : ℕ) (hh : 0 < h) (hk : h < k) :
    sumsetSizeRange h k =
      Set.Icc (h * k - h + 1) (Nat.choose (h + k - 1) h) \ forbiddenDelta h k := by
  sorry

end REUF2F.Rajagopal2026Possible
