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
# C-(k,l)-Sum-Free Sets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Rachel Zhang.
Origin: [University of Minnesota Duluth REU 2019](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: R. Zhang, *C-(k,l)-Sum-Free Sets*, arXiv:2001.00327v3.
-/

@[expose] public section

namespace REUF2F.Zhang2020C
open scoped Pointwise

/-- The maximum cardinality `mu^C_{k,l}` of a noisy sum-free set (Section 1). -/
def noisySumFreeMaximum (n : ℕ+) (C : Finset (ZMod (n : ℕ))) (k l : ℕ) : ℕ :=
  ({A | Disjoint (k • A + (k - 1) • C) (l • A + (l - 1) • C)} :
    Finset (Finset (ZMod (n : ℕ)))).sup Finset.card

/-- **Conjecture 5.1**. Interval noise has the conjectured exact maximum sum-free cardinality for
every modulus and pair of summand counts. -/
@[category research open, AMS 5 11]
theorem conjecture_5_1 (n : ℕ+) (k l c : ℕ) (hl : 1 ≤ l) (hkl : l < k)
    (hc : 2 ≤ c) :
    let C : Finset (ZMod (n : ℕ)) := (Finset.range c).image fun i : ℕ ↦ (i : ZMod (n : ℕ))
    let χ : ℤ := ((n : ℤ) + 2 * ((c : ℤ) - 2)) / ((k : ℤ) + l) - ((c : ℤ) - 2)
    let r : ℤ := (-(k : ℤ) * χ - ((k : ℤ) - 1) * ((c : ℤ) - 2)) %
      (Nat.gcd (n : ℕ) (k - l) : ℤ)
    (noisySumFreeMaximum n C k l : ℤ) =
      max 0 (((n : ℤ) + 2 * ((c : ℤ) - 2) - r) / ((k : ℤ) + l) - ((c : ℤ) - 2)) := by
  sorry

end REUF2F.Zhang2020C
