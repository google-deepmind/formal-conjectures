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
# (k, lambda)-Anti-Powers and Other Patterns in Words

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Amanda Burcroff.
Origin: [University of Minnesota Duluth REU 2018](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: A. Burcroff, *(k, lambda)-Anti-powers and other patterns in words*, Electron. J.
Combin. **25** (2018), no. 4, P4.41.
-/

@[expose] public section

namespace REUF2F.Burcroff2018K
/-- The least positive length `N(α, k)` forcing a factor that is a `k`-power or a `k`-anti-power
over an alphabet of size `a` (Section 1). -/
noncomputable def N (a k : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ w : List (Fin a), w.length = n →
    ∃ m > 0, ∃ blocks : Fin k → List (Fin a),
      (∀ i, (blocks i).length = m) ∧
      (List.ofFn blocks).flatten.IsInfix w ∧
      ((∀ i j, blocks i = blocks j) ∨ Function.Injective blocks)}

/-- **Conjecture 33** (Section 7, p. 16). The equal-order power/anti-power threshold is
independent of the alphabet size, for alphabets of size at least two. -/
@[category research open, AMS 5 68]
theorem conjecture_33 (k a b : ℕ) (hk : 0 < k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    N a k = N b k := by
  sorry

end REUF2F.Burcroff2018K
