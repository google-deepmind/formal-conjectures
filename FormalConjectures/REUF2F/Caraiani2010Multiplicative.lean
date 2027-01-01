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
# Multiplicative semigroups related to the 3x+1 problem

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Ana Caraiani.
Origin: [University of Minnesota Duluth REU 2005](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: A. Caraiani, *Multiplicative semigroups related to the 3x+1 problem*, Adv. Appl. Math.
**45** (2010), no. 3, 373-389; doi:10.1016/j.aam.2010.01.009.
-/

@[expose] public section

namespace REUF2F.Caraiani2010Multiplicative
/-- **Conjecture 2.1** (Weak qx+1 Conjecture). For every odd prime `q`, the associated semigroup
contains the reciprocal of every positive integer. -/
@[category research open, AMS 11 20]
theorem conjecture_2_1 (q : ℕ) (hq : q.Prime) (hodd : Odd q) (n : ℕ) (hn : 0 < n) :
    (1 / (n : ℚ)) ∈ Subsemigroup.closure
      (insert (1 / 2 : ℚ)
        (Set.range fun k : ℕ ↦
          ((q : ℚ) * k + ((q : ℚ) + 1) / 2) / (2 * (k : ℚ) + 1))) := by
  sorry

end REUF2F.Caraiani2010Multiplicative
