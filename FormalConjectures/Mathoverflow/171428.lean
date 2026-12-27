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
# MathOverflow 171428: Additive subgroups of $\mathbb{R}$ of dimension $1$ with no subgroup of intermediate dimension

Assuming only ZFC, is there an additive subgroup $G$ of $\mathbb{R}$ such that $G$ has Hausdorff
dimension $1$ and no subgroup $H$ of $G$ has Hausdorff dimension strictly between $0$ and $1$?

Erdős and Volkmann (1966) constructed such a group under the continuum hypothesis: under CH there is
a non-null additive subgroup $G$ of $\mathbb{R}$ such that $G \cap A$ is countable for every null set
$A$. The question asks whether the continuum hypothesis can be avoided.

*References:*
- [MathOverflow 171428](https://mathoverflow.net/questions/171428).
- [ErVo66] P. Erdős and B. Volkmann, *Additive Gruppen mit vorgegebener Hausdorffscher Dimension*,
  J. Reine Angew. Math. 221 (1966), 203–208.
-/

@[expose] public section

open MeasureTheory

namespace Mathoverflow171428

/--
Is there an additive subgroup $G \subseteq \mathbb{R}$ of Hausdorff dimension $1$ such that no
subgroup of $G$ has Hausdorff dimension strictly between $0$ and $1$?

The source asks whether ZFC alone proves that such a group exists. The existence is known under the
continuum hypothesis.
-/
@[category research open, question, AMS 3 28]
theorem mathoverflow_171428 :
    ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = 1 ∧
      ∀ H : AddSubgroup ℝ, H ≤ G →
        dimH (H : Set ℝ) = 0 ∨ dimH (H : Set ℝ) = 1 := by
  sorry

end Mathoverflow171428
