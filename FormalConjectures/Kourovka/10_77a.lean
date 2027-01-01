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
# Conjecture 10.77(a)

by V. P. Shunkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.77.
-/

@[expose] public section

namespace Kourovka.«10.77a»

/--
Suppose that $G$ is a periodic group containing an elementary abelian subgroup $R$ of order 4.
Must $G$ be locally finite if $C_{G}(R)$ is finite?

Remark of 1999: P. V. Shumyatsky (Quart. J. Math. Oxford (2), 49, no. 196 (1998), 491–499) gave
a positive answer in the case where $G$ is residually finite. Part (b) is not stated here.

A subgroup of order $4$ in which every element satisfies $x^2=1$ is elementary abelian. A group is
locally finite if every finitely generated subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_10_77a :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ R : Subgroup G, Nat.card R = 4 →
      (∀ x ∈ R, x ^ 2 = 1) → Finite (Subgroup.centralizer (R : Set G)) →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«10.77a»
