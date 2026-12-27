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
# Kourovka Notebook Problem 21.132

by A. V. Timofeenko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.132.

- [Ti13] A. V. Timofeenko, *On Golod's construction*, Discrete Math. Appl. 23, no. 5–6 (2013),
  491–501.
-/

@[expose] public section

namespace Kourovka.«21.132»

/-- A group $G$ is *residually finite* if for every non-identity element $g in G$, there exists
a normal subgroup $N 	rianglelefteq G$ of finite index with $g 
otin N$. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧ g ∉ N

/--
Based on the development of E. S. Golod's construction, for each prime number $p$, construct an
infinite finitely generated residually finite $p$-group with a non-trivial finite centre.

The group sought is infinite. Without that restriction the cyclic group of order $p$ is a
witness for every prime $p$: it is finitely generated and residually finite, and its centre is
the whole group, hence non-trivial and finite. Kourovka 9.76 records Golod groups, in the sense
of the adjoint group of a non-nilpotent nil-algebra, that have infinite centre, and Archive
11.101 records a Golod group with trivial centre. Those references describe the neighbouring
cases, so the finite centre asked for here is meant for an infinite group. The phrase "based on
the development of Golod's construction" indicates the expected source of examples. It is not
encoded as a separate Golod-group hypothesis, because the notebook asks for the existence of
such a group rather than requiring the witness to be presented as a Golod group.
-/
@[category research open, AMS 20]
theorem kourovka_21_132 :
    ∀ p : ℕ, p.Prime →
      ∃ (G : Type) (_ : Group G),
        Infinite G ∧ Group.FG G ∧ IsResiduallyFinite G ∧ IsPGroup p G ∧
          Nontrivial (Subgroup.center G) ∧ Finite (Subgroup.center G) := by
  sorry

end Kourovka.«21.132»
