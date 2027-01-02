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
# Conjecture 21.105

by M. Petschick

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.105.
-/

@[expose] public section

namespace Kourovka.«21.105»

/--
(D. Segal). A group word $w$ is said to be concise in a class $\mathfrak{C}$ of groups if for every
group $G$ in $\mathfrak{C}$ such that the set $G_{w}$ of word values of $w$ in $G$ is finite, the
verbal subgroup $w(G)=\langle G_{w}\rangle$ is also finite. Is every word concise in the class of
residually finite groups? See (D. Segal, Words. Notes on verbal width in groups, Cambridge Univ.
Press, 2009) for a partial solution.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_105 :
    ∀ (w : FreeGroup ℕ) (G : Type) (_ : Group G), Group.ResiduallyFinite G →
      (Group.wordValues w G).Finite → Finite (Group.verbalSubgroup {w} G) := by
  sorry

end Kourovka.«21.105»
