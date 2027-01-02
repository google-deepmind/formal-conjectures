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
# Problem 21.135

by A. V. Vasil'ev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.135.
-/

@[expose] public section

namespace Kourovka.«21.135»

open Group (Irr₁ SameDegrees)

/-- Every group has the same irreducible character degrees as itself. -/
@[category test, AMS 20]
theorem sameDegrees_refl (G : Type) [Group G] : SameDegrees G G :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/--
For a finite group $G$, let $\chi_1(G)$ denote the totality of the degrees of all irreducible
complex characters of $G$ with allowance for their multiplicities. Suppose that $H$ is a finite
group with $\chi_1(H) = \chi_1(G)$. If $G$ has trivial solvable radical, must $H$ also have
trivial solvable radical?

The solvable radical of a finite group is its largest solvable normal subgroup; it is trivial
exactly when the group has no nontrivial solvable normal subgroup.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_135 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G),
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ (H : Type) (_ : Group H) (_ : Finite H),
        SameDegrees H G →
        ∀ N : Subgroup H, N.Normal → Group.IsSolvable N → N = ⊥ := by
  sorry

end Kourovka.«21.135»
