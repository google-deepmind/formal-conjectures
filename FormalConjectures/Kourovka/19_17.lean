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
# Problem 19.17

by J. O. Button

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.17.
- [Oz26] C. Ozols, *A finitely presented soluble group with infinite virtual first Betti number*,
  [hexagon:2612.07263](https://hexagonmath.org/2612.07263) (2026).
- [BK15] M. R. Bridson and D. H. Kochloukova, *The virtual first Betti number of soluble groups*,
  Pacific J. Math. 274 (2015), 497–510, [arXiv:1409.6029](https://arxiv.org/abs/1409.6029).
-/

@[expose] public section

namespace Kourovka.«19.17»

/-- The first Betti number of a group $G$, as the Notebook defines it: the maximum $n$ for which
there is a surjective homomorphism $G\to\mathbb{Z}^n$. For a finitely generated group these $n$
are bounded, so `sSup` is a true maximum. -/
noncomputable def firstBetti (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ | ∃ f : G →* Multiplicative (Fin n → ℤ), Function.Surjective f}

/-- The set of first Betti numbers over all the finite index subgroups of $G$ is unbounded
above. -/
def UnboundedVirtualBetti (G : Type*) [Group G] : Prop :=
  ¬ BddAbove {n : ℕ | ∃ H : Subgroup G, H.FiniteIndex ∧ firstBetti H = n}

/--
Suppose that $G$ is a finitely presented group such that the set of first Betti numbers over all the
finite index subgroups of $G$ is unbounded above. (a) Must $G$ have a finite index subgroup with a
surjective homomorphism to a non-abelian free group?

The answer is no [Oz26]. The free group on `α` is non-abelian exactly when `α` has two different
elements.
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000037"]
theorem kourovka_19_17a :
    ¬ ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G → UnboundedVirtualBetti G →
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∃ (α : Type) (f : H →* FreeGroup α), Nontrivial α ∧ Function.Surjective f := by
  sorry

/--
Suppose that $G$ is a finitely presented group such that the set of first Betti numbers over all the
finite index subgroups of $G$ is unbounded above. (b) Can $G$ even be soluble?

The answer is yes [Oz26]. This disproves a conjecture of Bridson and Kochloukova [BK15].
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000037"]
theorem kourovka_19_17b :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
      UnboundedVirtualBetti G := by
  sorry

/--
One group answers both parts [Oz26]: it is finitely presented and soluble of derived length at most
five, the first Betti numbers of its finite index subgroups are unbounded, and none of its
subgroups, of finite or infinite index, maps onto a non-abelian free group.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000037"]
theorem kourovka_19_17.variants.one_group :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Subgroup.derivedSeries G 5 = ⊥ ∧
      UnboundedVirtualBetti G ∧
      ∀ (H : Subgroup G) (α : Type), Nontrivial α →
        ∀ f : H →* FreeGroup α, ¬ Function.Surjective f := by
  sorry

end Kourovka.«19.17»
