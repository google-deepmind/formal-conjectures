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
# Problem 17.85

by R. Mikhailov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.85.
-/

@[expose] public section

namespace Kourovka.«17.85»

/-- The integral homology group $H_n(G, \mathbb{Z})$. -/
noncomputable abbrev integralHomology (G : Type) [Group G] (n : ℕ) :=
  groupHomology (Rep.trivial ℤ G ℤ) n

/--
Let $V$ be a variety of groups such that any free group in $V$ has torsion-free integral homology
groups in all dimensions. Is it true that $V$ is abelian?

Free metabelian groups may have $2$-torsion in the second homology groups, and free nilpotent
groups of class $2$ may have $3$-torsion in the fourth homology groups.

The answer is no, under the literal wording, which does not restrict to proper varieties. The
variety of all groups is a counterexample: it is a variety, its free groups are the ordinary free
groups, and a free group has a wedge of circles as classifying space, so its integral homology is
torsion-free in degrees $0$ and $1$ and vanishes above degree $1$
([K. S. Brown, *Lectures on the cohomology of groups*](https://pi.math.cornell.edu/~kbrown/papers/cohomology_hangzhou.pdf)).
The variety of all groups contains nonabelian groups, for example the free group on two
generators.
-/
@[category research solved, question, AMS 20]
theorem kourovka_17_85 :
    ¬ ∀ V : GroupClass, IsVariety V →
      (∀ (H : Type) (_ : Group H), IsFreeInVariety V H →
        ∀ (n : ℕ) (x : integralHomology H n), IsOfFinAddOrder x → x = 0) →
      ∀ (G : Type) (_ : Group G), V G → ∀ x y : G, x * y = y * x := by
  sorry

/-- The class of all groups is a variety. -/
@[category test, AMS 20]
theorem isVariety_all : IsVariety (fun _ _ => True) := by
  exact ⟨∅, fun _ _ => by simp⟩

end Kourovka.«17.85»
