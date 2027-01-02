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
# Problem 21.103

by V. V. Uspenskii (communicated by D. Peng)

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.103.
-/

@[expose] public section

namespace Kourovka.«21.103»

/--
A Hausdorff topological group $(G, t)$ is *minimal* if it does not admit a strictly coarser
Hausdorff group topology. (In Mathlib's order on `TopologicalSpace`, `t ≤ t'` means `t'` is
coarser than `t`.)
-/
def IsMinimalTopGroup (G : Type*) [Group G] (t : TopologicalSpace G) : Prop :=
  @T2Space G t ∧ @IsTopologicalGroup G t _ ∧
    ∀ t' : TopologicalSpace G, @T2Space G t' → @IsTopologicalGroup G t' _ → t ≤ t' → t' = t

/--
The two-sided uniform structure on a topological group $G$, defined as the supremum (coarsest
refinement, i.e., `⊓` in Mathlib's `UniformSpace` lattice) of its left and right uniformities.
-/
@[instance_reducible]
def twoSidedUniformSpace (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace G :=
  IsTopologicalGroup.leftUniformSpace G ⊓ IsTopologicalGroup.rightUniformSpace G

/--
A topological group $G$ is *Raikov complete* if its two-sided uniform structure is complete.
-/
def IsRaikovComplete (G : Type*) [Group G] (t : TopologicalSpace G)
    [ht : @IsTopologicalGroup G t _] : Prop :=
  @CompleteSpace G (@twoSidedUniformSpace G _ t ht)

/--
Is it true that an arbitrary Cartesian product of Raikov complete minimal Hausdorff topological
groups remains minimal?

The answer is negative. The [published
counterexample](https://nilradical.ai/results/kourovka-21-103/) gives a countable family of locally
compact Raikov-complete minimal Hausdorff groups whose product admits a strictly coarser Hausdorff
group topology. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20 22]
theorem kourovka_21_103 :
    ¬ (∀ (ι : Type) (G : ι → Type) (_ : ∀ i, Group (G i)) (t : ∀ i, TopologicalSpace (G i)),
        (∀ i, ∃ (_ : @IsTopologicalGroup (G i) (t i) _),
          IsMinimalTopGroup (G i) (t i) ∧ IsRaikovComplete (G i) (t i)) →
        IsMinimalTopGroup (∀ i, G i) (@Pi.topologicalSpace ι G t)) := by
  sorry

/-- Every compact Hausdorff topological group is minimal. -/
@[category test, AMS 20 22]
theorem isMinimalTopGroup_of_compact (G : Type*) [Group G] [t : TopologicalSpace G]
    [T2Space G] [IsTopologicalGroup G] [CompactSpace G] :
    IsMinimalTopGroup G t := by
  refine ⟨inferInstance, inferInstance, fun t' ht' _ hle => ?_⟩
  have hcont : @Continuous G G t t' id := continuous_id_iff_le.mpr hle
  have hclosed : @IsClosedMap G G t t' id := @Continuous.isClosedMap G G t t' _ ht' id hcont
  apply le_antisymm _ hle
  intro s hs
  have hsc : @IsClosed G t sᶜ := (@isClosed_compl_iff G t s).mpr hs
  have hsc' : @IsClosed G t' sᶜ := by simpa using hclosed sᶜ hsc
  exact (@isClosed_compl_iff G t' s).mp hsc'

end Kourovka.«21.103»
