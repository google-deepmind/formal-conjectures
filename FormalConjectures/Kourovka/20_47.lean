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
# Problem 20.47

by A. Le Boudec and N. Matte Bon

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.47.
-/

@[expose] public section

namespace Kourovka.«20.47»

open MeasureTheory

/--
A compact $G$-space $X$ is *strongly proximal* if for every regular Borel probability measure
$\mu$ on $X$, the weak-$*$ closure of the orbit $G \cdot \mu$ contains a Dirac measure.
-/
def IsStronglyProximal (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] : Prop :=
  ∀ μ : ProbabilityMeasure X, ∃ x : X,
    diracProba x ∈ closure (Set.range fun g : G => μ.map (fun y => g • y))

/--
An action of $G$ on $X$ is *topologically free* if the set of points with trivial stabilizer is
dense in $X$.
-/
def IsTopologicallyFree (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  Dense {x : X | MulAction.stabilizer G x = ⊥}

/--
An action of $G$ on $X$ is *faithful* if only the identity acts as the identity map.
-/
def IsFaithfulAction (G : Type*) [Group G] (X : Type*) [MulAction G X] : Prop :=
  ∀ g : G, (∀ x : X, g • x = x) → g = 1

/--
Let $G = F_n$ be a finitely generated free group and let $X$ be a compact $G$-space on which the
$G$-action is faithful, minimal, and strongly proximal. Does it follow that the action is
topologically free?

The answer is negative. The [pinned Lean
theorem](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem2047/K2047/Theorem.lean)
gives a faithful, minimal rank-seven free group action on a Cantor space that is strongly proximal
but not topologically free. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20 37 54]
theorem kourovka_20_47 :
    ¬ (∀ (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [MeasurableSpace X] [BorelSpace X] [MulAction (FreeGroup (Fin n)) X]
        [ContinuousConstSMul (FreeGroup (Fin n)) X],
        IsFaithfulAction (FreeGroup (Fin n)) X →
        MulAction.IsMinimal (FreeGroup (Fin n)) X →
        IsStronglyProximal (FreeGroup (Fin n)) X →
        IsTopologicallyFree (FreeGroup (Fin n)) X) := by
  sorry

/-- A transitive action on a nonempty space is minimal. -/
@[category test, AMS 37]
theorem isMinimal_of_transitive (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [MulAction.IsPretransitive G X] [Nonempty X] : MulAction.IsMinimal G X :=
  ⟨fun x => by rw [MulAction.orbit_eq_univ G x]; exact dense_univ⟩

/-- If every point has trivial stabilizer, the action is topologically free. -/
@[category test, AMS 37]
theorem isTopologicallyFree_of_forall_stabilizer_eq_bot (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] (h : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    IsTopologicallyFree G X := by
  have : {x : X | MulAction.stabilizer G x = ⊥} = Set.univ := Set.eq_univ_of_forall h
  rw [IsTopologicallyFree, this]
  exact dense_univ

end Kourovka.«20.47»
