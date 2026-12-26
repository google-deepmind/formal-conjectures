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
# Homogeneous compact spaces that map onto $\mathbb{N}^*$

*Reference:* [arxiv/2205.11204](https://arxiv.org/abs/2205.11204)
**Problems on $\beta\mathbb{N}$**
by *Klaas Pieter Hart, Jan van Mill*

The question number is that of version 5.

* [vD78] van Douwen, E. K., *Nonhomogeneity of products of preimages and $\pi$-weight*.
  Proc. Amer. Math. Soc. 69 (1978), no. 1, 183–192.
-/

@[expose] public section

open Filter

namespace Arxiv.«2205.11204»

/-- The hypotheses of `question_40` hold for $\mathbb{N}^*$ itself. -/
@[category test, AMS 54]
theorem question_40_hypotheses :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧
      ∃ f : X → {p : Ultrafilter ℕ // (p : Filter ℕ) ≤ cofinite}, Continuous f ∧ f.Surjective := by
  have h : IsClosed {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ cofinite} := by
    simp only [le_cofinite_iff_compl_singleton_mem, Ultrafilter.mem_coe, Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ ultrafilter_isClosed_basic {n}ᶜ
  exact ⟨_, inferInstance, inferInstance, isCompact_iff_compactSpace.1 h.isCompact, id,
    continuous_id, Function.surjective_id⟩

/--
Question 40. Let $X$ be a compact space that can be mapped onto $\mathbb{N}^*$. Is $X$
non-homogeneous?

Here $\mathbb{N}^*$ is the space of free ultrafilters on $\mathbb{N}$, and compact spaces are
Hausdorff. The answer is yes if the weight of $X$ is at most $\mathfrak{c}$ [vD78]. A positive
answer in general gives a negative answer to `Homogeneous.homogeneousSpace_exists_surjective`.
-/
@[category research open, question, AMS 54]
theorem question_40 :
    ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
      (∃ f : X → {p : Ultrafilter ℕ // (p : Filter ℕ) ≤ cofinite}, Continuous f ∧ f.Surjective) →
        ¬ HomogeneousSpace X := by
  sorry

end Arxiv.«2205.11204»
