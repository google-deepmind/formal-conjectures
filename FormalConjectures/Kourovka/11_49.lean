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
# Problem 11.49

by L. A. Kurdachenko

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.49.
-/

@[expose] public section

namespace Kourovka.«11.49»

/--
Is every Artinian module over the integral group ring $\mathbb{Z}G$ countable if $G$ is a soluble
group of finite rank?

Here finite rank means finite special rank. The question includes, in particular, the case where
$G$ is a minimax group. We use left modules; inversion in $G$ identifies left and right modules
over the integral group ring.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_11_49 :
    ∀ (G : Type) [Group G], Group.IsSolvable G → HasFiniteSpecialRank G →
      ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M],
        IsArtinian (MonoidAlgebra ℤ G) M → Countable M := by
  sorry

/-- Every finite module is Artinian. -/
@[category test, AMS 16 20]
theorem isArtinian_of_finite (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] [Finite M] :
    IsArtinian R M := by
  infer_instance

end Kourovka.«11.49»
