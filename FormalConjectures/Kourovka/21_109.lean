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
# Problem 21.109

by G. Qian

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.109.

For an irreducible complex character $\chi$ of a finite group $G$, the codegree of $\chi$ is
$\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$ (see Problem 20.78). Let
$\operatorname{Cod}(G)$ be the set of irreducible character codegrees of $G$.
-/

@[expose] public section

namespace Kourovka.«21.109»

open CharacterCodegree

open CategoryTheory

/--
Conjecture: the derived length of a finite solvable group $G$ does not exceed
$|\operatorname{Cod}(G)| - 1$.

The Fitting height of $G$ is known to be at most
$\min\{|\operatorname{Cod}(G)| - 1, |\operatorname{Cod}(G)| / 2 + 1\}$
(G. Qian, Y. Zeng, J. Group Theory, to appear).
-/
@[category research open, AMS 20]
theorem kourovka_21_109 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G →
      Group.derivedLength G + 1 ≤ (Cod G).ncard := by
  sorry

/-- The derived series starts at $G$ itself. -/
@[category test, AMS 20]
theorem derivedSeries_zero_eq_top (G : Type*) [Group G] : Subgroup.derivedSeries G 0 = ⊤ :=
  Subgroup.derivedSeries_zero G

/-- The trivial representation has codegree $1$. -/
@[category test, AMS 20]
theorem codegree_trivRep (G : Type) [Group G] : codegree (trivRep G) = 1 := by
  have hker : (trivRep G).ρ.ker = ⊤ := by
    ext g
    simp [MonoidHom.mem_ker]
    rfl
  have hdim : Module.finrank ℂ (trivRep G) = 1 := Module.finrank_self ℂ
  simp [codegree, hker, hdim]

end Kourovka.«21.109»
