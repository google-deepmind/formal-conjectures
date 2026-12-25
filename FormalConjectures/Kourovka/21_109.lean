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

open CategoryTheory

/--
The codegree $\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$ of the character of a
finite-dimensional complex representation $V$ of $G$. Here $\ker \chi$ is the kernel of the
representation, and $\chi(1)$ is the dimension of $V$.
-/
noncomputable def codegree {G : Type} [Group G] (V : FDRep ℂ G) : ℕ :=
  V.ρ.ker.index / Module.finrank ℂ V

/--
The set $\operatorname{Cod}(G)$ of codegrees of the irreducible complex characters of $G$.
An irreducible character is the character of a simple object of `FDRep ℂ G`.
-/
noncomputable def Cod (G : Type) [Group G] : Set ℕ :=
  {n | ∃ V : FDRep ℂ G, Simple V ∧ codegree V = n}

/--
The derived length of $G$: the least $n$ such that the $n$-th term of the derived series of $G$
is trivial. For a group that is not solvable this is $0$, the default value of `sInf` on an
empty set of naturals.
-/
noncomputable def derivedLength (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | Subgroup.derivedSeries G n = ⊥}

/--
The trivial one-dimensional complex representation of $G$.
-/
noncomputable def trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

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
      derivedLength G + 1 ≤ (Cod G).ncard := by
  sorry

/-- The derived series starts at $G$ itself. -/
@[category test, AMS 20]
theorem derivedSeries_zero_eq_top (G : Type*) [Group G] : Subgroup.derivedSeries G 0 = ⊤ :=
  Subgroup.derivedSeries_zero G

/-- A trivial group has derived length $0$. -/
@[category test, AMS 20]
theorem derivedLength_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    derivedLength G = 0 := by
  have h : Subgroup.derivedSeries G 0 = ⊥ := by
    rw [Subgroup.derivedSeries_zero]
    exact Subsingleton.elim _ _
  exact Nat.le_zero.mp (Nat.sInf_le h)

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
