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

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace CharacterCodegree

/-!
# Codegrees of irreducible complex characters

For an irreducible complex character $\chi$ of a finite group $G$, the codegree of $\chi$ is
$\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$. $\operatorname{Cod}(G)$ is the set of
irreducible character codegrees of $G$.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 20.78, 21.108 and 21.109.
-/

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
The trivial one-dimensional complex representation of $G$.
-/
noncomputable def trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

end CharacterCodegree
