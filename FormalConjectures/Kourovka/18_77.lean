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
# Problem 18.77

by D. S. Passman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.77.
-/

@[expose] public section

namespace Kourovka.«18.77»

/-- The degree of a finite-dimensional complex representation, $\chi(1) = \dim V$. -/
noncomputable def degree {G : Type} [Group G] (V : FDRep ℂ G) : ℕ :=
  Module.finrank ℂ V

/-- $d$ is the largest degree of an irreducible complex representation of $G$. -/
def IsLargestIrreducibleDegree (G : Type) [Group G] (d : ℕ) : Prop :=
  (∃ V : FDRep ℂ G, Representation.IsIrreducible V.ρ ∧ degree V = d) ∧
    ∀ V : FDRep ℂ G, Representation.IsIrreducible V.ρ → degree V ≤ d

/--
Let $G$ be a finite $p$-group and let $p^e$ be the largest degree of an irreducible complex
representation of $G$. If $p > e$, is it necessarily true that
$\bigcap \ker \Theta = 1$, where the intersection runs over all irreducible complex
representations $\Theta$ of $G$ of degree $p^e$?

The kernel of a representation $\Theta$ is $\{g \in G \mid \Theta(g) = 1\}$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_77 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (p e : ℕ), p.Prime → IsPGroup p G →
      IsLargestIrreducibleDegree G (p ^ e) → e < p →
      ∀ g : G, (∀ V : FDRep ℂ G, Representation.IsIrreducible V.ρ →
        degree V = p ^ e → V.ρ g = 1) → g = 1 := by
  sorry

end Kourovka.«18.77»
