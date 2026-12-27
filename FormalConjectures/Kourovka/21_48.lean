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
# Non-Abelian Free Subgroups from Homogeneous Quasimorphisms

A function $f : G \to \mathbb{R}$ on a group $G$ is a quasimorphism if
$\sup_{g,h \in G} |f(g) + f(h) - f(gh)| < \infty$, and is homogeneous if
$f(g^n) = n f(g)$ for all $g \in G$ and $n \in \mathbb{Z}$.
If $G$ admits an unbounded homogeneous quasimorphism $f : G \to \mathbb{R}$
that is not a group homomorphism, must $G$ contain a subgroup isomorphic
to the free group $F_2$ of rank $2$?

*References:*
- [Kourovka Notebook, Issue 21 (2026), Problem 21.48 (F. Fournier-Facio)](https://kourovkanotebookorg.wordpress.com/)
- [Wikipedia: Quasimorphism](https://en.wikipedia.org/wiki/Quasimorphism)
-/

@[expose] public section

namespace Kourovka.«21_48»

open Real
open FreeGroup

/-- A function $f : G \to \mathbb{R}$ is a quasimorphism if it is additive up to bounded error. -/
def IsQuasimorphism {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  ∃ D : ℝ, ∀ g h : G, |f (g * h) - f g - f h| ≤ D

/-- A function $f : G \to \mathbb{R}$ is homogeneous if it restricts to a homomorphism
on every cyclic subgroup. -/
def IsHomogeneous {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  ∀ (g : G) (n : ℤ), f (g ^ n) = (n : ℝ) * f g

/-- A function $f : G \to \mathbb{R}$ is unbounded if its image is not a bounded set. -/
def IsUnbounded {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  ∀ C : ℝ, ∃ g : G, C < |f g|

/-- A function $f : G \to \mathbb{R}$ is a group homomorphism if it is additive. -/
def IsGroupHomomorphism {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  ∀ g h : G, f (g * h) = f g + f h

/-- Let $G$ be a group admitting an unbounded homogeneous quasimorphism $f : G \to \mathbb{R}$
that is not a group homomorphism. Must $G$ contain a subgroup isomorphic to the free group
$F_2$ of rank $2$? The answer is no: there is a counterexample, recorded in
[Nilradical's counterexample and verification record](https://nilradical.ai/results/kourovka-21-48/). -/
@[category research solved, question, AMS 20]
theorem kourovka_21_48 : ¬ (
  ∀ (G : Type*) [Group G],
  (∃ (f : G → ℝ), IsQuasimorphism f ∧ IsHomogeneous f ∧ IsUnbounded f ∧ ¬ IsGroupHomomorphism f) →
  ∃ (H : Subgroup G), Nonempty (H ≃* FreeGroup (Fin 2))) := by
  sorry

/-- The zero function is a quasimorphism. -/
@[category test, AMS 20]
theorem zero_is_quasimorphism {G : Type*} [Group G] :
  IsQuasimorphism (fun _ : G => (0 : ℝ)) := by
  use 0
  intro g h
  simp

/-- The zero function is homogeneous. -/
@[category test, AMS 20]
theorem zero_is_homogeneous {G : Type*} [Group G] :
  IsHomogeneous (fun _ : G => (0 : ℝ)) := by
  intro g n
  simp

end Kourovka.«21_48»
