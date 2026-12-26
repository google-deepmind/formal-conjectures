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
# Problem 10.35

by G. A. Noskov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.35.
-/

@[expose] public section

namespace Kourovka.«10.35»

/-- The field $\overline{\mathbb{Q}}$ of algebraic numbers, as a subfield of $\mathbb{C}$. -/
noncomputable abbrev AlgebraicNumbers : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/--
Is every finitely generated torsion-free subgroup of $\mathrm{GL}_n(\mathbb{C})$ residually in
the class of torsion-free subgroups of $\mathrm{GL}_n(\overline{\mathbb{Q}})$?

That is, for every nonidentity element $g$, is there a surjective homomorphism onto a
torsion-free subgroup of $\mathrm{GL}_n(\overline{\mathbb{Q}})$ under which the image of $g$
is not the identity?
-/
@[category research open, question, AMS 20]
theorem kourovka_10_35 :
    ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), G.FG → Monoid.IsTorsionFree G →
      ∀ g : G, g ≠ 1 →
        ∃ H : Subgroup (GL (Fin n) AlgebraicNumbers), Monoid.IsTorsionFree H ∧
          ∃ f : G →* H, Function.Surjective f ∧ f g ≠ 1 := by
  sorry

/-- The residual condition holds for every torsion-free subgroup of
$\mathrm{GL}_n(\overline{\mathbb{Q}})$ itself. -/
@[category test, AMS 20]
theorem residual_of_algebraic (n : ℕ) (H : Subgroup (GL (Fin n) AlgebraicNumbers))
    (hH : Monoid.IsTorsionFree H) :
    ∀ g : H, g ≠ 1 →
      ∃ K : Subgroup (GL (Fin n) AlgebraicNumbers), Monoid.IsTorsionFree K ∧
        ∃ f : H →* K, Function.Surjective f ∧ f g ≠ 1 := by
  intro g hg
  exact ⟨H, hH, MonoidHom.id H, Function.surjective_id, hg⟩

end Kourovka.«10.35»
