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
# Mathoverflow 490927

Let $\Box_{\mathrm{dM}}$ be the De Morgan cube category (opposite to finitely generated free bounded
De Morgan algebras), represented via finite Cornish–Fowler duality by powers
$V_n = (\{0, 1\} \times \{0, 1\})^n$ with coordinatewise order-reversing involution
$\mathrm{rev}(p, q) = (\neg q, \neg p)$ and involution-preserving monotone maps. In the presheaf
topos $\widehat{\Box}_{\mathrm{dM}} = [\Box_{\mathrm{dM}}^{\mathrm{op}}, \mathbf{Set}]$ of De Morgan
cubical sets, is the presheaf exponential $Y^X$ of two finitely presentable (compact) objects $X, Y$
always finitely presentable, and are equalizers of representables finitely presentable?

Both assertions are false: two explicit morphisms $f, g : \langle 2 \rangle \to \langle 2 \rangle$
cutting out a $5$-element De Morgan pentagon have a non-compact equalizer in
$\widehat{\Box}_{\mathrm{dM}}$, and gluing the boundary of
$y\langle 2 \rangle \times y\langle 1 \rangle$ into $y\langle 4 \rangle$ along $(\mathrm{id}, f)$
and $(\mathrm{id}, g)$ yields a compact $Y$ whose exponential $Y^X$ by the compact cubical circle
$X$ is not compact.

*Reference:* [mathoverflow/490927](https://mathoverflow.net/questions/490927) asked by
[*Trebor*](https://mathoverflow.net/users/136535/trebor)
-/

@[expose] public section

namespace Mathoverflow490927

open CategoryTheory CategoryTheory.Limits

/-- Objects of the De Morgan cube category, indexed by dimension. -/
structure Cube where
  /-- The dimension of a De Morgan cube. -/
  dim : ℕ

/-- Dual vertices of the `a.dim`-dimensional De Morgan cube. -/
abbrev Vertices (a : Cube) := Fin a.dim → Bool × Bool

/-- The order-reversing De Morgan involution `(p, q) ↦ (!q, !p)` applied coordinatewise. -/
def reverse (a : Cube) (x : Vertices a) : Vertices a :=
  fun i => (!(x i).2, !(x i).1)

/-- Morphisms of De Morgan cubes: monotone maps commuting with `reverse`. -/
structure CubeMap (a b : Cube) where
  /-- Underlying monotone map on dual vertices. -/
  map : Vertices a →o Vertices b
  /-- Equivariance with respect to the De Morgan involution `reverse`. -/
  respects : ∀ x, map (reverse a x) = reverse b (map x)

instance : SmallCategory Cube where
  Hom a b := CubeMap a b
  id a := ⟨OrderHom.id, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map, fun x => by
    change g.map (f.map _) = _
    rw [f.respects, g.respects]; rfl⟩
  id_comp := by rintro a b ⟨_, _⟩; rfl
  comp_id := by rintro a b ⟨_, _⟩; rfl
  assoc := by rintro a b c d ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; rfl

/-- The presheaf category of De Morgan cubical sets. -/
abbrev CubicalSet := Cubeᵒᵖ ⥤ Type

set_option linter.style.formal_proof_palomar false in
/--
Finitely presentable (compact) De Morgan cubical sets are not closed under presheaf exponentiation
`((ihom X).obj Y)`, disproving the De Morgan cubical-set conjecture of
[mathoverflow/490927](https://mathoverflow.net/questions/490927).
-/
@[category research solved, AMS 6 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-490927/blob/ceb6fe71be13c74b85e48c499b1d531d288a54dc/Mathoverflow490927.lean#L3201"]
theorem mathoverflow_490927 :
    ¬ (∀ X Y : CubicalSet, IsFinitelyPresentable.{0} X →
      IsFinitelyPresentable.{0} Y → IsFinitelyPresentable.{0} ((ihom X).obj Y)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
There exist parallel morphisms `f, g : c ⟶ d` in the De Morgan cube category whose representable
equalizer in `CubicalSet` is not finitely presentable (refuting the equalizer claim of
[mathoverflow/490927](https://mathoverflow.net/questions/490927) and showing the De Morgan
cubical-set presheaf topos is not coherent).
-/
@[category research solved, AMS 6 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-490927/blob/ceb6fe71be13c74b85e48c499b1d531d288a54dc/Mathoverflow490927.lean#L2740"]
theorem mathoverflow_490927.variants.non_compact_equalizer :
    ∃ (c d : Cube) (f g : c ⟶ d),
      ¬ IsFinitelyPresentable.{0} (equalizer (yoneda.map f) (yoneda.map g)) := by
  sorry

end Mathoverflow490927
