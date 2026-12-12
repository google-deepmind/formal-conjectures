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
# Negami's planar cover conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Planar_cover)
- [Ne86] Negami, S., *Enumeration of projective-planar embeddings of graphs*. Discrete Math. 62
  (1986), 299-306.
- [Ne88] Negami, S., *The spherical genus and virtually planar graphs*. Discrete Math. 70
  (1988), 159-168.
- [Hl10] Hliněný, P., *20 years of Negami's planar cover conjecture*. Graphs Combin. 26 (2010),
  525-536.
-/

@[expose] public section

open SimpleGraph

namespace NegamiConjecture

/-- A graph `G` has a *planar cover* if some finite planar graph `H` has a covering map onto
`G`. -/
def HasPlanarCover {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G), f.IsCovering ∧ H.IsPlanar

/--
**Negami's conjecture.** A finite connected graph has a finite planar cover if and only if it
embeds in the projective plane [Ne88], [Hl10, Conjecture 4].

The converse direction is known (`negami_conjecture.variants.converse`). This theorem states the
open direction.
-/
@[category research open, AMS 5]
theorem negami_conjecture :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → HasPlanarCover G →
      G.IsProjectivePlanar := by
  sorry

/--
Every graph that embeds in the projective plane has a finite planar cover: its orientable double
cover [Hl10, p. 1].
-/
@[category research solved, AMS 5]
theorem negami_conjecture.variants.converse :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsProjectivePlanar → HasPlanarCover G := by
  sorry

/--
Negami [Ne86] proved the conjecture for planar covers of ply two: if a finite connected graph has
a planar cover in which every vertex has exactly two preimages, then it embeds in the projective
plane [Hl10, Theorem 2].
-/
@[category research solved, AMS 5]
theorem negami_conjecture.variants.ply_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      (∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : H →g G), f.IsCovering ∧
        (∀ v, Nat.card {w // f w = v} = 2) ∧ H.IsPlanar) →
      G.IsProjectivePlanar := by
  sorry

/-- The complete multipartite graph $K_{1,2,2,2}$ on seven vertices, with parts $\{0\}$,
$\{1, 2\}$, $\{3, 4\}$ and $\{5, 6\}$. -/
def K1222 : SimpleGraph (Fin 7) :=
  (⊤ : SimpleGraph (Fin 4)).comap ![0, 1, 1, 2, 2, 3, 3]

/--
The conjecture holds if and only if $K_{1,2,2,2}$ has no finite planar cover [Hl10, pp. 6-9].
The graph $K_{1,2,2,2}$ is connected and does not embed in the projective plane, so it would be
the smallest counterexample.
-/
@[category research solved, AMS 5]
theorem negami_conjecture.variants.iff_K1222 :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → HasPlanarCover G →
      G.IsProjectivePlanar) ↔ ¬ HasPlanarCover K1222 := by
  sorry

/--
Does $K_{1,2,2,2}$ have no finite planar cover? By `negami_conjecture.variants.iff_K1222`, this is
equivalent to Negami's conjecture.
-/
@[category research open, AMS 5]
theorem negami_conjecture.variants.K1222 : ¬ HasPlanarCover K1222 := by
  sorry

end NegamiConjecture
