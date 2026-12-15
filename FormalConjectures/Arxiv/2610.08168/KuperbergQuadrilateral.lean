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
# Kuperberg's quadrilateral conjecture and the chord conjecture

Kuperberg conjectured in 1983 that every convex body $K$ in the plane is contained in a
quadrilateral of area at most $3 / \sqrt{5} \cdot |K|$. The extremal bodies are the affine-regular
pentagons. The best known upper bound for the constant is the explicit
$(1 - 2.6 \cdot 10^{-7}) \sqrt{2}$ of Fodor and Grundbacher.

The paper proposes a stronger statement of a polygonal nature, the *chord conjecture*: every
convex polygon $P$ is contained in a quadrilateral of area at most $3 / \sqrt{5} \cdot |P|$ whose
sides are parallel to sides or diagonals of $P$. For pentagons it is a theorem of Hong, Ismailescu,
Kwak and Park. By Proposition 2.3 the chord conjecture implies Kuperberg's area bound. The argument
does not yield the equality characterization of the extremal bodies, so the declarations below are
the inequality parts of Conjectures 1.1 and 2.2 only.

In both statements a quadrilateral may be degenerate, so a triangle is allowed.

*Reference:* [arxiv/2610.08168](https://arxiv.org/abs/2610.08168)
**A note on Kuperberg's quadrilateral conjecture**
by *Viktor Vígh*
-/

@[expose] public section

namespace Arxiv.«2610.08168»

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/--
**Kuperberg's quadrilateral conjecture** (the inequality part of Conjecture 1.1): every convex
body $K$ in the plane is contained in a quadrilateral of area at most $3 / \sqrt{5} \cdot |K|$.
-/
@[category research open, AMS 52]
theorem kuperberg_quadrilateral (K : Set Plane) (hK : Convex ℝ K) (hc : IsCompact K)
    (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → Plane, K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (3 / √5) * volume K := by
  sorry

/--
**Explicit upper bound for Kuperberg's quadrilateral conjecture**: every convex body $K$ in the
plane is contained in a quadrilateral of area at most $\frac{141}{100} \cdot |K|$, improving the
bound $(1 - 2.6 \cdot 10^{-7}) \sqrt{2}$ of Fodor and Grundbacher.
-/
@[category research solved, AMS 52,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000045&version=1"]
theorem kuperberg_quadrilateral.variants.upper_bound (K : Set Plane) (hK : Convex ℝ K)
    (hc : IsCompact K) (hi : (interior K).Nonempty) :
    ∃ q : Fin 4 → Plane, K ⊆ convexHull ℝ (Set.range q) ∧
      volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (141 / 100) * volume K := by
  sorry

/--
**The chord conjecture** (the inequality part of Conjecture 2.2): a convex polygon $P$, given by its
set $S$ of vertices in convex position, is contained in a quadrilateral $Q$ of area at most
$3 / \sqrt{5} \cdot |P|$ whose sides are parallel to sides or diagonals of $P$. Here $Q$ is an
intersection of four half-planes $\{x \mid \langle n_i, x\rangle \le b_i\}$, and each side direction
is orthogonal to the normal $n_i$.
-/
@[category research open, AMS 52]
theorem chord_conjecture (S : Finset Plane) (hS : 3 ≤ S.card)
    (hconv : ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set Plane)) :
    ∃ (n : Fin 4 → Plane) (b : Fin 4 → ℝ),
      (∀ i, n i ≠ 0 ∧ ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ (n i) (p - r) = 0) ∧
      convexHull ℝ (↑S : Set Plane) ⊆ {x | ∀ i, inner ℝ (n i) x ≤ b i} ∧
      volume {x : Plane | ∀ i, inner ℝ (n i) x ≤ b i} ≤
        ENNReal.ofReal (3 / √5) * volume (convexHull ℝ (↑S : Set Plane)) := by
  sorry

end Arxiv.«2610.08168»
