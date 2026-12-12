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
# The Earth–Moon problem

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Earth%E2%80%93Moon_problem)
- [Ri59] Ringel, G., *Färbungsprobleme auf Flächen und Graphen*. Mathematische Monographien 2,
  VEB Deutscher Verlag der Wissenschaften, Berlin (1959).
- [Hu93] Hutchinson, J. P., *Coloring ordinary maps, maps of empires, and maps of the Moon*.
  Math. Mag. 66 (1993), 211-226.
- [Ge18] Gethner, E., *To the Moon and beyond*. In: Graph Theory: Favorite Conjectures and Open
  Problems II, Problem Books in Mathematics, Springer (2018), 115-133.
- [AG76] Alekseev, V. B. and Gončakov, V. S., *The thickness of an arbitrary complete graph*.
  Mat. Sb. (N.S.) 101 (1976), 212-230.
-/

@[expose] public section

open SimpleGraph

namespace EarthMoon

/-- A graph has *thickness at most `t`* if it is the union of `t` planar graphs on the same
vertex set. Graphs of thickness at most $2$ are the *biplanar* graphs. -/
def ThicknessLE {V : Type*} [Finite V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ H : Fin t → SimpleGraph V, (∀ i, (H i).IsPlanar) ∧ G = ⨆ i, H i

/-- The maximum chromatic number of a finite graph of thickness at most `t`. The set is bounded:
such a graph on $n$ vertices has fewer than $3tn$ edges, so it has a vertex of degree less than
$6t$, and it is $6t$-colourable. -/
noncomputable def maxChromaticNumber (t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ThicknessLE G t ∧ G.chromaticNumber = k}

/-- Sanity check: a planar graph has thickness at most $1$. -/
@[category test, AMS 5]
theorem thicknessLE_one_of_isPlanar {V : Type*} [Finite V] {G : SimpleGraph V} (h : G.IsPlanar) :
    ThicknessLE G 1 :=
  ⟨fun _ ↦ G, fun _ ↦ h, (iSup_const).symm⟩

def earth_moon.answer : ℕ := sorry

/--
**The Earth–Moon problem** [Ri59]. How many colours are needed to colour every biplanar graph?
That is, determine the maximum chromatic number of a graph of thickness at most $2$.

It is known that the answer is at least $9$ and at most $12$ [Hu93].
-/
@[category research open, question value, AMS 5]
theorem earth_moon : maxChromaticNumber 2 = earth_moon.answer := by
  sorry

/--
Sulanke (1974) found a biplanar graph that needs $9$ colours: the join of the complete graph
$K_6$ and the cycle $C_5$ [Hu93].
-/
@[category research solved, AMS 5]
theorem earth_moon.variants.lower_bound : 9 ≤ maxChromaticNumber 2 := by
  sorry

/--
A biplanar graph on $n \ge 3$ vertices has at most $6n - 12$ edges, so it has a vertex of degree
at most $11$. A graph on fewer vertices needs at most $2$ colours. Greedy colouring along a
degeneracy ordering then uses at most $12$ colours [Hu93].
-/
@[category research solved, AMS 5]
theorem earth_moon.variants.upper_bound : maxChromaticNumber 2 ≤ 12 := by
  sorry

/--
Gethner [Ge18] conjectured that the answer to the Earth–Moon problem is $11$.
-/
@[category research open, AMS 5]
theorem earth_moon.variants.gethner : maxChromaticNumber 2 = 11 := by
  sorry

/--
For thickness $t \geq 3$, the maximum chromatic number is at most $6t$ by the same degeneracy
argument. The complete graph on $6t - 2$ vertices has thickness $t$ [AG76], so the maximum is at
least $6t - 2$.
-/
@[category research solved, AMS 5]
theorem earth_moon.variants.thickness_ge_three (t : ℕ) (ht : 3 ≤ t) :
    6 * t - 2 ≤ maxChromaticNumber t ∧ maxChromaticNumber t ≤ 6 * t := by
  sorry

end EarthMoon
