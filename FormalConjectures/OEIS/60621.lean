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
# Number of flips between the $d$-dimensional tilings of the unary zonotope $Z(D,d)$

Take $D$ labelled generators in cyclic order type. For $d \geq 1$ one realization is
$v_i=(1,t_i,\ldots,t_i^{d-1})$ with $t_1 < \cdots < t_D$. Each generator occurs once.
The map $x \mapsto \sum_i x_i v_i$ sends the unit cube onto $Z(D,d)$. A fine tiling is
a section made of $d$-faces of the cube. In dimension zero a section picks a labelled
cube vertex.

In Ziegler's inversion-set model [Zi93], the tiling assigns a sign to each $(d+1)$-subset.
On the facets of any $(d+2)$-subset, read in deletion order, the sign changes at most once.
A replacement of the two local tilings on a single $(d+1)$-face [La02] corresponds to
changing one sign while preserving this condition. Thus the undirected edges between
consistent inversion sets give the flip counts of [A060638]. The diagonal $D=d+3$ gives
[A060621], and its vertex counts form [A060602].

*References:*
- [A060621](https://oeis.org/A060621)
- [A060638](https://oeis.org/A060638)
- [A060602](https://oeis.org/A060602)
- [St04] R. Stephan, [*Prove or disprove. 100 conjectures from the OEIS*](
  https://arxiv.org/abs/math/0409509), §2.4, formula (69).
- [La02] M. Latapy, [*Integer partitions, tilings of $2D$-gons and lattices*](
  https://doi.org/10.1051/ita:2003004), RAIRO Theor. Inform. Appl. **36** (2002), 389–399.
  See also [the preprint](https://arxiv.org/abs/math/0008022), §3.
- [Zi93] G. M. Ziegler, [*Higher Bruhat orders and cyclic hyperplane arrangements*](
  https://doi.org/10.1016/0040-9383(93)90019-R), Topology **32** (1993), 259–279, Theorem 4.1.
- J. Rambau and V. Reiner, [*A survey of the higher Stasheff–Tamari orders*](
  https://www-users.cse.umn.edu/~reiner/Papers/HigherStasheffTamariSurvey.pdf), §8.2.
-/

@[expose] public section

namespace OeisA60621

/-- The $(d+1)$-subsets of the $D$ labels. Each subset is stored as an increasing list. -/
def supports (D d : ℕ) : Finset (List (Fin D)) :=
  ((List.finRange D).sublistsLen (d + 1)).toFinset

/-- For each $(d+2)$-subset, list its facets by deleting one label at a time in increasing
order. This reverses lexicographic order and preserves the number of sign changes. -/
def packets (D d : ℕ) : List (List (List (Fin D))) :=
  ((List.finRange D).sublistsLen (d + 2)).map fun K ↦ K.map fun i ↦ K.erase i

/-- A sign word is a run of positive signs followed by negative signs, or vice versa.
Either run may be empty. -/
def atMostOneChange (word : List Bool) : Bool :=
  (word.dropWhile id).all (!·) || (word.dropWhile (!·)).all id

/-- The inversion set $X$ picks the positive signs. It is consistent if the signs change
at most once along every packet of $Z(D,d)$. -/
def isConsistent {D : ℕ} (d : ℕ) (X : Finset (List (Fin D))) : Bool :=
  (packets D d).all fun packet ↦ atMostOneChange (packet.map fun I ↦ decide (I ∈ X))

/-- All labelled fine tilings of the cyclic unary zonotope $Z(D,d)$, represented by their
consistent inversion sets. A $d$-dimensional tiling requires $d \leq D$. -/
def tilings (D d : ℕ) : Finset (Finset (List (Fin D))) :=
  if d ≤ D then (supports D d).powerset.filter (isConsistent d ·) else ∅

@[category API, AMS 5 52]
theorem mem_tilings {D d : ℕ} {X : Finset (List (Fin D))} :
    X ∈ tilings D d ↔ d ≤ D ∧ X ⊆ supports D d ∧ isConsistent d X := by
  by_cases h : d ≤ D <;> simp [tilings, h]

/-- Number of undirected flips of $Z(D,d)$. Count a single-support change at the endpoint
whose inversion set contains that support. Deleting it leaves all other signs fixed, and the
new endpoint is a tiling precisely when it is still consistent. -/
def flipCount (D d : ℕ) : ℕ :=
  ∑ X ∈ tilings D d, (X.filter fun I ↦ isConsistent d (X.erase I)).card

/-- The number of flips between fine tilings in dimension $d$ and codimension three. -/
def a (d : ℕ) : ℕ := flipCount (d + 3) d

/-! ### Initial vertex and edge counts -/

@[category test, AMS 5 52]
theorem tilings_card_0 : (tilings 3 0).card = 8 := by decide +kernel

@[category test, AMS 5 52]
theorem tilings_card_1 : (tilings 4 1).card = 24 := by decide +kernel

@[category test, AMS 5 52]
theorem tilings_card_2 : (tilings 5 2).card = 62 := by decide +kernel

@[category test, AMS 5 52]
theorem a_0 : a 0 = 12 := by decide +kernel

@[category test, AMS 5 52]
theorem a_1 : a 1 = 36 := by decide +kernel

@[category test, AMS 5 52]
theorem a_2 : a 2 = 100 := by decide +kernel

/--
"Numbers so far satisfy a(n) = 2^n*(n^2+11n+24)/2." [A060621]

Stephan's conjecture [St04, (69)] gives $a(d)=(d^2+11d+24)2^{d-1}$. Multiplying by two
gives an identity of natural numbers for every $d$, including $d=0$.
-/
@[category research open, AMS 5 52]
theorem conjecture (d : ℕ) : 2 * a d = (d ^ 2 + 11 * d + 24) * 2 ^ d := by
  sorry

end OeisA60621
