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
# The Jones unknot conjecture

Jones asked whether the Jones polynomial detects the unknot: if a knot has Jones polynomial $1$,
must it be the unknot? Every knot is the closure of a braid, and two braids have isotopic closures
exactly when they are related by Markov moves. The Jones polynomial is computed from the Kauffman
bracket of the braid-closure diagram, normalized by the writhe so that the unknot has polynomial
$1$.

The conjecture has been checked for all knots with at most $24$ crossings. It remains open in
general.

*References:*
* V. F. R. Jones, *A polynomial invariant for knots via von Neumann algebras*,
  Bull. Amer. Math. Soc. **12** (1985), 103–111.
* L. H. Kauffman, *State models and the Jones polynomial*, Topology **26** (1987), 395–407,
  [pdf](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kauffmanjones.pdf).
* R. E. Tuzun and A. S. Sikora, *Verification of the Jones unknot conjecture up to $24$ crossings*,
  J. Knot Theory Ramifications **30** (2021),
  [arXiv:2003.06724](https://arxiv.org/abs/2003.06724).
* D. Korzun, E. Lanina, and A. Sleptsov, *Closed $4$-braids and the Jones unknot conjecture*,
  Ann. Inst. Henri Poincaré D **13** (2026), 711–746.
-/

@[expose] public section

open KnotTheory

namespace JonesUnknotConjecture

/--
**Jones unknot conjecture.**

If the closure of a braid is a knot and its Jones polynomial is $1$, then the closure is the
unknot.
-/
@[category research open, AMS 57]
theorem jones_unknot_conjecture :
    ∀ (n : ℕ) (w : BraidWord n),
      IsKnotBraid n w → jonesPoly n w = 1 → IsUnknotBraid n w := by
  sorry

end JonesUnknotConjecture
