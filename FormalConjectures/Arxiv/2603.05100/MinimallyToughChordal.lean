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
public import FormalConjectures.Mathoverflow.«210811»

/-!
# Minimally tough chordal graphs

A graph is minimally $t$-tough if its toughness is $t$ and deleting any edge lowers the
toughness. Dallard et al. conjectured that no non-complete chordal graph is minimally $t$-tough for
any $t > 1/2$ ([arXiv:2210.00383](https://arxiv.org/abs/2210.00383), Conjecture 1.2). Katona and
Varga proved the range $1/2 < t \le 1$, and Scott Brown proved the remaining case $t > 1$
([PALOMAR-2026-12-24-000199](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000199)),
formalized here. The paper below studies the larger class of weakly chordal graphs.

*Reference:* [arxiv/2603.05100](https://arxiv.org/abs/2603.05100)
**Minimal toughness in subclasses of weakly chordal graphs**
by *J. Pascal Gollin, Martin Milanič and Laura Ogrin*
-/

@[expose] public section

namespace Arxiv.«2603.05100»

open SimpleGraph Mathoverflow210811

/-- No finite non-complete chordal graph is minimally $t$-tough for any $t > 1$.
`IsMinimallyTough` already excludes complete graphs.

Proved and formalized in Lean 4 by Scott Brown
([PALOMAR-2026-12-24-000199](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000199)). -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000199"]
theorem no_minimally_tough_chordal_above_one :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsChordal →
      ∀ t : ℝ, 1 < t → ¬ IsMinimallyTough G t := by
  sorry

end Arxiv.«2603.05100»
