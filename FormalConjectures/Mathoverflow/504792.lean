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
# Mathoverflow 504792

Is there a chordal graph whose toughness is exactly $\frac{3}{2}$ and which is non-Hamiltonian?

Kratsch asked whether every $\frac{3}{2}$-tough chordal graph is Hamiltonian. Bauer, Broersma and
Veldman constructed non-Hamiltonian chordal graphs that are $(\frac{7}{4} - \varepsilon)$-tough,
but those graphs cannot have toughness exactly $\frac{3}{2}$.

*References:*
- [mathoverflow/504792](https://mathoverflow.net/questions/504792)
- [BBV00] Bauer, D. and Broersma, H. J. and Veldman, H. J., *Not every $2$-tough graph is
  Hamiltonian*, Discrete Appl. Math. 99 (2000), 317–321.
-/

@[expose] public section

open SimpleGraph

namespace Mathoverflow504792

/--
Is there a finite chordal graph whose toughness is exactly $\frac{3}{2}$ and which is not
Hamiltonian?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_504792 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.IsChordal ∧ Mathoverflow210811.HasToughness G (3 / 2) ∧ ¬ G.IsHamiltonian := by
  sorry

end Mathoverflow504792
