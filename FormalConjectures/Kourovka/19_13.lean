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
# Conjecture 19.13

by A. V. Borovik

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.13.
-/

@[expose] public section

namespace Kourovka.«19.13»

/--
The well-known Baer–Suzuki theorem states that if every two conjugates of an element $a$ of a
finite group $G$ generate a finite $p$-subgroup, then $a$ is contained in a normal $p$-subgroup.
Does such a theorem hold in the class of periodic groups for $p>2$? A counterexample is known for
$p=2$; see Archive 11.11a).

Two conjugates $a^x, a^y$ generate a conjugate of $\langle a, a^{yx^{-1}}\rangle$, so it is enough
to look at $\langle a, g^{-1}ag\rangle$. The normal $p$-subgroup is not required to be locally
finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_13 :
    ∀ (p : ℕ), p.Prime → 2 < p → ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ a : G,
      (∀ g : G, Finite (Subgroup.closure {a, g⁻¹ * a * g}) ∧
        IsPGroup p (Subgroup.closure {a, g⁻¹ * a * g})) →
          ∃ N : Subgroup G, N.Normal ∧ IsPGroup p N ∧ a ∈ N := by
  sorry

end Kourovka.«19.13»
