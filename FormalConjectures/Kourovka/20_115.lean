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
# Conjecture 20.115

by T. Wilde

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.115.

- [Wi06] T. Wilde, *Orders of elements and zeros and heights of characters in a finite group*,
  [arXiv:math/0604337](https://arxiv.org/abs/math/0604337).
- [MNT26] G. Malle, G. Navarro and Pham Huu Tiep, *Zeros of characters and orders of elements in
  finite groups*, [arXiv:2605.04513](https://arxiv.org/abs/2605.04513).
-/

@[expose] public section

namespace Kourovka.«20.115»

open CategoryTheory

/--
Let $\chi$ be a complex irreducible character of a finite group $G$. If $\chi(x)\neq 0$ for some
$x\in G$, must the order $o(x)$ of $x$ divide $|G|/\chi(1)$?

The character $\chi$ is the character of a simple finite-dimensional complex representation $V$
of $G$, and $\chi(1)$ is the dimension of $V$. The degree $\chi(1)$ divides $|G|$, so $o(x)$
divides $|G|/\chi(1)$ exactly when $o(x)\chi(1)$ divides $|G|$.

The notebook adds: this is known to be true if $G$ is solvable, and it is known that
$(o(x)\chi(1))^{4}$ divides $|G|^{5}$ for arbitrary $G$.

This is the conjecture of [Wi06]. It is reduced to a statement on nearly simple groups in [MNT26].
-/
@[category research open, question, AMS 20]
theorem kourovka_20_115 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (V : FDRep ℂ G), Simple V →
      ∀ x : G, V.character x ≠ 0 → orderOf x * Module.finrank ℂ V ∣ Nat.card G := by
  sorry

end Kourovka.«20.115»
