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
# Conjecture 17.107

by M. Sapir

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.107.

- [CD06] D. Calegari and N. M. Dunfield, *An ascending HNN extension of a free group inside
  $\mathrm{SL}(2,\mathbb{C})$*, Proc. Amer. Math. Soc., 134, no. 11 (2006), 3131–3136,
  [arXiv:math/0412136](https://arxiv.org/abs/math/0412136).
-/

@[expose] public section

namespace Kourovka.«17.107»

/--
Does $G=\mathrm{SL}_{2}(\mathbb{C})$ contain a 2-generated free subgroup that is conjugate in $G$
to a proper subgroup of itself?

The statement asks for a free subgroup of rank $2$. A free subgroup of rank $1$ with this
property exists: the matrix $u = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ has infinite order
and $d u d^{-1} = u^2$ for the diagonal matrix $d$ with entries $\sqrt{2}$ and $1/\sqrt{2}$, so
$d$ conjugates $\langle u \rangle$ to its proper subgroup $\langle u^2 \rangle$.

A 6-generated free subgroup with this property has been found [CD06].
-/
@[category research open, question, AMS 20]
theorem kourovka_17_107 :
    ∃ (F : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
      (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      Nonempty (F ≃* FreeGroup (Fin 2)) ∧ F.map (MulAut.conj g).toMonoidHom < F := by
  sorry

end Kourovka.«17.107»
