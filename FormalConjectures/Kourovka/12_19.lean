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
# Conjecture 12.19

by R. I. Grigorchuk

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.19.
-/

@[expose] public section

namespace Kourovka.«12.19»

/--
Is it true that, for every $n\geqslant 2$ and every two epimorphisms $\varphi$ and $\psi$ of a
free group $F_{2n}$ of rank $2n$ onto $F_{n}\times F_{n}$, there exists an automorphism $\alpha$
of $F_{2n}$ such that $\alpha\varphi=\psi$?

Maps are written on the right in the Notebook, so $\alpha\varphi$ means "first $\alpha$, then
$\varphi$", that is `φ.comp α`.
-/
@[category research open, question, AMS 20]
theorem kourovka_12_19 :
    ∀ n : ℕ, 2 ≤ n →
      ∀ φ ψ : FreeGroup (Fin (2 * n)) →* FreeGroup (Fin n) × FreeGroup (Fin n),
        Function.Surjective φ → Function.Surjective ψ →
          ∃ α : FreeGroup (Fin (2 * n)) ≃* FreeGroup (Fin (2 * n)),
            φ.comp α.toMonoidHom = ψ := by
  sorry

end Kourovka.«12.19»
