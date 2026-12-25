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
# Conjecture 15.57

by J. McKay, J.-P. Serre

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.57.
-/

@[expose] public section

namespace Kourovka.«15.57»

/--
Suppose that $H$ is a subgroup of $SL_{2}({\mathbb{Q}})$ that is dense in the Zariski topology and
has no nontrivial finite quotients. Is then $H=SL_{2}({\mathbb{Q}})$?

Density means that every polynomial with rational coefficients in the four matrix entries which
vanishes on $H$ also vanishes on $SL_2(\mathbb{Q})$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_57 :
    ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ),
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℚ,
        (∀ g ∈ H, MvPolynomial.eval (fun q ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) q.1 q.2) f = 0) →
          ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
            MvPolynomial.eval (fun q ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) q.1 q.2) f = 0) →
      (∀ N : Subgroup H, N.Normal → N.FiniteIndex → N = ⊤) →
        H = ⊤ := by
  sorry

end Kourovka.«15.57»
