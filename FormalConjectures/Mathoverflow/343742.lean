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
# Irreducible representations of $S_n$ as eigenspaces of class sums

*Reference:* [mathoverflow/343742](https://mathoverflow.net/questions/343742)
asked by user [*Hjalmar Rosengren*](https://mathoverflow.net/users/10846/hjalmar-rosengren)

For a finite group $G$ and a conjugacy class $C$, the class sum $1_C = \sum_{g \in C} g$ acts on an
irreducible complex representation $V$ as the scalar $\lambda(C, V) = |C| \chi_V(C) / \dim V$.
The question asks which irreducible representations $V$ of the symmetric group are eigenspaces of
a class sum, i.e. admit a class $C$ with $\lambda(C, W) \ne \lambda(C, V)$ for all irreducible
$W \not\cong V$. The asker checked that all of them are for $n \le 8$.

Conventions:
* Irreducible complex representations are the simple objects of `FDRep ℂ (Equiv.Perm (Fin n))`.
* The class $C$ is given by a representative $g$; $\dim V > 0$ for simple $V$, so the division
  is not by zero.
-/

@[expose] public section

namespace Mathoverflow343742

open CategoryTheory

/-- The scalar `λ(C, V) = |C| χ_V(g) / dim V` by which the class sum of the conjugacy class `C`
of `g` acts on the representation `V` (when `V` is irreducible). -/
noncomputable def classSumScalar {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) : ℂ :=
  (Nat.card (ConjClasses.mk g).carrier : ℂ) * V.character g / (Module.finrank ℂ V : ℂ)

/-- The class of the identity acts on every representation by `1`. -/
@[category test, AMS 20]
theorem classSumScalar_one {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    (hV : Module.finrank ℂ V ≠ 0) : classSumScalar V 1 = 1 := by
  have hc : (ConjClasses.mk (1 : Equiv.Perm (Fin n))).carrier = {1} := by
    ext a
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
      Set.mem_singleton_iff]
  simp [classSumScalar, hc, FDRep.char_one, hV]

/--
Is every irreducible complex representation $V$ of $S_n$ an eigenspace of some class sum? That is,
is there a conjugacy class $C$ such that $\lambda(C, W) \ne \lambda(C, V)$ for every irreducible
$W$ not isomorphic to $V$?
-/
@[category research open, question, AMS 20]
theorem exists_classSum_separating :
    ∀ (n : ℕ) (V : FDRep ℂ (Equiv.Perm (Fin n))), Simple V →
      ∃ g : Equiv.Perm (Fin n), ∀ (W : FDRep ℂ (Equiv.Perm (Fin n))), Simple W →
        ¬ Nonempty (W ≅ V) → classSumScalar W g ≠ classSumScalar V g := by
  sorry

end Mathoverflow343742
