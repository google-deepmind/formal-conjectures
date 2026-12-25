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
# Problem 21.3

by M. Anagnostopoulou-Merkouri and T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.3.

Let $G = A_n$ or $S_n$, and let $H$ and $K$ be soluble subgroups of $G$. Part (a), asking whether
for all sufficiently large $n$ there is $x \in G$ with $H \cap K^x = 1$, has been answered
affirmatively. Part (b) asks whether this holds for every $n \geqslant 21$. The conclusion fails
for $G = S_{20}$ and $H = K = (S_4 \wr S_4) \times S_4$.
-/

@[expose] public section

namespace Kourovka.«21.3»

/--
Let $G = A_n$ or $S_n$ and let $H, K$ be soluble subgroups of $G$. Does there exist $x \in G$
such that $H \cap K^x = 1$, for every $n \geqslant 21$?

This is part (b). Part (a), the same assertion for all sufficiently large $n$, is recorded as
solved in the notebook.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_3b :
    ∀ n : ℕ, 21 ≤ n →
      (∀ H K : Subgroup (Equiv.Perm (Fin n)),
        Group.IsSolvable H → Group.IsSolvable K →
          ∃ x : Equiv.Perm (Fin n), H ⊓ K.map (MulAut.conj x).toMonoidHom = ⊥) ∧
      (∀ H K : Subgroup (alternatingGroup (Fin n)),
        Group.IsSolvable H → Group.IsSolvable K →
          ∃ x : alternatingGroup (Fin n),
            H ⊓ K.map (MulAut.conj x).toMonoidHom = ⊥) := by
  sorry

/-- The trivial subgroup is soluble. -/
@[category test, AMS 20]
theorem bot_isSolvable {G : Type*} [Group G] : Group.IsSolvable (⊥ : Subgroup G) := by
  infer_instance

/-- The trivial subgroup meets every conjugate of every subgroup trivially. -/
@[category test, AMS 20]
theorem bot_inf_conj_eq_bot {G : Type*} [Group G] (K : Subgroup G) (x : G) :
    (⊥ : Subgroup G) ⊓ K.map (MulAut.conj x).toMonoidHom = ⊥ := by
  simp

/-- Every conjugate of the trivial subgroup is trivial, so the intersection condition holds
for $H = K = 1$. -/
@[category test, AMS 20]
theorem conj_bot_eq_bot {G : Type*} [Group G] (x : G) :
    (⊥ : Subgroup G).map (MulAut.conj x).toMonoidHom = ⊥ := by
  simp

end Kourovka.«21.3»
