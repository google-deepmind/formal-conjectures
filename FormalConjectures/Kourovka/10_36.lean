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
# Problem 10.36

by G. A. Noskov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.36.
-/

@[expose] public section

namespace Kourovka.«10.36»

/-- The trivial module $\mathbb{Z}$ of the integral group ring $\mathbb{Z}G$, on which every
group element acts as the identity. -/
noncomputable abbrev trivialModule (G : Type) [Group G] :
    ModuleCat (MonoidAlgebra ℤ G) :=
  Bialgebra.trivialModuleCat ℤ (MonoidAlgebra ℤ G)

/-- A group $G$ is of type $(FP)_m$ if the trivial module $\mathbb{Z}$ has a resolution
$$\cdots \to P_1 \to P_0 \to \mathbb{Z} \to 0$$
by projective $\mathbb{Z}G$-modules in which $P_i$ is finitely generated for every $i \le m$. -/
def IsTypeFP (G : Type) [Group G] (m : ℕ) : Prop :=
  ∃ (P : ℕ → ModuleCat.{0} (MonoidAlgebra ℤ G))
    (d : ∀ i, P (i + 1) →ₗ[MonoidAlgebra ℤ G] P i)
    (ε : P 0 →ₗ[MonoidAlgebra ℤ G] trivialModule G),
    (∀ i, Module.Projective (MonoidAlgebra ℤ G) (P i)) ∧
    (∀ i, i ≤ m → Module.Finite (MonoidAlgebra ℤ G) (P i)) ∧
    Function.Surjective ε ∧ Function.Exact (d 0) ε ∧
    ∀ i, Function.Exact (d (i + 1)) (d i)

/--
Is it true that, for every $r$ and $m$, the group
$\mathrm{SL}_n(\mathbb{Z}[x_1, \ldots, x_r])$ is of type $(FP)_m$ for all sufficiently large $n$?
-/
@[category research open, question, AMS 20]
theorem kourovka_10_36 :
    ∀ r m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsTypeFP (Matrix.SpecialLinearGroup (Fin n) (MvPolynomial (Fin r) ℤ)) m := by
  sorry

/-- A group of type $(FP)_m$ is of type $(FP)_j$ for every $j \le m$. -/
@[category test, AMS 20]
theorem IsTypeFP.mono {G : Type} [Group G] {j m : ℕ} (h : IsTypeFP G m) (hjm : j ≤ m) :
    IsTypeFP G j := by
  obtain ⟨P, d, ε, hp, hf, hs, he, hd⟩ := h
  exact ⟨P, d, ε, hp, fun i hi => hf i (hi.trans hjm), hs, he, hd⟩

end Kourovka.«10.36»
