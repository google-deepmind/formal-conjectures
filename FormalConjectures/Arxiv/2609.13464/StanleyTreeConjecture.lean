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
# Stanley's tree isomorphism question

The chromatic symmetric function of a graph $G$ is the formal power series
$X_G = \sum_{\kappa} \prod_{v} x_{\kappa(v)}$, summed over the proper colorings
$\kappa : V \to \mathbb{N}$ of $G$. Richard Stanley asked whether every tree is determined up to
isomorphism by $X_T$. The coefficient of the monomial $\prod_{c} x_c^{m_c}$ in $X_G$ is the number
of proper colorings in which each color $c$ is used exactly $m_c$ times, and this is what is
formalized here.

The paper proves that a first-derivative invariant of $X_T$ separates a family of proper trees, and
gives an equivalent form of Stanley's question in terms of that invariant. The general question
stays open.

*Reference:* [arxiv/2609.13464](https://arxiv.org/abs/2609.13464)
**First-Derivative Chromatic Symmetric Reconstruction For Proper Trees**
by *Saad A. Awan*
-/

@[expose] public section

namespace Arxiv.«2609.13464»

open Finset

/--
The coefficient of the monomial $\prod_{c} x_c^{m_c}$ in the chromatic symmetric function of `G`:
the number of proper colorings of `G` with colors in $\mathbb{N}$ in which every color `c` is used
exactly $m_c$ times.
-/
noncomputable def chromaticSymmetricCoeff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ →₀ ℕ) : ℕ :=
  Nat.card {κ : V → ℕ // (∀ u v, G.Adj u v → κ u ≠ κ v) ∧
    ∀ c, (univ.filter fun v => κ v = c).card = m c}

/--
**Stanley's tree isomorphism question.** If two trees have the same chromatic symmetric function,
then they are isomorphic.
-/
@[category research open, question, AMS 5]
theorem stanley_tree_conjecture :
    ∀ {V W : Type} [Fintype V] [Fintype W]
      (T₁ : SimpleGraph V) (T₂ : SimpleGraph W),
      T₁.IsTree → T₂.IsTree →
      (∀ m : ℕ →₀ ℕ, chromaticSymmetricCoeff T₁ m = chromaticSymmetricCoeff T₂ m) →
      Nonempty (T₁ ≃g T₂) := by
  sorry

end Arxiv.«2609.13464»
