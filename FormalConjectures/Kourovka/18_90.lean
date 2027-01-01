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
# Conjecture 18.90

by S. Sidki

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.90.
-/

@[expose] public section

namespace Kourovka.«18.90»

/-- The relators of the group $Y(m,n)$ with generators $a_1,\dots,a_m$: the elements $a_k^n$ and
$(a_k^ia_l^i)^2$ for $k<l$ and $1\leqslant i\leqslant\frac{n}{2}$. -/
def relators (m n : ℕ) : Set (FreeGroup (Fin m)) :=
  {r | (∃ k, r = FreeGroup.of k ^ n) ∨
    ∃ k l i, k < l ∧ 1 ≤ i ∧ 2 * i ≤ n ∧ r = (FreeGroup.of k ^ i * FreeGroup.of l ^ i) ^ 2}

/--
Prove that the group $Y(m,n)=\langle a_{1},a_{2},\dots,a_{m}\mid a_{k}^{n}=1\text{ }(1\leqslant
k\leqslant m)\text{, }(a_{k}^{i}a_{l}^{i})^{2}=e\text{ }(1\leqslant k<l\leqslant m\text{,
}1\leqslant i\leqslant\frac{n}{2})\rangle$ is finite for every pair $(m,n)$.

Here $n\geqslant 1$; for $n=0$ the presentation gives the free group of rank $m$.
-/
@[category research open, AMS 20]
theorem kourovka_18_90 :
    ∀ m n : ℕ, 0 < n → Finite (PresentedGroup (relators m n)) := by
  sorry

end Kourovka.«18.90»
