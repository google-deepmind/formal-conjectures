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
# Conjecture 11.71

by P. M. Neumann, C. E. Praeger

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.71.

- [FPS24] M. Fusari, A. Previtali and P. Spiga, *Cliques in derangement graphs for innately
  transitive groups*, J. Group Theory, 27, no. 5 (2024), 929–965,
  [arXiv:2311.05575](https://arxiv.org/abs/2311.05575).
- [CGS26] M. Cazzola, L. Gogniat and P. Spiga, *Kronecker classes and cliques in derangement
  graphs*, J. Aust. Math. Soc., 121 (2026), 307–335,
  [arXiv:2502.01287](https://arxiv.org/abs/2502.01287).
- [FHS26] M. Fusari, S. Harper and P. Spiga, *Kronecker classes, normal coverings and chief
  factors of groups*, Bull. Aust. Math. Soc., 113, no. 1 (2026), 108–115,
  [arXiv:2410.02569](https://arxiv.org/abs/2410.02569).
-/

@[expose] public section

namespace Kourovka.«11.71»

/--
Let $A$ be a finite group with a normal subgroup $H$. A subgroup $U$ of $H$ is called an
$A$-covering subgroup of $H$ if $\bigcup_{a\in A}U^{a}=H$. Is there a function
$f\colon{\mathbb{N}}\rightarrow{\mathbb{N}}$ such that whenever $U<H<A$, where $A$ is a finite
group, $H$ is a normal subgroup of $A$ of index $n$, and $U$ is an $A$-covering subgroup of $H$,
the index $|H:U|\leqslant f(n)$?

The subgroup $H$ is normal in $A$ and contains $U$, so it contains every conjugate of $U$ by an
element of $A$. The covering condition therefore says that every element of $H$ has a conjugate
by an element of $A$ that lies in $U$.

The answer is "yes" if $U$ is a maximal subgroup of $H$, as the authors of the problem have
shown. The conjecture is proved in the case where $H$ acts innately transitively on the coset
space $[H:U]$ [FPS24]; for $n=3$ with $|H:U|\leqslant 10$ [CGS26]; and if $H=UL$ where $L$ is a
minimal $A$-invariant subgroup of $H$ [FHS26].
-/
@[category research open, question, AMS 20]
theorem kourovka_11_71 :
    ∃ f : ℕ → ℕ, ∀ (A : Type) (_ : Group A), Finite A →
      ∀ H U : Subgroup A, H.Normal → U < H → H < ⊤ →
        (∀ h ∈ H, ∃ a : A, a * h * a⁻¹ ∈ U) →
        U.relIndex H ≤ f H.index := by
  sorry

end Kourovka.«11.71»
