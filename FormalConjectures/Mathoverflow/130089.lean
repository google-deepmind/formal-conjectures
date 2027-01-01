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
# Mathoverflow 130089: Orders of $p$-power index in number fields

Let $K$ be a number field of degree $n$ with ring of integers $R$. An order in $K$ is a
subring of $R$ that is a $\mathbb{Z}$-module of rank $n$, equivalently a subring of finite
index in $R$. Let $p$ be a prime that is unramified in $K$. The question asks whether, for
every natural number $r$, the number of orders in $R$ of index $p^r$ is at most the number of
subrings of $\mathbb{Z}^n$ of index $p^r$.

The case $r = 1$ is settled in the comments. The question is local at $p$ and depends only on
$K \otimes \mathbb{Q}_p$.

*References:*
- [mathoverflow/130089](https://mathoverflow.net/questions/130089)
-/

@[expose] public section

namespace Mathoverflow130089

open NumberField

/-- The index of a subring, as an additive subgroup. -/
noncomputable def subringIndex {A : Type*} [Ring A] (S : Subring A) : ℕ :=
  S.toAddSubgroup.index

/--
Let $K$ be a number field of degree $n$ and let $p$ be a prime that is unramified in $K$.
For every $r$, is the number of orders in $\mathcal{O}_K$ of index $p^r$ at most the number of
subrings of $\mathbb{Z}^n$ of index $p^r$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_130089 :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime →
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) →
      ∀ r : ℕ,
        {S : Subring (𝓞 K) | subringIndex S = p ^ r}.ncard ≤
          {S : Subring (Fin (Module.finrank ℚ K) → ℤ) | subringIndex S = p ^ r}.ncard := by
  sorry

end Mathoverflow130089
