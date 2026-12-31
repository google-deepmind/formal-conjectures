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
# Sum-intersecting families of positive integers

A family $\mathcal{F}$ of subsets of $\{1, \dots, n\}$ is *sum-intersecting* if for every
$A, B \in \mathcal{F}$ the intersection $A \cap B$ contains $x, y, z$ (not necessarily distinct)
with $x + y = z$. Berger and Mani conjecture that every sum-intersecting family has at most
$2^{n - 2}$ members. This would be tight, as the family of all sets containing $1$ and $2$ shows.
They prove the weaker bound $0.32 \cdot 2^n$.

*Reference:* [On sum-intersecting families of positive integers](https://arxiv.org/abs/2304.14167)

**On sum-intersecting families of positive integers**
by *Aaron Berger and Nitya Mani*
-/

@[expose] public section

namespace Arxiv.«2304.14167»

/-- A family of finite sets of integers is sum-intersecting if the intersection of any two of its
members (possibly equal) contains $x, y, z$, not necessarily distinct, with $x + y = z$. -/
def IsSumIntersecting (ℱ : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z

/-- **Berger and Mani's conjecture.** A sum-intersecting family of subsets of $\{1, \dots, n\}$ has
at most $2^n / 4$ members. -/
@[category research open, AMS 5 11]
theorem sum_intersecting_card_le (n : ℕ) (ℱ : Finset (Finset ℕ))
    (hsub : ℱ ⊆ (Finset.Icc 1 n).powerset) (h : IsSumIntersecting ℱ) :
    4 * ℱ.card ≤ 2 ^ n := by
  sorry

end Arxiv.«2304.14167»
