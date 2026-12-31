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
# Arithmetic means of $k$th powers

Let $P_k(n) = \{1^k, 2^k, \ldots, n^k\}$. For $k \ge 2$, consider a subset
$A \subseteq P_k(n)$ in which the only solutions to $x_1 + \cdots + x_k = k y$ are the diagonal
ones $x_1 = \cdots = x_k = y$. The authors conjecture that for every $k \ge 2$ there is a
constant $a_k > 0$ such that every $P_k(n)$ contains such a set of size at least $a_k n$. They
prove the case $k = 2$; the conjecture remains open for every fixed $k \ge 3$.

*Reference:* [arxiv/2612.29376](https://arxiv.org/abs/2612.29376)
**Distinct sums and arithmetic means of powers**
by *André Hisatsuga, Rafael Miyazaki, Cosmin Pohoata, Channing Yang*
-/

@[expose] public section

open scoped BigOperators

namespace Arxiv.«2612.29376»

/-- The set $P_k(n) = \{1^k, 2^k, \ldots, n^k\}$ of $k$th powers up to $n^k$. -/
def kthPowers (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).image (fun i => i ^ k)

/-- A finite set `A` has only diagonal solutions to the mean equation
$x_1 + \cdots + x_k = k y$ if every tuple of elements of `A` with this sum satisfies
$x_1 = \cdots = x_k = y$. -/
def HasOnlyDiagonalMeans (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ y ∈ A, ∀ x : Fin k → ℕ, (∀ i, x i ∈ A) → (∑ i, x i = k * y) → ∀ i, x i = y

/-- **Conjecture 1.2 of [HMPY26]**: for every fixed $k \ge 3$ there is a constant $a_k > 0$
such that for every $n$ the set $P_k(n)$ contains a subset $A$ of size at least $a_k n$ in
which every solution of $x_1 + \cdots + x_k = k y$ is diagonal. The case $k = 2$ is proved
in the referenced paper. -/
@[category research open, AMS 5 11]
theorem arithmetic_means_of_powers :
    ∀ k : ℕ, 3 ≤ k → ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ,
      ∃ A : Finset ℕ, A ⊆ kthPowers k n ∧ a * (n : ℝ) ≤ (A.card : ℝ) ∧
        HasOnlyDiagonalMeans k A := by
  sorry

end Arxiv.«2612.29376»
