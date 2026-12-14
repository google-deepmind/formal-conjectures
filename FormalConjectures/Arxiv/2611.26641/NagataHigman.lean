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
# The Nagata-Higman index and Kuzmin's conjecture

By the Nagata-Higman theorem, an associative algebra without unit over a field of characteristic
zero in which $x^n = 0$ for every `x` is nilpotent. The Nagata-Higman index $d(n)$ is the least
`m` such that every such algebra satisfies $x_1 x_2 \cdots x_m = 0$. Razmyslov proved $d(n) \le n^2$
in 1974, and Kuzmin proved $d(n) \ge n (n + 1) / 2$. Kuzmin's conjecture (1975) is that
$d(n) = n (n + 1) / 2$. The paper improves the upper bound to $n^2 - 2$ for $n \ge 3$.

An algebra without unit is modelled as a non-unital subalgebra of a unital algebra, which loses
no generality because every such algebra embeds in its unitalization.

*Reference:* [arxiv/2611.26641](https://arxiv.org/abs/2611.26641)
**Improving Razmyslov's (1974) bound: the Nagata-Higman index is at most $n^2 - 2$ for $n \ge 3$**
by *Dave Goel*
-/

@[expose] public section

namespace Arxiv.«2611.26641»

/-- **Kuzmin's conjecture.** The Nagata-Higman index $d(n)$ equals $n (n + 1) / 2$: this is the
least `m` such that every non-unital algebra over a field of characteristic zero with $x^n = 0$
for all `x` has every product of `m` elements equal to zero. The lower bound is due to Kuzmin, the
upper bound is open. -/
@[category research open, AMS 16]
theorem kuzmin_conjecture (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {m : ℕ | ∀ (K : Type) [Field K] [CharZero K] (A : Type) [Ring A] [Algebra K A]
        (S : NonUnitalSubalgebra K A), (∀ x ∈ S, x ^ n = 0) →
        ∀ f : Fin m → A, (∀ i, f i ∈ S) → (List.ofFn f).prod = 0}
      (n * (n + 1) / 2) := by
  sorry

end Arxiv.«2611.26641»
