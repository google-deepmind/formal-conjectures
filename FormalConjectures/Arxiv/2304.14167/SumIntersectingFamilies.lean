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
# Sum-intersecting families

A family $\mathcal{F}$ of subsets of $[n] = \{1, \dots, n\}$ is *sum-intersecting* if for all
$A, B \in \mathcal{F}$ there exist $x, y, z \in A \cap B$ (not necessarily distinct) with
$x + y = z$ [BM23, Definition 1.1]. The Berger–Mani conjecture states that
$|\mathcal{F}| \le 2^n/4$ [BM23, Conjecture 1.2]. For $n \ge 2$ the bound is attained by the
family of all subsets containing $\{1, 2\}$, which has $2^{n-2}$ members.

The ground set is $\{1, \dots, n\}$, not $\{0, \dots, n-1\}$: if $0$ were present, the family of
all subsets containing $0$ would be sum-intersecting, using $0 + 0 = 0$, and would have
$2^{n-1} > 2^n/4$ members for $n \ge 3$.

*References:*
- [BM23] A. Berger and N. Mani, *On sum-intersecting families of positive integers*,
  [arXiv:2304.14167](https://arxiv.org/abs/2304.14167) (2023); European J. Combin. **120**
  (2024), 103963, https://doi.org/10.1016/j.ejc.2024.103963.
-/

@[expose] public section

namespace Arxiv.«2304.14167»

/--
A family `F` of subsets of `{1, …, n}` is *sum-intersecting* if for every `A, B ∈ F` the
intersection `A ∩ B` contains `x, y, z` (not necessarily distinct) with `x + y = z`. The
quantification includes `A = B`, as in [BM23, Definition 1.1].
-/
def IsSumIntersecting (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  F ⊆ (Finset.Icc 1 n).powerset ∧
    ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z

/--
**Berger–Mani conjecture.** A sum-intersecting family of subsets of `{1, …, n}` has at most
`2 ^ n / 4` members [BM23, Conjecture 1.2]. For `n ≥ 2` the bound is attained by the family of
all subsets of `{1, …, n}` containing `{1, 2}`.

The bound is stated in `ℕ`, so `2 ^ n / 4` is the floor of the real number $2^n/4$. Since
`F.card` is an integer, this is equivalent to the real bound. For `n ≥ 2` it equals
`2 ^ (n - 2)`; for `n = 0, 1` it is `0`, and only the empty family is sum-intersecting.
-/
@[category research open, AMS 5]
theorem berger_mani (n : ℕ) (F : Finset (Finset ℕ)) (hF : IsSumIntersecting n F) :
    F.card ≤ 2 ^ n / 4 := by
  sorry

end Arxiv.«2304.14167»
