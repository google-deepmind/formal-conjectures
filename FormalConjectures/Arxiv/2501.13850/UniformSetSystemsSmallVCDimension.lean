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
# Uniform set systems with small VC-dimension

Let `F` be a family of `(d + 1)`-element subsets of `{1, …, n}` such that every `A ∈ F` contains an
`s`-element subset `B` with `A ∩ A' ≠ B` for all `A' ∈ F`. Chao, Xu, Yip and Zhang conjecture that
`|F| ≤ (n - 1).choose d` whenever `n ≥ 2 * (d + 1)` and `0 ≤ s ≤ d`. The case `s = 0` is the
Erdős–Ko–Rado theorem, and the paper verifies the conjecture for `s = d` and, for large `n`, for
`s = 1`.

*Reference:* [arxiv/2501.13850](https://arxiv.org/abs/2501.13850)
**Uniform set systems with small VC-dimension**
by *Ting-Wei Chao, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang*
-/

@[expose] public section

namespace Arxiv.«2501.13850»

/-- Conjecture 1.5 of Chao–Xu–Yip–Zhang: if `F` is a family of `(d + 1)`-subsets of `Fin n` with
`n ≥ 2 * (d + 1)` such that every `A ∈ F` contains an `s`-subset `B` (with `s ≤ d`) satisfying
`A ∩ A' ≠ B` for all `A' ∈ F`, then `|F| ≤ (n - 1).choose d`. -/
@[category research open, AMS 5]
theorem card_le_choose_of_exists_forbidden_intersection (d n s : ℕ) (hn : 2 * (d + 1) ≤ n)
    (hs : s ≤ d) (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = d + 1)
    (h : ∀ A ∈ F, ∃ B ⊆ A, B.card = s ∧ ∀ A' ∈ F, A ∩ A' ≠ B) :
    F.card ≤ (n - 1).choose d := by
  sorry

end Arxiv.«2501.13850»
