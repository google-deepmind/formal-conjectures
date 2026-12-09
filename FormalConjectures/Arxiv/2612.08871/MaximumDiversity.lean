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
# Maximum diversity of intersecting families

The *diversity* of a family `ℱ` is `γ(ℱ) = |ℱ| - Δ(ℱ)`, where `Δ(ℱ)` is the largest number of
members of `ℱ` that contain a common point. Frankl and Wang conjectured that every intersecting
family `ℱ` of `k`-subsets of `[n]` with `n > 4 k` satisfies `γ(ℱ) ≤ C(n - 3, k - 2)`. Frankl and
Wang proved this for `n > 10 k`, and the paper below proves it for `n ≥ 4 k` when `n ≥ 6000`.

*Reference:* [arxiv/2612.08871](https://arxiv.org/abs/2612.08871)
**Maximum diversity of intersecting families**
-/

@[expose] public section

namespace Arxiv.«2612.08871»

/-- The diversity `γ(ℱ) = |ℱ| - Δ(ℱ)` of a family `ℱ` of subsets of `[n]`, where `Δ(ℱ)` is the
largest number of members of `ℱ` that contain a common point. -/
def diversity {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ℱ.card - Finset.univ.sup fun x => (ℱ.filter (x ∈ ·)).card

/--
The conjecture of Frankl and Wang: if `n > 4 k` and `ℱ` is an intersecting family of `k`-subsets
of `[n]`, then `γ(ℱ) ≤ C(n - 3, k - 2)`.
-/
@[category research open, AMS 5]
theorem diversity_le_choose (n k : ℕ) (hk : 2 ≤ k) (hn : 4 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  sorry

/--
Frankl and Wang proved the bound for `n > 10 k`.
-/
@[category research solved, AMS 5]
theorem diversity_le_choose.variants.ten (n k : ℕ) (hk : 2 ≤ k) (hn : 10 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  sorry

/--
The paper proves the bound for `n ≥ 4 k` whenever `n ≥ 6000`.
-/
@[category research solved, AMS 5]
theorem diversity_le_choose.variants.large (n k : ℕ) (hk : 2 ≤ k) (hn : 4 * k ≤ n)
    (h6000 : 6000 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  sorry

end Arxiv.«2612.08871»
