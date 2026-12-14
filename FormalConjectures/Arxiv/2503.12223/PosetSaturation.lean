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
# Induced saturation numbers of posets

A family `F` of subsets of $[n]$ is `P`-saturated if it contains no induced copy of the finite
poset `P`, but adding any other set creates one. The induced saturation number
$\mathrm{sat}^*(n, P)$ is the size of a smallest `P`-saturated family. Keszegh, Lemons, Martin,
Pálvölgyi and Patkós proved that $\mathrm{sat}^*(n, P)$ is either bounded or at least $\log_2 n$,
and conjectured that it is either bounded or at least $n + 1$. It is also believed that
$\mathrm{sat}^*(n, P)$ grows at most linearly in `n` for every finite poset `P`, which Ivan and
Jaffe call a major open problem.

*Reference:* [arxiv/2503.12223](https://arxiv.org/abs/2503.12223)
**Gluing Posets and the Dichotomy of Poset Saturation Numbers**
by *Maria-Romina Ivan, Sean Jaffe*
-/

@[expose] public section

namespace Arxiv.«2503.12223»

/-- The family `F` of subsets of $[n]$ contains an induced copy of `P`: there is an order
embedding of `P` into the inclusion order on subsets of $[n]$ whose image lies in `F`. -/
def ContainsInducedCopy {n : ℕ} (P : Type) [PartialOrder P] (F : Set (Finset (Fin n))) : Prop :=
  ∃ f : P ↪o Finset (Fin n), ∀ p, f p ∈ F

/-- `F` is `P`-saturated: it has no induced copy of `P`, but adding any set outside `F` creates
one. -/
def IsSaturated {n : ℕ} (P : Type) [PartialOrder P] (F : Finset (Finset (Fin n))) : Prop :=
  ¬ ContainsInducedCopy P (F : Set (Finset (Fin n))) ∧
    ∀ S ∉ F, ContainsInducedCopy P (insert S (F : Set (Finset (Fin n))))

/-- The induced saturation number $\mathrm{sat}^*(n, P)$: the size of a smallest `P`-saturated
family of subsets of $[n]$. -/
noncomputable def satStar (n : ℕ) (P : Type) [PartialOrder P] : ℕ :=
  sInf {k | ∃ F : Finset (Finset (Fin n)), IsSaturated P F ∧ F.card = k}

/-- Conjecture of Keszegh, Lemons, Martin, Pálvölgyi and Patkós: for every finite nonempty poset
`P`, $\mathrm{sat}^*(n, P)$ is either bounded or at least $n + 1$. -/
@[category research open, AMS 5 6]
theorem satStar_bounded_or_ge (P : Type) [PartialOrder P] [Fintype P] [Nonempty P] :
    (∃ C : ℕ, ∀ n, satStar n P ≤ C) ∨ ∀ n, n + 1 ≤ satStar n P := by
  sorry

/-- It is believed that for every finite poset `P`, $\mathrm{sat}^*(n, P)$ grows at most linearly in
`n`. The bound is stated for positive dimensions: at $n = 0$ and `P` the two-element chain, the only
saturated family is $\{\emptyset\}$, so $\mathrm{sat}^*(0, P) = 1$ while $C \cdot 0 = 0$. -/
@[category research open, AMS 5 6]
theorem satStar_le_linear (P : Type) [PartialOrder P] [Fintype P] [Nonempty P] :
    ∃ C : ℕ, ∀ n, 0 < n → satStar n P ≤ C * n := by
  sorry

end Arxiv.«2503.12223»
