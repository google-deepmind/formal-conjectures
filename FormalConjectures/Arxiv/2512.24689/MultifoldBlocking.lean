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
# Minimum size of multifold blocking sets

* B. Csajbók, M. R. Kepes, E. M. Robin, B. Sógor, S. Wang and E. Williams,
  [Small 3-fold blocking sets in PG(2,pⁿ)](https://arxiv.org/abs/2512.24689),
  Conjecture 1.1.
-/

@[expose] public section

namespace Arxiv.«2512.24689»

/-- Sizes of point sets in the projective plane over $K$ meeting every line in at least
$t$ points. A line corresponds to a two-dimensional subspace of $K^3$. -/
def blockingSizes (K : Type) [Field K] [Finite K] (t : ℕ) : Set ℕ :=
  {m | ∃ B : Set (Projectivization K (Fin 3 → K)), B.ncard = m ∧
    ∀ W : Submodule K (Fin 3 → K), Module.finrank K W = 2 →
      t ≤ Set.ncard {x ∈ B | x.submodule ≤ W}}

/-- Lowering the required intersection size preserves every attainable size. -/
@[category test, AMS 5 51]
theorem blockingSizes_antitone (K : Type) [Field K] [Finite K] :
    Antitone (blockingSizes K) := by
  rintro t u h m ⟨B, hB, hlines⟩
  exact ⟨B, hB, fun W hW => h.trans (hlines W hW)⟩

/-- Conjecture 1.1 of [Csajbók et al.](https://arxiv.org/pdf/2512.24689#page=1),
in the multifold case. For fixed $t ≥ 2$, let $s$ be the smallest prime divisor of $n > 1$.
Once the largest proper subfield has size $p^{n/s}$ sufficiently large in terms of $t$,
the smallest $t$-fold blocking set in $PG(2,p^n)$ has size $t(p^n + p^{n-n/s} + 1)$. -/
@[category research open, AMS 5 51]
theorem multifold_blocking :
    ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ p n : ℕ, p.Prime → 1 < n →
      N ≤ p ^ (n / n.minFac) →
      ∀ (K : Type) [Field K] [Finite K], Nat.card K = p ^ n →
        IsLeast (blockingSizes K t) (t * (p ^ n + p ^ (n - n / n.minFac) + 1)) := by
  sorry

end Arxiv.«2512.24689»
