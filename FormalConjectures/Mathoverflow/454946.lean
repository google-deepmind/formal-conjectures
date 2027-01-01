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
# Mathoverflow 454946: Can the optimal packing density in $\mathbb{Z}^d$ be irrational?

For a finite $S \subset \mathbb{Z}^d$, the optimal packing density $d_p(S)$ is the maximal lower
asymptotic density of $A + S$, where $A \subset \mathbb{Z}^d$ is such that the translates
$a + S$, $a \in A$, are pairwise disjoint. Does there exist a finite $S \subset \mathbb{Z}^d$
such that $d_p(S)$ is irrational? For $d = 1$ the optimal packing is always periodic, so the
answer is no; the question is open for $d \geq 2$.

*References:*
- [mathoverflow/454946](https://mathoverflow.net/questions/454946)
-/

@[expose] public section

open scoped Pointwise

namespace Mathoverflow454946

/-- The box of points $x \in \mathbb{Z}^d$ with $-N \leq x_i \leq N$ for every coordinate. -/
def box (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The lower asymptotic density of $T \subset \mathbb{Z}^d$, computed along the boxes
$[-N, N]^d$. -/
noncomputable def lowerAsymptoticDensity {d : ℕ} (T : Set (Fin d → ℤ)) : ℝ :=
  Filter.atTop.liminf fun N : ℕ ↦ ((T ∩ (box d N : Set (Fin d → ℤ))).ncard : ℝ) / (box d N).card

/-- $A$ packs $S$ if the translates $a + S$ for $a \in A$ are pairwise disjoint. -/
def IsPacking {d : ℕ} (S : Finset (Fin d → ℤ)) (A : Set (Fin d → ℤ)) : Prop :=
  A.Pairwise fun a b ↦ Disjoint (a +ᵥ (S : Set (Fin d → ℤ))) (b +ᵥ (S : Set (Fin d → ℤ)))

/-- The optimal packing density $d_p(S)$: the supremum of the lower asymptotic densities of
$A + S$ over all packings $A$ of $S$. -/
noncomputable def packingDensity {d : ℕ} (S : Finset (Fin d → ℤ)) : ℝ :=
  sSup {t : ℝ | ∃ A : Set (Fin d → ℤ), IsPacking S A ∧
    t = lowerAsymptoticDensity (A + (S : Set (Fin d → ℤ)))}

/-- Is there a dimension $d \geq 2$ and a finite $S \subset \mathbb{Z}^d$ whose optimal packing
density is irrational? -/
@[category research open, question, AMS 5 52]
theorem mathoverflow_454946 :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ S : Finset (Fin d → ℤ), Irrational (packingDensity S) := by
  sorry

end Mathoverflow454946
