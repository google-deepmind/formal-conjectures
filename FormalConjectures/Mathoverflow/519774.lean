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
# The last vertex discovered by a simple random walk

*References:*
- [Philip Weiss, MathOverflow 519774](https://mathoverflow.net/questions/519774)
-/

@[expose] public section

namespace Mathoverflow519774

open SimpleGraph

open Classical in
/-- Probability of discovering $y$ last within the next $t$ steps, given
that the walk is at $x$ and has seen $S$. A step onto $y$ is terminal. -/
noncomputable def finishWithin {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n) :
    ℕ → Fin n → Finset (Fin n) → ℝ
  | 0, _, _ => 0
  | t + 1, x, S =>
    if y ∈ S then 0 else
      (∑ z ∈ G.neighborFinset x,
        if z = y then (if S.card + 1 = n then (1 : ℝ) else 0)
        else finishWithin G y t z (insert z S)) / G.degree x

/-- The finite-horizon events increase to the event of interest. -/
noncomputable def finishing {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : ℝ :=
  sSup (Set.range fun t ↦ finishWithin G y t x {x})

@[category test, AMS 5 60]
theorem start_seen {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (t : ℕ) :
    finishWithin G x t x {x} = 0 := by
  cases t <;> simp [finishWithin]

/-- Is there a nonisomorphic pair other than a cycle and a complete graph
with equal finishing matrices after a simultaneous relabelling? -/
@[category research open, question, AMS 5 60]
theorem other_collision :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ G H : SimpleGraph (Fin n), G.Connected ∧ H.Connected ∧
      ¬ Nonempty (G ≃g H) ∧
      ¬ (Nonempty (G ≃g cycleGraph n) ∧ H = ⊤) ∧
      ¬ (Nonempty (H ≃g cycleGraph n) ∧ G = ⊤) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ x y, finishing G x y = finishing H (σ x) (σ y) := by
  sorry

end Mathoverflow519774
