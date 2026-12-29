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
# Stability of Ramsey numbers under a wild matching

Nicholas Crawford, Aleyah Dawkins, Emily Heath, Owen Henderschedt and Coy Schwieder,
*Wild-matching Ramsey numbers*.

*References:*
- [arXiv:2612.40025v1, Conjecture 2.2](https://arxiv.org/pdf/2612.40025v1#page=4)
-/

@[expose] public section

namespace Arxiv.«2612.40025»

open SimpleGraph Filter Topology

/-- All maximum matchings in the host are equivalent by relabelling.
Pair consecutive vertices starting with zero, leaving the last vertex free
for odd order. Ordinary colours on the paired edges are ignored. -/
noncomputable def wildRamsey {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, ∃ f : Fin n ↪ Fin N,
    ∀ x y, G.Adj x y → (f x).val / 2 = (f y).val / 2 ∨ c s(f x, f y) = i}

@[category test, AMS 5]
theorem single_vertex : wildRamsey (⊥ : SimpleGraph (Fin 1)) 1 = 1 := by
  apply IsLeast.csInf_eq
  constructor
  · exact fun _ ↦ ⟨0, Function.Embedding.refl _, fun _ _ h ↦ False.elim h⟩
  · intro N h
    obtain ⟨_, f, _⟩ := h (fun _ ↦ 0)
    exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (f 0).isLt)

/-- Conjecture 2.2. Let $G$ be a connected graph with at least one edge. If $G$ is not
isomorphic to $P_2$, $P_3$ or $P_4$, the logarithms of its wild and ordinary Ramsey numbers
are asymptotically equivalent as the number of colours tends to infinity. -/
@[category research open, AMS 5]
theorem wild_stability {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (he : G.edgeSet.Nonempty) (h₂ : ¬ Nonempty (G ≃g pathGraph 2))
    (h₃ : ¬ Nonempty (G ≃g pathGraph 3)) (h₄ : ¬ Nonempty (G ≃g pathGraph 4)) :
    Tendsto (fun k : ℕ ↦ Real.log (wildRamsey G k) / Real.log (multicolourRamsey G k))
      atTop (𝓝 1) := by
  sorry

end Arxiv.«2612.40025»
