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
# The GNRS conjecture

Gupta, Newman, Rabinovich, and Sinclair conjectured that every proper minor-closed family of
finite graphs embeds into $\ell_1$ with distortion bounded by a constant depending only on the family.
The full minor-closed statement remains open. The planar case and the bounded-treewidth case
have been reported as settled: OpenAI, *Planar Graph Metrics Embed into $L_1$ with Constant
Distortion*, 23 September 2026, and the companion report on $L_1$ embeddings of graphs of
bounded treewidth. Those special cases do not settle the general minor-closed conjecture.

*References:*
* A. Gupta, I. Newman, Y. Rabinovich, and A. Sinclair, *Cuts, trees and $\ell_1$-embeddings of
  graphs*, Combinatorica 24 (2004), 233–269.
* OpenAI, *Planar Graph Metrics Embed into $L_1$ with Constant Distortion*, 23 September 2026.
  [paper.pdf](https://github.com/openai/math/blob/main/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf)
-/

@[expose] public section

open scoped BigOperators

namespace GNRSConjecture

/-- The $\ell_1$ distance on a finite-dimensional real coordinate space. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, |x i - y i|

/-- The length of a walk with respect to a symmetric edge-length function. -/
def walkLength {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => len u v + walkLength len p

/-- Shortest-path distance for a nonnegative symmetric length function. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ)
    (u v : V) : ℝ :=
  sInf {r | ∃ w : G.Walk u v, walkLength len w = r}

/-- `H` is a minor of `G` when its vertices are represented by disjoint connected branch sets. -/
def IsMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (∀ w, (branch w).Nonempty) ∧
      (∀ w, (G.induce (branch w)).Connected) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
          ∀ w₁ w₂, H.Adj w₁ w₂ →
            ∃ v₁ ∈ branch w₁, ∃ v₂ ∈ branch w₂, G.Adj v₁ v₂

/-- A family of finite graphs is minor-closed. -/
def MinorClosed (F : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    G ∈ F n → IsMinor H G → H ∈ F m

/-- A map into a finite-dimensional $\ell_1$ space has distortion at most `D`. -/
def HasL1Distortion {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ) (D : ℝ) : Prop :=
  ∃ (d : ℕ) (f : V → Fin d → ℝ),
    ∀ u v, weightedDist G len u v ≤ l1Dist (f u) (f v) ∧
      l1Dist (f u) (f v) ≤ D * weightedDist G len u v

/--
**The GNRS conjecture.**

Every proper minor-closed family of finite graphs embeds into $\ell_1$ with distortion bounded by
a constant depending only on the family. Here the family is proper: some finite graph is excluded
from it.
-/
@[category research open, AMS 5 51]
theorem gnrs_conjecture (F : ∀ n, Set (SimpleGraph (Fin n))) (hF : MinorClosed F)
    (hproper : ∃ m, ∃ H : SimpleGraph (Fin m), H ∉ F m) :
    ∃ D : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ F n → G.Connected →
      ∀ len : Fin n → Fin n → ℝ,
        (∀ u v, 0 ≤ len u v) → (∀ u v, len u v = len v u) →
          HasL1Distortion G len D := by
  sorry

/-- The $\ell_1$ distance is nonnegative. -/
@[category test, AMS 5 51]
theorem l1Dist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The length of a concatenated walk is the sum of the lengths. -/
@[category test, AMS 5 51]
theorem walkLength_append {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkLength len (p.append q) = walkLength len p + walkLength len q := by
  induction p with
  | nil => simp [walkLength]
  | cons h p ih =>
    simp [walkLength, SimpleGraph.Walk.cons_append, ih]
    ring

/-- A walk of nonnegative lengths has nonnegative length. -/
@[category test, AMS 5 51]
theorem walkLength_nonneg {V : Type*} {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : V} (w : G.Walk u v) :
    0 ≤ walkLength len w := by
  induction w with
  | nil => simp [walkLength]
  | cons h p ih =>
    simp [walkLength]
    exact add_nonneg (hlen _ _) ih

/-- Every graph is a minor of itself. -/
@[category test, AMS 5 51]
theorem isMinor_self {V : Type*} (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, fun v => ⟨v, rfl⟩, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro x y
      have hx : x = y := Subtype.ext (x.2.trans y.2.symm)
      subst hx
      exact ⟨SimpleGraph.Walk.nil⟩
  · intro v₁ v₂ hne
    exact Set.disjoint_singleton.2 hne
  · intro v₁ v₂ hadj
    exact ⟨v₁, rfl, v₂, rfl, hadj⟩

/-- The path on `n + 1` vertices embeds isometrically into one-dimensional $\ell_1$. -/
@[category test, AMS 5 51]
theorem path_embeds_l1 (n : ℕ) :
    HasL1Distortion (SimpleGraph.pathGraph (n + 1)) (fun _ _ => (1 : ℝ)) 1 := by
  refine ⟨1, fun i _ => (i : ℝ), ?_⟩
  intro u v
  have hdist : weightedDist (SimpleGraph.pathGraph (n + 1)) (fun _ _ => (1 : ℝ)) u v =
      |(u : ℝ) - v| := by
    -- Every path walk changes the index by at most its length, and the direct path realizes it.
    let S := {r : ℝ | ∃ w : (SimpleGraph.pathGraph (n + 1)).Walk u v,
      walkLength (fun _ _ => (1 : ℝ)) w = r}
    have hwalk : ∀ {a b : Fin (n + 1)} (w : (SimpleGraph.pathGraph (n + 1)).Walk a b),
        |(a : ℝ) - b| ≤ walkLength (fun _ _ => (1 : ℝ)) w := by
      intro a b w
      induction w with
      | nil => simp [walkLength]
      | cons h p ih =>
        rename_i a c b
        have hadj : (a : ℕ) + 1 = c ∨ (c : ℕ) + 1 = a := by
          simpa [SimpleGraph.pathGraph_adj] using h
        have hstep : |(a : ℝ) - (c : ℝ)| = 1 := by
          rcases hadj with h1 | h1
          · have : (c : ℝ) = a + 1 := by exact_mod_cast h1.symm
            rw [this]
            simp
          · have : (a : ℝ) = c + 1 := by exact_mod_cast h1.symm
            rw [this]
            simp
        have htri : |(a : ℝ) - b| ≤ |(a : ℝ) - c| + |(c : ℝ) - b| := abs_sub_le _ _ _
        simp [walkLength]
        linarith
    have hmem : |(u : ℝ) - v| ∈ S := by
      -- Build the monotone path from `u` to `v`.
      wlog huv : (u : ℕ) ≤ v generalizing u v
      · obtain ⟨w, hw⟩ := this v u (le_of_not_ge huv)
        exact ⟨w.reverse, by
          -- Reversing a unit-length walk preserves its length.
          have hrev : ∀ {a b : Fin (n + 1)} (w : (SimpleGraph.pathGraph (n + 1)).Walk a b),
              walkLength (fun _ _ => (1 : ℝ)) w.reverse =
                walkLength (fun _ _ => (1 : ℝ)) w := by
            intro a b w
            induction w with
            | nil => simp [walkLength]
            | cons h p ih =>
              simp [SimpleGraph.Walk.reverse_cons, walkLength_append, walkLength, ih]
              ring
          simpa [hrev, abs_sub_comm] using hw⟩
      · have hgap : ∀ (a b : Fin (n + 1)), (a : ℕ) ≤ b →
            ∃ w : (SimpleGraph.pathGraph (n + 1)).Walk a b,
              walkLength (fun _ _ => (1 : ℝ)) w = (b : ℝ) - a := by
          intro a b hab
          induction hb : (b : ℕ) - a using Nat.strong_induction_on generalizing a b with
          | ind d ih =>
            by_cases heq : a = b
            · subst heq
              exact ⟨SimpleGraph.Walk.nil, by simp [walkLength]⟩
            · have hlt : (a : ℕ) < b := lt_of_le_of_ne hab (fun h => heq (Fin.ext h))
              let a' : Fin (n + 1) := ⟨a + 1, by omega⟩
              have hadj : (SimpleGraph.pathGraph (n + 1)).Adj a a' := by
                simp [SimpleGraph.pathGraph_adj, a']
              have ha' : (a' : ℕ) ≤ b := by simp [a']; omega
              have hdiff : (b : ℕ) - a' < d := by
                simp [a']
                omega
              obtain ⟨w, hw⟩ := ih _ hdiff a' b ha' rfl
              refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
              simp [walkLength, hw, a']
              ring
        obtain ⟨w, hw⟩ := hgap u v huv
        refine ⟨w, ?_⟩
        have : (u : ℝ) ≤ v := by exact_mod_cast huv
        simp [hw, abs_of_nonpos (sub_nonpos.2 this)]
    have hbdd : BddBelow S := ⟨0, fun r hr => by
      obtain ⟨w, rfl⟩ := hr
      exact walkLength_nonneg (fun _ _ => zero_le_one) w⟩
    have hle : sInf S ≤ |(u : ℝ) - v| := csInf_le hbdd hmem
    have hge : |(u : ℝ) - v| ≤ sInf S := by
      refine le_csInf ⟨_, hmem⟩ ?_
      intro r hr
      obtain ⟨w, rfl⟩ := hr
      exact hwalk w
    exact le_antisymm hle hge
  constructor
  · simp [l1Dist, hdist]
  · simp [l1Dist, hdist]

end GNRSConjecture
