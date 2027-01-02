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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Nowhere-zero flows on signed multigraphs

This file defines orientations, boundaries, flows, nowhere-zero integer flows, and nowhere-zero
$k$-flows on signed multigraphs (bidirected graphs), together with basic API lemmas and sanity
checks.
-/

namespace SignedGraph

variable {V E : Type*} [DecidableEq V]

/-- `τ` is an **orientation** of the signed graph with signature `σ`: every half-edge gets a
direction $\pm 1$, and the product of the two half-edges of `e` is $-\sigma(e)$. -/
def IsOrientation (σ : E → ℤ) (τ : E → Bool → ℤ) : Prop :=
  (∀ e b, τ e b = 1 ∨ τ e b = -1) ∧ ∀ e, τ e false * τ e true = -σ e

/-- The boundary $\partial \varphi(v)$ of an edge weighting `φ` at the vertex `v`: the sum of
`τ e b * φ e` over all half-edges `(e, b)` incident with `v`. -/
noncomputable def boundary [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) (φ : E → ℤ)
    (v : V) : ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p : E × Bool => endpt p.1 p.2 = v), τ p.1 p.2 * φ p.1

/-- The boundary as a sum over all half-edges, with non-incident half-edges contributing
zero. -/
theorem boundary_eq_sum [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) (φ : E → ℤ)
    (v : V) :
    boundary endpt τ φ v =
      ∑ p : E × Bool, if endpt p.1 p.2 = v then τ p.1 p.2 * φ p.1 else 0 := by
  rw [boundary, Finset.sum_filter]

/-- `φ` is a **flow** for the orientation `τ` if its boundary vanishes at every vertex. -/
def IsFlow [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) (φ : E → ℤ) : Prop :=
  ∀ v, boundary endpt τ φ v = 0

/-- The signed graph has a **nowhere-zero integer flow**: for some orientation, some integer flow
that is nonzero on every edge. -/
def HasNowhereZeroIntFlow [Fintype E] (endpt : E → Bool → V) (σ : E → ℤ) : Prop :=
  ∃ τ : E → Bool → ℤ, IsOrientation σ τ ∧
    ∃ φ : E → ℤ, IsFlow endpt τ φ ∧ ∀ e, φ e ≠ 0

/-- The signed graph has a **nowhere-zero `k`-flow**: for some orientation, some integer flow
with $0 < |\varphi(e)| < k$ on every edge. -/
def HasNowhereZeroKFlow [Fintype E] (endpt : E → Bool → V) (σ : E → ℤ) (k : ℤ) : Prop :=
  ∃ τ : E → Bool → ℤ, IsOrientation σ τ ∧
    ∃ φ : E → ℤ, IsFlow endpt τ φ ∧ ∀ e, φ e ≠ 0 ∧ |φ e| < k

/-! ### API lemmas -/

/-- A nowhere-zero $k$-flow is a nowhere-zero integer flow. -/
theorem HasNowhereZeroKFlow.hasNowhereZeroIntFlow [Fintype E] {endpt : E → Bool → V} {σ : E → ℤ}
    {k : ℤ} (h : HasNowhereZeroKFlow endpt σ k) : HasNowhereZeroIntFlow endpt σ := by
  obtain ⟨τ, hτ, φ, hφ, hne⟩ := h
  exact ⟨τ, hτ, φ, hφ, fun e => (hne e).1⟩

/-- A nowhere-zero $k$-flow is a nowhere-zero $k'$-flow for every $k' \ge k$. -/
theorem HasNowhereZeroKFlow.mono [Fintype E] {endpt : E → Bool → V} {σ : E → ℤ} {k k' : ℤ}
    (hkk' : k ≤ k') (h : HasNowhereZeroKFlow endpt σ k) : HasNowhereZeroKFlow endpt σ k' := by
  obtain ⟨τ, hτ, φ, hφ, hne⟩ := h
  exact ⟨τ, hτ, φ, hφ, fun e => ⟨(hne e).1, (hne e).2.trans_le hkk'⟩⟩

/-- The boundary of the zero weighting is zero. -/
theorem boundary_zero [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) (v : V) :
    boundary endpt τ (fun _ => 0) v = 0 := by
  simp [boundary]

/-- The zero weighting is always a flow. -/
theorem isFlow_zero [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) :
    IsFlow endpt τ (fun _ => 0) := fun v => boundary_zero endpt τ v

/-- Negating a weighting negates its boundary. -/
theorem boundary_neg [Fintype E] (endpt : E → Bool → V) (τ : E → Bool → ℤ) (φ : E → ℤ) (v : V) :
    boundary endpt τ (fun e => -φ e) v = -boundary endpt τ φ v := by
  simp only [boundary, mul_neg, Finset.sum_neg_distrib]

/-- The negative of a flow is a flow. -/
theorem IsFlow.neg [Fintype E] {endpt : E → Bool → V} {τ : E → Bool → ℤ} {φ : E → ℤ}
    (h : IsFlow endpt τ φ) : IsFlow endpt τ (fun e => -φ e) := by
  intro v
  rw [boundary_neg, h v, neg_zero]

/-! ### Sanity checks -/

/-- Any signature on the empty edge type has an orientation. -/
theorem isOrientation_empty (σ : Empty → ℤ) : IsOrientation σ (fun _ _ => 1) :=
  ⟨fun e => e.elim, fun e => e.elim⟩

/-- A positive loop at a single vertex admits the orientation with its two half-edges directed
oppositely, and the constant weighting $1$ is then a nowhere-zero $2$-flow. -/
theorem positiveLoop_hasNowhereZeroKFlow :
    HasNowhereZeroKFlow (V := Unit) (E := Unit) (fun _ _ => ()) (fun _ => 1) 2 := by
  refine ⟨fun _ b => if b then -1 else 1, ⟨fun e b => ?_, fun e => ?_⟩, fun _ => 1,
    fun v => ?_, fun e => ⟨by norm_num, by norm_num⟩⟩
  · cases b <;> simp
  · simp
  · simp [boundary_eq_sum, Fintype.sum_prod_type]

/-- A negative loop at a single vertex has no nowhere-zero integer flow: in every orientation
both of its half-edges point the same way, so the boundary at the vertex is $\pm 2\varphi(e)$. -/
theorem negativeLoop_not_hasNowhereZeroIntFlow :
    ¬ HasNowhereZeroIntFlow (V := Unit) (E := Unit) (fun _ _ => ()) (fun _ => -1) := by
  rintro ⟨τ, ⟨hτ, hprod⟩, φ, hφ, hne⟩
  have h0 := hφ ()
  simp only [boundary_eq_sum, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
    ite_eq_left] at h0
  have hp := hprod ()
  have hn := hne ()
  rcases hτ () false with hf | hf <;> rcases hτ () true with ht | ht <;>
    simp only [hf, ht] at h0 hp <;> simp only [one_mul, neg_mul] at h0 <;>
      simp only [show (default : Unit) = () from rfl] at h0 <;> omega

/-- A positive edge joining two distinct vertices (a bridge) has no nowhere-zero integer flow:
at an endpoint the boundary is $\pm \varphi(e)$. -/
theorem positiveBridge_not_hasNowhereZeroIntFlow :
    ¬ HasNowhereZeroIntFlow (V := Fin 2) (E := Unit) (fun _ b => if b then 1 else 0)
      (fun _ => 1) := by
  rintro ⟨τ, ⟨hτ, hprod⟩, φ, hφ, hne⟩
  have h0 := hφ 0
  simp only [boundary_eq_sum, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    at h0
  simp at h0
  have hn := hne ()
  rcases hτ () false with hf | hf <;> simp [hf] at h0 <;>
    simp only [show PUnit.unit = () from rfl] at h0 <;> omega

/-- Two positive edges between the same two vertices (a positive $2$-cycle) carry the
nowhere-zero $2$-flow that sends $1$ along one edge and $-1$ along the other, when both edges
are oriented from $0$ to $1$. -/
theorem positiveDigon_hasNowhereZeroKFlow :
    HasNowhereZeroKFlow (V := Fin 2) (E := Fin 2) (fun _ b => if b then 1 else 0)
      (fun _ => 1) 2 := by
  refine ⟨fun _ b => if b then -1 else 1, ⟨fun e b => ?_, fun e => ?_⟩,
    fun e => if e = 0 then 1 else -1, fun v => ?_, fun e => ?_⟩
  · cases b <;> simp
  · simp
  · fin_cases v <;> simp [boundary_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  · fin_cases e <;> norm_num

end SignedGraph
