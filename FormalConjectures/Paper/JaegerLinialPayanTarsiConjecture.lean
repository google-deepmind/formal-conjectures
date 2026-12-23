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
# The Jaeger–Linial–Payan–Tarsi conjecture (1992)

Every $5$-edge-connected graph is $\mathbb{Z}_3$-connected: for every zero-sum assignment of
boundary values in $\mathbb{Z}_3$, some nowhere-zero $\mathbb{Z}_3$-flow realises that boundary.

Group connectivity is independent of the orientation. The statements below use the canonical
orientation $u < v$ on `Fin n`. Lovász, Thomassen, Wu, and Zhang proved that every
$6$-edge-connected graph is $\mathbb{Z}_3$-connected. The $5$-edge-connected case remains open
and implies Tutte's $3$-flow conjecture.

The conjecture is stated for simple graphs. This is no restriction: Conjecture 4 of Jaeger et al.
is stated for multigraphs, but the multigraph case reduces to the simple-graph case. Replace each
vertex by a clique of at least six vertices, large enough that the edges incident to a vertex have
distinct endpoints in its clique. A cut that splits a clique contains at least five clique edges,
and a cut that respects the cliques corresponds to a cut of the original multigraph, so the
clique expansion of a $5$-edge-connected multigraph is $5$-edge-connected. Given a flow realizing
a lifted boundary in the expansion, summing the boundaries over each clique gives a flow realizing
the required boundary on the original multigraph.

*References:*
* F. Jaeger, N. Linial, C. Payan, and M. Tarsi, *Group connectivity of graphs — a
  nonhomogeneous analogue of nowhere-zero flow properties*, J. Combin. Theory Ser. B **56**
  (1992), 165–182.
* L. M. Lovász, C. Thomassen, Y. Wu, and C.-Q. Zhang, *Nowhere-zero 3-flows and modulo
  $k$-orientations*, J. Combin. Theory Ser. B **103** (2013), 587–598.
-/

@[expose] public section

open Finset

namespace JaegerLinialPayanTarsiConjecture

/-- The boundary of `f` at `v`, using the orientation `u < v` on each edge. -/
def boundary {n : ℕ} {A : Type*} [AddCommGroup A] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n → A) (v : Fin n) : A :=
  ∑ w ∈ univ.filter (fun w => v < w ∧ G.Adj v w), f v w -
    ∑ u ∈ univ.filter (fun u => u < v ∧ G.Adj u v), f u v

/-- `G` is `A`-connected if every zero-sum boundary is realised by a nowhere-zero `A`-flow. -/
def IsGroupConnected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Type*) [AddCommGroup A] : Prop :=
  ∀ b : Fin n → A, ∑ v, b v = 0 →
    ∃ f : Fin n → Fin n → A,
      (∀ u v, u < v → G.Adj u v → f u v ≠ 0) ∧ boundary G f = b

/--
**The Jaeger–Linial–Payan–Tarsi conjecture (1992).**

Every $5$-edge-connected finite simple graph is $\mathbb{Z}_3$-connected.
-/
@[category research open, AMS 5]
theorem jaeger_linial_payan_tarsi_conjecture {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (_hG : G.IsEdgeConnected 5) :
    IsGroupConnected G (ZMod 3) := by
  sorry

/-- The boundaries of any assignment sum to zero. -/
@[category test, AMS 5]
theorem sum_boundary_eq_zero {n : ℕ} {A : Type*} [AddCommGroup A]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin n → A) :
    ∑ v, boundary G f v = 0 := by
  simp only [boundary, sum_sub_distrib, sum_filter]
  refine sub_eq_zero.2 ?_
  rw [sum_comm]

/-- On one vertex, the unique graph is `A`-connected for every abelian group `A`. -/
@[category test, AMS 5]
theorem isGroupConnected_one_vertex {A : Type*} [AddCommGroup A]
    (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] :
    IsGroupConnected G A := by
  intro b hb
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro u v huv
    fin_cases u
    fin_cases v
    exact (lt_irrefl _ huv).elim
  · ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    have hb0 : b 0 = 0 := by simpa using hb
    simp [boundary, hb0]

/-- `K_2` is not `ℤ_3`-connected: the zero boundary forces the unique edge to carry value `0`. -/
@[category test, AMS 5]
theorem not_isGroupConnected_K2_ZMod3 :
    ¬ IsGroupConnected (⊤ : SimpleGraph (Fin 2)) (ZMod 3) := by
  intro h
  obtain ⟨f, hf, hb⟩ := h 0 (by simp)
  have h01 : (0 : Fin 2) < 1 := by decide
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  have hb0 : boundary (⊤ : SimpleGraph (Fin 2)) f 0 = 0 := congrFun hb 0
  have hfilter :
      (univ.filter fun w : Fin 2 => (0 : Fin 2) < w ∧ (⊤ : SimpleGraph (Fin 2)).Adj 0 w) = {1} := by
    ext w
    fin_cases w <;> simp
  have hin :
      (univ.filter fun u : Fin 2 => u < (0 : Fin 2) ∧ (⊤ : SimpleGraph (Fin 2)).Adj u 0) = ∅ := by
    ext u
    fin_cases u <;> simp
  have hzero : f 0 1 = 0 := by
    rw [boundary, hfilter, hin] at hb0
    simpa using hb0
  exact hf 0 1 h01 hadj hzero

/-- `K_3` is not `ℤ_3`-connected. The constant boundary `1` sums to `0`, but every realisation
vanishes on some edge. -/
@[category test, AMS 5]
theorem not_isGroupConnected_K3_ZMod3 :
    ¬ IsGroupConnected (⊤ : SimpleGraph (Fin 3)) (ZMod 3) := by
  intro h
  let b : Fin 3 → ZMod 3 := fun _ => 1
  have hb : ∑ v, b v = 0 := by decide
  obtain ⟨f, hf, hbd⟩ := h b hb
  have hadj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by simp
  have hadj02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
  have hadj12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by simp
  have h0 : f 0 1 + f 0 2 = 1 := by
    have := congrFun hbd 0
    have hout :
        (univ.filter fun w : Fin 3 => (0 : Fin 3) < w ∧ (⊤ : SimpleGraph (Fin 3)).Adj 0 w) =
          {1, 2} := by
      ext w; fin_cases w <;> simp
    have hin :
        (univ.filter fun u : Fin 3 => u < (0 : Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).Adj u 0) =
          ∅ := by
      ext u; fin_cases u <;> simp
    rw [boundary, hout, hin] at this
    simpa [b] using this
  have h1 : f 1 2 - f 0 1 = 1 := by
    have := congrFun hbd 1
    have hout :
        (univ.filter fun w : Fin 3 => (1 : Fin 3) < w ∧ (⊤ : SimpleGraph (Fin 3)).Adj 1 w) =
          {2} := by
      ext w; fin_cases w <;> simp
    have hin :
        (univ.filter fun u : Fin 3 => u < (1 : Fin 3) ∧ (⊤ : SimpleGraph (Fin 3)).Adj u 1) =
          {0} := by
      ext u; fin_cases u <;> simp
    rw [boundary, hout, hin] at this
    simpa [b] using this
  have hf01 : f 0 1 ≠ 0 := hf 0 1 (by decide) hadj01
  have hf02 : f 0 2 ≠ 0 := hf 0 2 (by decide) hadj02
  have hf12 : f 1 2 ≠ 0 := hf 1 2 (by decide) hadj12
  have hcases : f 0 1 = 1 ∨ f 0 1 = 2 := by
    have : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact this _ hf01
  rcases hcases with hval | hval
  · have hzero : f 0 2 = 0 := by
      rw [hval] at h0
      have := congrArg (fun x : ZMod 3 => x - 1) h0
      simpa using this
    exact hf02 hzero
  · have hzero : f 1 2 = 0 := by
      rw [hval] at h1
      have := congrArg (fun x : ZMod 3 => x + 2) h1
      have hthree : (1 + 2 : ZMod 3) = 0 := by decide
      simpa [hthree] using this
    exact hf12 hzero

/-- Every `A`-connected graph admits a nowhere-zero `A`-flow. -/
@[category test, AMS 5]
theorem exists_nowhereZero_flow_of_isGroupConnected {n : ℕ} {A : Type*} [AddCommGroup A]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : IsGroupConnected G A) :
    ∃ f : Fin n → Fin n → A,
      (∀ u v, u < v → G.Adj u v → f u v ≠ 0) ∧ boundary G f = 0 := by
  obtain ⟨f, hf, hb⟩ := hG 0 (by simp)
  exact ⟨f, hf, hb⟩

end JaegerLinialPayanTarsiConjecture
