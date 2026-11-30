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
# Erdős Problem 573

*References:*
- [erdosproblems.com/573](https://www.erdosproblems.com/573)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
- [Er75] Erdős, P., *Some recent progress on extremal problems in graph theory*. Congr. Numer.
  (1975), 3-14.
- [ErSi82] Erdős, P. and Simonovits, M., *Compactness results in extremal graph theory*.
  Combinatorica (1982), 275-288.
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [KST54] Kővári, T. and Sós, V. T. and Turán, P., *On a problem of K. Zarankiewicz*.
  Colloq. Math. (1954), 50-57.
- [LLF22] Lv, Z., Lu, M., and Fang, C., *Density of Balanced 3-Partite Graphs without 3-Cycles or
  4-Cycles*. Electronic Journal of Combinatorics 29(4) (2022), #P4.44.
- [HHKK26] Howe, W., Huffman, G., Kohlmeyer, J., and Kruer, L., *A counterexample to the Erdős
  triangle–four-cycle asymptotic* (`hexagon:2611.00749v1`, 2026).
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos573

open scoped Classical in
/-- $\mathrm{ex}(n;\{C_k : k \in L\})$: the greatest number of edges of a simple graph on `n`
vertices that contains no cycle $C_k$ with $k \in L$ as a (not necessarily induced) subgraph.

`cycleGraph k` is the cycle on `Fin k`. The definition is meaningful only for sets `L` of
lengths `k ≥ 3`, which are the only ones used below: `cycleGraph 0` and `cycleGraph 1` have no
edges, and `cycleGraph 2` is a single edge. -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

end Erdos573

section Erdos573DisproofHelpers
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Erdos573

abbrev PrimeField := ZMod 659

scoped instance prime659 : Fact (Nat.Prime 659) := ⟨by norm_num⟩

def multiplier : Fin 47 → PrimeField :=
  ![1, 14, 15, 24, 31, 41, 43, 44, 46, 47, 50, 53, 57, 63, 73, 80,
    83, 85, 91, 108, 118, 128, 136, 139, 145, 156, 173, 185, 190, 194,
    196, 198, 207, 210, 214, 223, 225, 232, 262, 274, 286, 296, 299,
    302, 304, 323, 325]

def label (i : Fin 7) : PrimeField := i.val + 1

theorem multiplier_nonzero (m : Fin 47) : multiplier m ≠ 0 := by
  fin_cases m <;> decide

theorem multiplier_pow (m : Fin 47) : multiplier m ^ 94 = 1 := by
  fin_cases m <;> decide

theorem multiplier_injective : Function.Injective multiplier := by
  decide

theorem multiplier_ne_neg (m n : Fin 47) : multiplier m ≠ -multiplier n := by
  have hm : 1 ≤ (multiplier m).val ∧ (multiplier m).val ≤ 325 := by
    fin_cases m <;> decide
  have hn : 1 ≤ (multiplier n).val ∧ (multiplier n).val ≤ 325 := by
    fin_cases n <;> decide
  intro h
  have hval := congrArg ZMod.val h
  let : NeZero (multiplier n) := ⟨multiplier_nonzero n⟩
  rw [ZMod.val_neg_of_ne_zero] at hval
  omega

theorem label_nonzero (i : Fin 7) : label i ≠ 0 := by
  fin_cases i <;> decide

theorem label_injective : Function.Injective label := by
  decide

theorem label_pow_injective : Function.Injective (fun i : Fin 7 => label i ^ 94) := by
  decide

abbrev AllowedPair := {ij : Fin 7 × Fin 7 // ij.1.val + ij.2.val ≤ 8}

theorem allowedPair_card : Fintype.card AllowedPair = 39 := by
  decide

theorem positive_labels_injective :
    Function.Injective (fun x : Fin 47 × Fin 7 => multiplier x.1 * label x.2) := by
  intro x y h
  have hp := congrArg (fun z : PrimeField => z ^ 94) h
  simp only [mul_pow, multiplier_pow, one_mul] at hp
  have hi := label_pow_injective hp
  have hm : multiplier x.1 = multiplier y.1 := by
    dsimp only at h
    rw [hi] at h
    exact mul_right_cancel₀ (label_nonzero y.2) h
  exact Prod.ext (multiplier_injective hm) hi

theorem positive_ne_negative (m n : Fin 47) (i j : Fin 7) :
    multiplier m * label i ≠ -(multiplier n * label j) := by
  intro h
  have hp := congrArg (fun z : PrimeField => z ^ 94) h
  have hneg : (-1 : PrimeField) ^ 94 = 1 := by decide
  simp only [neg_pow, hneg, mul_pow, multiplier_pow, one_mul] at hp
  have hi := label_pow_injective hp
  rw [hi, ← neg_mul] at h
  exact multiplier_ne_neg m n (mul_right_cancel₀ (label_nonzero j) h)

section Coordinates

variable {P F : Type*} [Field P] [Field F] [Algebra P F]

theorem exists_normalized_functional : ∃ ℓ : F →ₗ[P] P, ℓ 1 = 1 :=
  Module.Projective.exists_dual_eq_one P (one_ne_zero : (1 : F) ≠ 0)

variable (ℓ : F →ₗ[P] P) (hℓ : ℓ 1 = 1)

include hℓ

@[local simp] theorem functional_algebraMap (i : P) : ℓ (algebraMap P F i) = i := by
  have h := ℓ.map_smul i (1 : F)
  simpa [hℓ, Algebra.smul_def] using h

def coordinate (i : P) (k : LinearMap.ker ℓ) : F :=
  algebraMap P F i + k

@[local simp] theorem coordinate_functional (i : P) (k : LinearMap.ker ℓ) :
    ℓ (coordinate ℓ i k) = i := by
  simp [coordinate, hℓ, LinearMap.mem_ker.mp k.property]

theorem coordinate_injective :
    Function.Injective (fun z : P × LinearMap.ker ℓ => coordinate ℓ z.1 z.2) := by
  intro z w h
  have hi : z.1 = w.1 := by
    simpa only [coordinate_functional ℓ hℓ] using congrArg ℓ h
  apply Prod.ext hi
  apply Subtype.ext
  dsimp [coordinate] at h
  rw [hi] at h
  exact add_left_cancel h

noncomputable def coordinateEquiv : F ≃ P × LinearMap.ker ℓ where
  toFun x := (ℓ x, ⟨x - algebraMap P F (ℓ x), by simp [hℓ]⟩)
  invFun z := coordinate ℓ z.1 z.2
  left_inv x := by simp [coordinate]
  right_inv z := by
    apply coordinate_injective ℓ hℓ
    simp [coordinate]

theorem cardinal_coordinate [Fintype P] [Fintype F] [Fintype (LinearMap.ker ℓ)] :
    Fintype.card F = Fintype.card P * Fintype.card (LinearMap.ker ℓ) := by
  simpa using Fintype.card_congr (coordinateEquiv ℓ hℓ)

end Coordinates

end Erdos573

/-
Generic affine three-partite construction used in the Erdős 573 disproof.
The leaf classes carry group labels and internal matchings. All triangle
and four-cycle cases are proved below over an arbitrary field.
-/

namespace Erdos573.Affine

structure Data (F A B C M : Type*) where
  a : A → F
  b : B → F
  c : C → F
  groupB : B → M
  groupC : C → M
  coefficient : M → F
  keep : B → C → Prop

abbrev Vertex (F A B C : Type*) := (A × F) ⊕ ((B × F) ⊕ (C × F))

variable {F A B C M : Type*} [Field F]

def Data.Adj (d : Data F A B C M) : Vertex F A B C → Vertex F A B C → Prop
  | .inl (α,x), .inr (.inl (β,y)) => y = x + d.a α * d.b β
  | .inr (.inl (β,y)), .inl (α,x) => y = x + d.a α * d.b β
  | .inl (α,x), .inr (.inr (γ,z)) => z = x + d.a α * d.c γ
  | .inr (.inr (γ,z)), .inl (α,x) => z = x + d.a α * d.c γ
  | .inr (.inl (β,y)), .inr (.inr (γ,z)) =>
      d.groupB β = d.groupC γ ∧ d.keep β γ ∧
        z = y + d.coefficient (d.groupB β) * d.b β * d.c γ
  | .inr (.inr (γ,z)), .inr (.inl (β,y)) =>
      d.groupB β = d.groupC γ ∧ d.keep β γ ∧
        z = y + d.coefficient (d.groupB β) * d.b β * d.c γ
  | _, _ => False

def Data.graph (d : Data F A B C M) : SimpleGraph (Vertex F A B C) where
  Adj := d.Adj
  symm := ⟨by
    intro u v
    rcases u with ⟨α,x⟩ | (⟨β,y⟩ | ⟨γ,z⟩) <;>
      rcases v with ⟨α',x'⟩ | (⟨β',y'⟩ | ⟨γ',z'⟩) <;>
      simp only [Data.Adj] <;> exact id⟩
  loopless := ⟨by
    intro u
    rcases u with ⟨α,x⟩ | (⟨β,y⟩ | ⟨γ,z⟩) <;> simp [Data.Adj]⟩

@[local simp] theorem Data.graph_adj (d : Data F A B C M) (u v) :
    d.graph.Adj u v ↔ d.Adj u v := Iff.rfl

structure Data.Valid (d : Data F A B C M) : Prop where
  injective_a : Function.Injective d.a
  injective_b : Function.Injective d.b
  injective_c : Function.Injective d.c
  disjoint_bc : ∀ β γ, d.b β ≠ d.c γ
  coefficient_ne_zero : ∀ m, d.coefficient m ≠ 0
  root_ne_pos : ∀ α β, d.a α ≠ d.coefficient (d.groupB β) * d.b β
  root_ne_neg : ∀ α γ, d.a α ≠ -d.coefficient (d.groupC γ) * d.c γ
  triangle : ∀ α β γ, d.groupB β = d.groupC γ → d.keep β γ →
    d.a α * (d.c γ - d.b β) ≠
      d.coefficient (d.groupB β) * d.b β * d.c γ

theorem Data.no_triangle (d : Data F A B C M) (h : d.Valid)
    (u v w : Vertex F A B C) :
    ¬(d.graph.Adj u v ∧ d.graph.Adj v w ∧ d.graph.Adj w u) := by
  rcases u with ⟨α,x⟩ | (⟨β,y⟩ | ⟨γ,z⟩) <;>
    rcases v with ⟨α',x'⟩ | (⟨β',y'⟩ | ⟨γ',z'⟩) <;>
    rcases w with ⟨α'',x''⟩ | (⟨β'',y''⟩ | ⟨γ'',z''⟩) <;>
    simp only [Data.graph_adj, Data.Adj, false_and, and_false, not_false_eq_true]
  all_goals
    rintro ⟨h₁,h₂,h₃⟩
    first
    | exact (h.triangle _ _ _ h₁.1 h₁.2.1)
        (by linear_combination h₂ + h₁.2.2 - h₃)
    | exact (h.triangle _ _ _ h₁.1 h₁.2.1)
        (by linear_combination h₃ + h₁.2.2 - h₂)
    | exact (h.triangle _ _ _ h₂.1 h₂.2.1)
        (by linear_combination h₁ + h₂.2.2 - h₃)
    | exact (h.triangle _ _ _ h₂.1 h₂.2.1)
        (by linear_combination h₃ + h₂.2.2 - h₁)
    | exact (h.triangle _ _ _ h₃.1 h₃.2.1)
        (by linear_combination h₁ + h₃.2.2 - h₂)
    | exact (h.triangle _ _ _ h₃.1 h₃.2.1)
        (by linear_combination h₂ + h₃.2.2 - h₁)
private theorem affine_slope_unique
    {s t x y u v z w : F}
    (hne : (s,x) ≠ (t,y))
    (hzs : z = x + s*u) (hzt : z = y + t*u)
    (hws : w = x + s*v) (hwt : w = y + t*v) : u = v := by
  have hst : s ≠ t := by
    intro h
    apply hne
    apply Prod.ext h
    linear_combination -hzs + hzt - u*h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
  linear_combination -hzs + hzt + hws - hwt

omit [Field F] in
private theorem pair_image_ne {ι : Type*} {f : ι → F}
    (hf : Function.Injective f) {i j : ι} {x y : F}
    (h : (i,x) ≠ (j,y)) : (f i,x) ≠ (f j,y) := by
  intro he
  apply h
  exact Prod.ext (hf (congrArg Prod.fst he)) (congrArg (fun p : F × F => p.2) he)

private theorem root_common (d : Data F A B C M) (h : d.Valid)
    (α α' : A) (x x' : F) (hne : (α,x) ≠ (α',x'))
    (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inl (α,x)) z)
    (hz2 : d.graph.Adj (.inl (α',x')) z)
    (hw1 : d.graph.Adj (.inl (α,x)) w)
    (hw2 : d.graph.Adj (.inl (α',x')) w) : z = w := by
  have hp := pair_image_ne h.injective_a hne
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  all_goals have hs := affine_slope_unique (z := z) (w := w) hp hz1 hz2 hw1 hw2
  · have hi := h.injective_b hs
    have hiw : z = w := by rw [hz1,hw1,hs]
    exact congrArg (fun v : B × F => (Sum.inr (Sum.inl v) : Vertex F A B C))
      (Prod.ext hi hiw)
  · exact (h.disjoint_bc _ _ hs).elim
  · exact (h.disjoint_bc _ _ hs.symm).elim
  · have hi := h.injective_c hs
    have hiw : z = w := by rw [hz1,hw1,hs]
    exact congrArg (fun v : C × F => (Sum.inr (Sum.inr v) : Vertex F A B C))
      (Prod.ext hi hiw)

private theorem root_pos_common (d : Data F A B C M) (h : d.Valid)
    (α : A) (β : B) (x y : F) (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inl (α,x)) z)
    (hz2 : d.graph.Adj (.inr (.inl (β,y))) z)
    (hw1 : d.graph.Adj (.inl (α,x)) w)
    (hw2 : d.graph.Adj (.inr (.inl (β,y))) w) : z = w := by
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  have hc : d.a α - d.coefficient (d.groupB β) * d.b β ≠ 0 :=
    sub_ne_zero.mpr (h.root_ne_pos α β)
  have hs : d.c γ₃ = d.c γ₄ := by
    apply mul_left_cancel₀ hc
    linear_combination -hz1 + hz2.2.2 + hw1 - hw2.2.2
  have hi := h.injective_c hs
  have hiw : z = w := by rw [hz1,hw1,hs]
  exact congrArg (fun v : C × F => (Sum.inr (Sum.inr v) : Vertex F A B C))
    (Prod.ext hi hiw)

private theorem root_neg_common (d : Data F A B C M) (h : d.Valid)
    (α : A) (γ : C) (x y : F) (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inl (α,x)) z)
    (hz2 : d.graph.Adj (.inr (.inr (γ,y))) z)
    (hw1 : d.graph.Adj (.inl (α,x)) w)
    (hw2 : d.graph.Adj (.inr (.inr (γ,y))) w) : z = w := by
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  have hc : d.a α + d.coefficient (d.groupC γ) * d.c γ ≠ 0 := by
    intro he
    exact h.root_ne_neg α γ (by linear_combination he)
  have hz : y = z + d.coefficient (d.groupC γ) * d.b β₃ * d.c γ := by
    simpa only [hz2.1] using hz2.2.2
  have hw : y = w + d.coefficient (d.groupC γ) * d.b β₄ * d.c γ := by
    simpa only [hw2.1] using hw2.2.2
  have hs : d.b β₃ = d.b β₄ := by
    apply mul_left_cancel₀ hc
    linear_combination -hz1 - hz + hw1 + hw
  have hi := h.injective_b hs
  have hiw : z = w := by rw [hz1,hw1,hs]
  exact congrArg (fun v : B × F => (Sum.inr (Sum.inl v) : Vertex F A B C))
    (Prod.ext hi hiw)

private theorem pos_neg_common (d : Data F A B C M) (h : d.Valid)
    (β : B) (γ : C) (x y : F) (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inr (.inl (β,x))) z)
    (hz2 : d.graph.Adj (.inr (.inr (γ,y))) z)
    (hw1 : d.graph.Adj (.inr (.inl (β,x))) w)
    (hw2 : d.graph.Adj (.inr (.inr (γ,y))) w) : z = w := by
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  have hc : d.b β - d.c γ ≠ 0 := sub_ne_zero.mpr (h.disjoint_bc β γ)
  have hs : d.a α₃ = d.a α₄ := by
    apply mul_left_cancel₀ hc
    linear_combination -hz1 + hz2 + hw1 - hw2
  have hi := h.injective_a hs
  have hiw : z = w := by rw [hi] at hz1; linear_combination hw1 - hz1
  exact congrArg (fun v : A × F => (Sum.inl v : Vertex F A B C))
    (Prod.ext hi hiw)

private theorem pos_common (d : Data F A B C M) (h : d.Valid)
    (β β' : B) (x x' : F) (hne : (β,x) ≠ (β',x'))
    (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inr (.inl (β,x))) z)
    (hz2 : d.graph.Adj (.inr (.inl (β',x'))) z)
    (hw1 : d.graph.Adj (.inr (.inl (β,x))) w)
    (hw2 : d.graph.Adj (.inr (.inl (β',x'))) w) : z = w := by
  have hp := pair_image_ne h.injective_b hne
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  · have hs : -d.a α₃ = -d.a α₄ := affine_slope_unique (z := z) (w := w) hp
      (by linear_combination -hz1) (by linear_combination -hz2)
      (by linear_combination -hw1) (by linear_combination -hw2)
    have hi := h.injective_a (neg_injective hs)
    have hiw : z = w := by rw [hi] at hz1; linear_combination hw1 - hz1
    exact congrArg (fun v : A × F => (Sum.inl v : Vertex F A B C))
      (Prod.ext hi hiw)
  · have hg : d.groupB β' = d.groupB β := hw2.1.trans hw1.1.symm
    have hw2' : w = x' + d.coefficient (d.groupB β) * d.b β' * d.c γ₄ := by
      simpa only [hg] using hw2.2.2
    have hs : -d.a α₃ = d.coefficient (d.groupB β) * d.c γ₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination -hz1) (by linear_combination -hz2)
        (by linear_combination hw1.2.2) (by linear_combination hw2')
    apply (h.root_ne_neg α₃ γ₄).elim
    rw [←hw1.1]
    linear_combination -hs
  · have hg : d.groupB β' = d.groupB β := hz2.1.trans hz1.1.symm
    have hz2' : z = x' + d.coefficient (d.groupB β) * d.b β' * d.c γ₃ := by
      simpa only [hg] using hz2.2.2
    have hs : d.coefficient (d.groupB β) * d.c γ₃ = -d.a α₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination hz1.2.2) (by linear_combination hz2')
        (by linear_combination -hw1) (by linear_combination -hw2)
    apply (h.root_ne_neg α₄ γ₃).elim
    rw [←hz1.1]
    linear_combination hs
  · have hg : d.groupB β' = d.groupB β := hz2.1.trans hz1.1.symm
    have hz2' : z = x' + d.coefficient (d.groupB β) * d.b β' * d.c γ₃ := by
      simpa only [hg] using hz2.2.2
    have hw2' : w = x' + d.coefficient (d.groupB β) * d.b β' * d.c γ₄ := by
      simpa only [hg] using hw2.2.2
    have hs : d.coefficient (d.groupB β) * d.c γ₃ =
        d.coefficient (d.groupB β) * d.c γ₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination hz1.2.2) (by linear_combination hz2')
        (by linear_combination hw1.2.2) (by linear_combination hw2')
    have hi := h.injective_c (mul_left_cancel₀ (h.coefficient_ne_zero _) hs)
    have hiw : z = w := by
      rw [hi] at hz1
      exact hz1.2.2.trans hw1.2.2.symm
    exact congrArg (fun v : C × F => (Sum.inr (Sum.inr v) : Vertex F A B C))
      (Prod.ext hi hiw)

private theorem neg_common (d : Data F A B C M) (h : d.Valid)
    (γ γ' : C) (x x' : F) (hne : (γ,x) ≠ (γ',x'))
    (z w : Vertex F A B C)
    (hz1 : d.graph.Adj (.inr (.inr (γ,x))) z)
    (hz2 : d.graph.Adj (.inr (.inr (γ',x'))) z)
    (hw1 : d.graph.Adj (.inr (.inr (γ,x))) w)
    (hw2 : d.graph.Adj (.inr (.inr (γ',x'))) w) : z = w := by
  have hp := pair_image_ne h.injective_c hne
  rcases z with ⟨α₃,z⟩ | (⟨β₃,z⟩ | ⟨γ₃,z⟩) <;>
    rcases w with ⟨α₄,w⟩ | (⟨β₄,w⟩ | ⟨γ₄,w⟩) <;>
    simp only [Data.graph_adj, Data.Adj] at hz1 hz2 hw1 hw2
  · have hs : -d.a α₃ = -d.a α₄ := affine_slope_unique (z := z) (w := w) hp
      (by linear_combination -hz1) (by linear_combination -hz2)
      (by linear_combination -hw1) (by linear_combination -hw2)
    have hi := h.injective_a (neg_injective hs)
    have hiw : z = w := by rw [hi] at hz1; linear_combination hw1 - hz1
    exact congrArg (fun v : A × F => (Sum.inl v : Vertex F A B C))
      (Prod.ext hi hiw)
  · have hw1' : x = w + d.coefficient (d.groupC γ) * d.b β₄ * d.c γ := by
      simpa only [hw1.1] using hw1.2.2
    have hw2' : x' = w + d.coefficient (d.groupC γ) * d.b β₄ * d.c γ' := by
      simpa only [←hw2.1, hw1.1] using hw2.2.2
    have hs : -d.a α₃ = -d.coefficient (d.groupC γ) * d.b β₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination -hz1) (by linear_combination -hz2)
        (by linear_combination -hw1') (by linear_combination -hw2')
    apply (h.root_ne_pos α₃ β₄).elim
    rw [hw1.1]
    linear_combination -hs
  · have hz1' : x = z + d.coefficient (d.groupC γ) * d.b β₃ * d.c γ := by
      simpa only [hz1.1] using hz1.2.2
    have hz2' : x' = z + d.coefficient (d.groupC γ) * d.b β₃ * d.c γ' := by
      simpa only [←hz2.1, hz1.1] using hz2.2.2
    have hs : -d.coefficient (d.groupC γ) * d.b β₃ = -d.a α₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination -hz1') (by linear_combination -hz2')
        (by linear_combination -hw1) (by linear_combination -hw2)
    apply (h.root_ne_pos α₄ β₃).elim
    rw [hz1.1]
    linear_combination hs
  · have hz1' : x = z + d.coefficient (d.groupC γ) * d.b β₃ * d.c γ := by
      simpa only [hz1.1] using hz1.2.2
    have hz2' : x' = z + d.coefficient (d.groupC γ) * d.b β₃ * d.c γ' := by
      simpa only [←hz2.1, hz1.1] using hz2.2.2
    have hw1' : x = w + d.coefficient (d.groupC γ) * d.b β₄ * d.c γ := by
      simpa only [hw1.1] using hw1.2.2
    have hw2' : x' = w + d.coefficient (d.groupC γ) * d.b β₄ * d.c γ' := by
      simpa only [←hw2.1, hw1.1] using hw2.2.2
    have hs : -d.coefficient (d.groupC γ) * d.b β₃ =
        -d.coefficient (d.groupC γ) * d.b β₄ :=
      affine_slope_unique (z := z) (w := w) hp
        (by linear_combination -hz1') (by linear_combination -hz2')
        (by linear_combination -hw1') (by linear_combination -hw2')
    have hi := h.injective_b
      (mul_left_cancel₀ (neg_ne_zero.mpr (h.coefficient_ne_zero _)) hs)
    have hiw : z = w := by
      rw [hi] at hz1'
      linear_combination hw1' - hz1'
    exact congrArg (fun v : B × F => (Sum.inr (Sum.inl v) : Vertex F A B C))
      (Prod.ext hi hiw)

/-- Every pair of distinct vertices has at most one common neighbor. -/
theorem Data.common_neighbor_unique (d : Data F A B C M) (h : d.Valid)
    {u v z w : Vertex F A B C} (hne : u ≠ v)
    (hz1 : d.graph.Adj u z) (hz2 : d.graph.Adj v z)
    (hw1 : d.graph.Adj u w) (hw2 : d.graph.Adj v w) : z = w := by
  rcases u with ⟨α,x⟩ | (⟨β,y⟩ | ⟨γ,t⟩) <;>
    rcases v with ⟨α',x'⟩ | (⟨β',y'⟩ | ⟨γ',t'⟩)
  · exact root_common d h α α' x x' (fun hh => hne (congrArg Sum.inl hh))
      z w hz1 hz2 hw1 hw2
  · exact root_pos_common d h α β' x y' z w hz1 hz2 hw1 hw2
  · exact root_neg_common d h α γ' x t' z w hz1 hz2 hw1 hw2
  · exact root_pos_common d h α' β x' y z w hz2 hz1 hw2 hw1
  · exact pos_common d h β β' y y' (fun hh =>
      hne (congrArg (fun p => Sum.inr (Sum.inl p)) hh)) z w hz1 hz2 hw1 hw2
  · exact pos_neg_common d h β γ' y t' z w hz1 hz2 hw1 hw2
  · exact root_neg_common d h α' γ x' t z w hz2 hz1 hw2 hw1
  · exact pos_neg_common d h β' γ y' t z w hz2 hz1 hw2 hw1
  · exact neg_common d h γ γ' t t' (fun hh =>
      hne (congrArg (fun p => Sum.inr (Sum.inr p)) hh)) z w hz1 hz2 hw1 hw2

/-- The construction forbids ordinary triangles as subgraphs. -/
theorem Data.free_three (d : Data F A B C M) (h : d.Valid) :
    (SimpleGraph.cycleGraph 3).Free d.graph := by
  rintro ⟨f⟩
  exact d.no_triangle h (f 0) (f 1) (f 2) ⟨
    f.toHom.map_adj (by decide), f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩

/-- The construction forbids ordinary four-cycles as subgraphs. -/
theorem Data.free_four (d : Data F A B C M) (h : d.Valid) :
    (SimpleGraph.cycleGraph 4).Free d.graph := by
  rintro ⟨f⟩
  have hne : f 0 ≠ f 2 := fun he => (by decide : (0 : Fin 4) ≠ 2) (f.injective he)
  have he := d.common_neighbor_unique h hne
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1))
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 0 3))
    (f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective he)

end Erdos573.Affine

namespace Erdos573.EdgeCounting

abbrev Vertex (F A B C : Type*) := (A × F) ⊕ ((B × F) ⊕ (C × F))

variable {F A B C : Type*}

abbrev Kept (r : B → C → Prop) := {bc : B × C // r bc.1 bc.2}

abbrev EdgeCode (r : B → C → Prop) :=
  ((A × B) × F) ⊕ (((A × C) × F) ⊕ (Kept r × F))

def encode (r : B → C → Prop)
    (ab : A → B → F → F) (ac : A → C → F → F)
    (bc : B → C → F → F) :
    EdgeCode (F := F) (A := A) r → Sym2 (Vertex F A B C)
  | .inl ((a,b),x) => s(.inl (a,x), .inr (.inl (b,ab a b x)))
  | .inr (.inl ((a,c),x)) => s(.inl (a,x), .inr (.inr (c,ac a c x)))
  | .inr (.inr (p,y)) => s(.inr (.inl (p.1.1,y)), .inr (.inr (p.1.2,bc p.1.1 p.1.2 y)))

theorem encode_injective (r : B → C → Prop)
    (ab : A → B → F → F) (ac : A → C → F → F)
    (bc : B → C → F → F) :
    Function.Injective (encode r ab ac bc) := by
  intro u v huv
  rcases u with ⟨⟨a,b⟩,x⟩ | (⟨⟨a,c⟩,x⟩ | ⟨p,y⟩) <;>
    rcases v with ⟨⟨a',b'⟩,x'⟩ | (⟨⟨a',c'⟩,x'⟩ | ⟨p',y'⟩) <;>
    simp only [encode, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq, and_false, false_and,
      or_false] at huv
  · rcases huv with ⟨⟨rfl,rfl⟩,rfl,_⟩
    rfl
  · rcases huv with ⟨⟨rfl,rfl⟩,rfl,_⟩
    rfl
  · rcases huv with ⟨⟨hp,hy⟩,hc,_⟩
    have hpp : p = p' := by
      apply Subtype.ext
      exact Prod.ext hp hc
    cases hpp
    cases hy
    rfl

open scoped Classical in
theorem card_edges_lower_bound
    [Fintype F] [Fintype A] [Fintype B] [Fintype C]
    (G : SimpleGraph (Vertex F A B C))
    (r : B → C → Prop)
    (ab : A → B → F → F) (ac : A → C → F → F)
    (bc : B → C → F → F)
    (hab : ∀ a b x, G.Adj (.inl (a,x)) (.inr (.inl (b,ab a b x))))
    (hac : ∀ a c x, G.Adj (.inl (a,x)) (.inr (.inr (c,ac a c x))))
    (hbc : ∀ (p : Kept r) y,
      G.Adj (.inr (.inl (p.1.1,y))) (.inr (.inr (p.1.2,bc p.1.1 p.1.2 y)))) :
    Fintype.card F * (Fintype.card A * (Fintype.card B + Fintype.card C) +
      Fintype.card (Kept r)) ≤ G.edgeFinset.card := by
  classical
  let e : EdgeCode (F := F) (A := A) r → G.edgeSet := fun u =>
    ⟨encode r ab ac bc u, by
      rcases u with ⟨⟨a,b⟩,x⟩ | (⟨⟨a,c⟩,x⟩ | ⟨p,y⟩)
      · exact hab a b x
      · exact hac a c x
      · exact hbc p y⟩
  have he : Function.Injective e := by
    intro u v huv
    exact encode_injective r ab ac bc (congrArg Subtype.val huv)
  have hc := Fintype.card_le_of_injective e he
  rw [SimpleGraph.card_edgeSet] at hc
  simpa [EdgeCode, Fintype.card_sum, Fintype.card_prod, Nat.mul_add,
    Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
    Nat.add_assoc] using hc

end Erdos573.EdgeCounting

namespace Erdos573.Construction

open scoped Erdos573
attribute [local simp] functional_algebraMap coordinate_functional

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {F : Type*} [Field F] [Algebra PrimeField F]
variable (ℓ : F →ₗ[PrimeField] PrimeField) (hℓ : ℓ 1 = 1)

def GoodLabel (i : PrimeField) : Prop := i.val = 0 ∨ 10 < i.val

scoped instance (priority := 10000) goodLabelDecidable : DecidablePred GoodLabel :=
  fun i => inferInstanceAs (Decidable (i.val = 0 ∨ 10 < i.val))

abbrev GoodLabels := {i : PrimeField // GoodLabel i}

theorem goodLabels_card : Fintype.card GoodLabels = 649 := by decide

abbrev Kernel := LinearMap.ker ℓ
abbrev RootBase := {r : F // GoodLabel (ℓ r)}

def zeroRoot : RootBase ℓ := ⟨0, by simp [GoodLabel]⟩

abbrev Root := {r : RootBase ℓ // r ≠ zeroRoot ℓ}

abbrev LeafCoordinate := Fin 7 × Kernel ℓ
abbrev Leaf := Fin 47 × LeafCoordinate ℓ

def rootReciprocal (a : Root ℓ) : F := a.1.1
def rootSlope (a : Root ℓ) : F := (rootReciprocal ℓ a)⁻¹

def leafValue (v : LeafCoordinate ℓ) : F := coordinate ℓ (label v.1) v.2
def μ (m : Fin 47) : F := algebraMap PrimeField F (multiplier m)

def positiveSlope (v : Leaf ℓ) : F := (μ v.1 * leafValue ℓ v.2)⁻¹
def negativeSlope (v : Leaf ℓ) : F := -(μ v.1 * leafValue ℓ v.2)⁻¹

def keep (v w : Leaf ℓ) : Prop := v.2.1.val + w.2.1.val ≤ 8

include hℓ in
noncomputable def goodEquiv : RootBase ℓ ≃ GoodLabels × Kernel ℓ where
  toFun r := (⟨ℓ r.1, r.2⟩, (coordinateEquiv ℓ hℓ r.1).2)
  invFun z := ⟨coordinate ℓ z.1.1 z.2, by
    simpa only [coordinate_functional ℓ hℓ] using z.1.2⟩
  left_inv r := by
    apply Subtype.ext
    exact (coordinateEquiv ℓ hℓ).left_inv r.1
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      exact coordinate_functional ℓ hℓ _ _
    · apply Subtype.ext
      change coordinate ℓ z.1.1 z.2 -
        algebraMap PrimeField F (ℓ (coordinate ℓ z.1.1 z.2)) = z.2.1
      rw [coordinate_functional ℓ hℓ]
      simp [coordinate]

include hℓ in
open scoped Classical in
theorem root_card [Fintype F] :
    Fintype.card (Root ℓ) = 649 * Fintype.card (Kernel ℓ) - 1 := by
  have hb : Fintype.card (RootBase ℓ) = 649 * Fintype.card (Kernel ℓ) := by
    simpa [goodLabels_card] using Fintype.card_congr (goodEquiv ℓ hℓ)
  change Fintype.card {r : RootBase ℓ // ¬ r = zeroRoot ℓ} = _
  rw [Fintype.card_subtype_compl]
  simp [hb]

theorem rootReciprocal_nonzero (a : Root ℓ) : rootReciprocal ℓ a ≠ 0 := by
  intro h
  apply a.property
  exact Subtype.ext h

theorem rootSlope_injective : Function.Injective (rootSlope ℓ) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact inv_injective h

theorem μ_nonzero (m : Fin 47) : (μ m : F) ≠ 0 := by
  simp [μ, multiplier_nonzero]

include hℓ in
@[local simp] theorem leafValue_functional (v : LeafCoordinate ℓ) :
    ℓ (leafValue ℓ v) = label v.1 := coordinate_functional ℓ hℓ _ _

include hℓ in
theorem leafValue_nonzero (v : LeafCoordinate ℓ) : leafValue ℓ v ≠ 0 := by
  intro h
  have := congrArg ℓ h
  simp only [leafValue_functional ℓ hℓ, map_zero] at this
  exact label_nonzero v.1 this

@[local simp] theorem μ_mul_functional (m : Fin 47) (v : F) :
    ℓ ((μ m : F) * v) = multiplier m * ℓ v := by
  simpa [μ, Algebra.smul_def] using ℓ.map_smul (multiplier m) v

include hℓ in
theorem leafProduct_injective :
    Function.Injective (fun v : Leaf ℓ => (μ v.1 : F) * leafValue ℓ v.2) := by
  intro v w h
  have hs := congrArg ℓ h
  simp only [μ_mul_functional, leafValue_functional ℓ hℓ] at hs
  have hij : (v.1, v.2.1) = (w.1, w.2.1) := positive_labels_injective hs
  have hm : v.1 = w.1 := congrArg (fun x : Fin 47 × Fin 7 => x.1) hij
  have hi : v.2.1 = w.2.1 := congrArg (fun x : Fin 47 × Fin 7 => x.2) hij
  apply Prod.ext hm
  apply Prod.ext hi
  apply Subtype.ext
  have hv : leafValue ℓ v.2 = leafValue ℓ w.2 := by
    dsimp only at h
    rw [hm] at h
    exact mul_left_cancel₀ (μ_nonzero w.1) h
  dsimp [leafValue, coordinate] at hv
  rw [hi] at hv
  exact add_left_cancel hv

include hℓ in
theorem positiveSlope_injective : Function.Injective (positiveSlope ℓ) := by
  intro v w h
  exact leafProduct_injective ℓ hℓ (inv_injective h)

include hℓ in
theorem negativeSlope_injective : Function.Injective (negativeSlope ℓ) := by
  intro v w h
  exact leafProduct_injective ℓ hℓ (inv_injective (neg_injective h))

include hℓ in
theorem slopes_disjoint (v w : Leaf ℓ) : positiveSlope ℓ v ≠ negativeSlope ℓ w := by
  intro h
  have hp : (μ v.1 : F) * leafValue ℓ v.2 = -(μ w.1 * leafValue ℓ w.2) := by
    simpa [positiveSlope, negativeSlope] using congrArg Inv.inv h
  have hs := congrArg ℓ hp
  simp only [map_neg, μ_mul_functional, leafValue_functional ℓ hℓ] at hs
  exact positive_ne_negative _ _ _ _ hs

theorem label_value (i : Fin 7) : (label i).val = i.val + 1 := by
  fin_cases i <;> decide

theorem label_sum_value (i j : Fin 7) : (label i + label j).val = i.val + j.val + 2 := by
  fin_cases i <;> fin_cases j <;> decide

theorem label_not_good (i : Fin 7) : ¬GoodLabel (label i) := by
  simp only [GoodLabel, label_value]
  have := i.isLt
  omega

theorem coefficient_times_positive (v : Leaf ℓ) :
    (μ v.1 : F) * positiveSlope ℓ v = (leafValue ℓ v.2)⁻¹ := by
  simp only [positiveSlope, mul_inv_rev]
  calc
    μ v.1 * ((leafValue ℓ v.2)⁻¹ * (μ v.1)⁻¹) =
      (leafValue ℓ v.2)⁻¹ * (μ v.1 * (μ v.1)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (μ_nonzero v.1), mul_one]

include hℓ in
theorem root_ne_positive (a : Root ℓ) (v : Leaf ℓ) :
    rootSlope ℓ a ≠ μ v.1 * positiveSlope ℓ v := by
  intro h
  rw [coefficient_times_positive ℓ] at h
  have heq : rootReciprocal ℓ a = leafValue ℓ v.2 := inv_injective h
  have hg := a.1.2
  change GoodLabel (ℓ (rootReciprocal ℓ a)) at hg
  rw [heq, leafValue_functional ℓ hℓ] at hg
  exact label_not_good v.2.1 hg

include hℓ in
theorem root_ne_negative (a : Root ℓ) (v : Leaf ℓ) :
    rootSlope ℓ a ≠ -(μ v.1 : F) * negativeSlope ℓ v := by
  simpa only [negativeSlope, positiveSlope, neg_mul_neg] using root_ne_positive ℓ hℓ a v

theorem reciprocal_triangle {F : Type*} [Field F] (r m v w : F)
    (hr : r ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : r⁻¹ * (-(m*w)⁻¹ - (m*v)⁻¹) =
      m * (m*v)⁻¹ * (-(m*w)⁻¹)) : r = v + w := by
  field_simp [hr, hm, hv, hw] at h
  linear_combination h

include hℓ in
theorem triangle_excluded (a : Root ℓ) (v w : Leaf ℓ)
    (hm : v.1 = w.1) (hk : keep ℓ v w) :
    rootSlope ℓ a * (negativeSlope ℓ w - positiveSlope ℓ v) ≠
      μ v.1 * positiveSlope ℓ v * negativeSlope ℓ w := by
  intro h
  have hrec : rootReciprocal ℓ a = leafValue ℓ v.2 + leafValue ℓ w.2 := by
    apply reciprocal_triangle (rootReciprocal ℓ a) (μ v.1)
      (leafValue ℓ v.2) (leafValue ℓ w.2)
      (rootReciprocal_nonzero ℓ a) (μ_nonzero v.1)
      (leafValue_nonzero ℓ hℓ _) (leafValue_nonzero ℓ hℓ _)
    simpa only [rootSlope, positiveSlope, negativeSlope, hm] using h
  have hs := congrArg ℓ hrec
  simp only [map_add, leafValue_functional ℓ hℓ] at hs
  have hg := a.1.2
  change GoodLabel (ℓ (rootReciprocal ℓ a)) at hg
  rw [hs] at hg
  simp only [GoodLabel, label_sum_value] at hg
  dsimp [keep] at hk
  omega

def data : Affine.Data F (Root ℓ) (Leaf ℓ) (Leaf ℓ) (Fin 47) where
  a := rootSlope ℓ
  b := positiveSlope ℓ
  c := negativeSlope ℓ
  groupB := Prod.fst
  groupC := Prod.fst
  coefficient := μ
  keep := keep ℓ

include hℓ in
theorem data_valid : (data ℓ).Valid where
  injective_a := rootSlope_injective ℓ
  injective_b := positiveSlope_injective ℓ hℓ
  injective_c := negativeSlope_injective ℓ hℓ
  disjoint_bc := slopes_disjoint ℓ hℓ
  coefficient_ne_zero := μ_nonzero
  root_ne_pos := root_ne_positive ℓ hℓ
  root_ne_neg := root_ne_negative ℓ hℓ
  triangle := triangle_excluded ℓ hℓ

abbrev Kept := {vw : Leaf ℓ × Leaf ℓ // vw.1.1 = vw.2.1 ∧ keep ℓ vw.1 vw.2}

def keptEquiv : Kept ℓ ≃ Fin 47 × AllowedPair × (Kernel ℓ × Kernel ℓ) where
  toFun p :=
    (p.1.1.1, ⟨(p.1.1.2.1, p.1.2.2.1), p.2.2⟩, p.1.1.2.2, p.1.2.2.2)
  invFun z :=
    ⟨((z.1, (z.2.1.1.1, z.2.2.1)), (z.1, (z.2.1.1.2, z.2.2.2))), rfl, z.2.1.2⟩
  left_inv p := by
    rcases p with ⟨⟨⟨m, i, k⟩, ⟨n, j, l⟩⟩, hm, hk⟩
    cases hm
    rfl
  right_inv z := by
    rcases z with ⟨m, ⟨⟨i, j⟩, hij⟩, k, l⟩
    rfl

open scoped Classical in
theorem leaf_card [Fintype F] :
    Fintype.card (Leaf ℓ) = 329 * Fintype.card (Kernel ℓ) := by
  simp only [Leaf, LeafCoordinate, Fintype.card_prod, Fintype.card_fin]
  omega

open scoped Classical in
theorem kept_card [Fintype F] :
    Fintype.card (Kept ℓ) = 1833 * Fintype.card (Kernel ℓ) ^ 2 := by
  rw [Fintype.card_congr (keptEquiv ℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin, allowedPair_card]
  ring

open scoped Classical in
include hℓ in
theorem vertex_card [Fintype F] :
    Fintype.card (Affine.Vertex F (Root ℓ) (Leaf ℓ) (Leaf ℓ)) =
      Fintype.card F * (1307 * Fintype.card (Kernel ℓ) - 1) := by
  have ht : 1 ≤ Fintype.card (Kernel ℓ) := Fintype.card_pos
  simp only [Affine.Vertex, Fintype.card_sum, Fintype.card_prod,
    root_card ℓ hℓ, leaf_card ℓ]
  have heq : (649 * Fintype.card (Kernel ℓ) - 1) +
      (329 * Fintype.card (Kernel ℓ) + 329 * Fintype.card (Kernel ℓ)) =
        1307 * Fintype.card (Kernel ℓ) - 1 := by omega
  nlinarith

theorem count_identity (t : ℕ) (ht : 1 ≤ t) :
    (649 * t - 1) * (658 * t) + 1833 * t ^ 2 = t * (428875 * t - 658) := by
  have h₁ : 1 ≤ 649 * t := by omega
  have h₂ : 658 ≤ 428875 * t := by omega
  apply (Nat.cast_inj (R := ℤ)).mp
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂]
  ring

open scoped Classical in
include hℓ in
theorem edge_lower_bound [Fintype F] :
    Fintype.card F * Fintype.card (Kernel ℓ) *
      (428875 * Fintype.card (Kernel ℓ) - 658) ≤ (data ℓ).graph.edgeFinset.card := by
  have hb := EdgeCounting.card_edges_lower_bound (data ℓ).graph
    (fun v w : Leaf ℓ => v.1 = w.1 ∧ keep ℓ v w)
    (fun a v x => x + rootSlope ℓ a * positiveSlope ℓ v)
    (fun a v x => x + rootSlope ℓ a * negativeSlope ℓ v)
    (fun v w y => y + μ v.1 * positiveSlope ℓ v * negativeSlope ℓ w)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun p _ => ⟨p.2.1, p.2.2, rfl⟩)
  have ht : 1 ≤ Fintype.card (Kernel ℓ) := Fintype.card_pos
  simp only [← Nat.card_eq_fintype_card] at hb
  simp only [Nat.card_eq_fintype_card] at hb
  change Fintype.card F * (Fintype.card (Root ℓ) *
      (Fintype.card (Leaf ℓ) + Fintype.card (Leaf ℓ)) +
      Fintype.card (Kept ℓ)) ≤ _ at hb
  rw [root_card ℓ hℓ, leaf_card ℓ, kept_card ℓ] at hb
  have hsum : 329 * Fintype.card (Kernel ℓ) + 329 * Fintype.card (Kernel ℓ) =
      658 * Fintype.card (Kernel ℓ) := by omega
  rw [hsum, count_identity _ ht] at hb
  simpa only [mul_assoc] using hb

end Erdos573.Construction

/-
The exact-count asymptotic obstruction for the Erdős 573 construction.
The graph and finite-field counting arguments above supply the lower bounds.
This section uses only those lower bounds on the ordinary extremal
number, without assuming any analytic conclusion.
-/

open scoped Topology

namespace Erdos573.Asymptotic

def constructionOrder (h : ℕ) : ℕ :=
  659 * (659 ^ h) * (1307 * (659 ^ h) - 1)

def constructionEdges (h : ℕ) : ℕ :=
  659 * (659 ^ h) ^ 2 * (428875 * (659 ^ h) - 658)

lemma scale_one_le (h : ℕ) : 1 ≤ 659 ^ h := by
  have hpos : 0 < 659 ^ h := by positivity
  omega

lemma order_cast (h : ℕ) :
    (constructionOrder h : ℝ) =
      659 * (659 : ℝ) ^ h * (1307 * (659 : ℝ) ^ h - 1) := by
  have hsub : 1 ≤ 1307 * (659 ^ h) := by
    have := scale_one_le h
    omega
  simp [constructionOrder, Nat.cast_sub hsub]

lemma edges_cast (h : ℕ) :
    (constructionEdges h : ℝ) =
      659 * ((659 : ℝ) ^ h) ^ 2 * (428875 * (659 : ℝ) ^ h - 658) := by
  have hsub : 658 ≤ 428875 * (659 ^ h) := by
    have := scale_one_le h
    omega
  simp [constructionEdges, Nat.cast_sub hsub]

lemma order_ge_index (h : ℕ) : h ≤ constructionOrder h := by
  have ht : h < 659 ^ h := Nat.lt_pow_self (by norm_num)
  have ht1 := scale_one_le h
  have hf : 1 ≤ 1307 * (659 ^ h) - 1 := by omega
  have hmul : 659 ^ h ≤ constructionOrder h := by
    unfold constructionOrder
    calc
      659 ^ h ≤ 659 * (659 ^ h) := by omega
      _ ≤ 659 * (659 ^ h) * (1307 * (659 ^ h) - 1) :=
        Nat.le_mul_of_pos_right _ hf
  omega

/-- A positive rational margin, proved by expanding around the first
extension-field size used in the final contradiction. -/
lemma strict_density_gap (t : ℝ) (ht : 659 ≤ t) :
    (25001 : ℝ) ^ 2 * (659 * t * (1307 * t - 1)) ^ 3 <
      8 * (25000 : ℝ) ^ 2 * (659 * t ^ 2 * (428875 * t - 658)) ^ 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hu : 0 ≤ t - 659 := sub_nonneg.mpr ht
  have ident :
      8 * (25000 : ℝ) ^ 2 * (659 * t ^ 2 * (428875 * t - 658)) ^ 2 -
        (25001 : ℝ) ^ 2 * (659 * t * (1307 * t - 1)) ^ 3 =
      659 ^ 2 * t ^ 3 *
        (9590464491079063 * (t - 659) ^ 3 +
         18249274833279165824 * (t - 659) ^ 2 +
         11557675251039946345984 * (t - 659) +
         2435901006423979158926848) := by
    ring
  have hpos : 0 < 659 ^ 2 * t ^ 3 *
        (9590464491079063 * (t - 659) ^ 3 +
         18249274833279165824 * (t - 659) ^ 2 +
         11557675251039946345984 * (t - 659) +
         2435901006423979158926848) := by
    positivity
  linarith

lemma benchmark_square (n : ℕ) :
    (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 / 8 := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- Any extremal function dominating every graph in the constructed family
fails the exact leading asymptotic proposed in Erdős Problem 573. -/
theorem not_isEquivalent_of_dominates (f : ℕ → ℕ)
    (hf : ∀ h, constructionEdges h ≤ f (constructionOrder h)) :
    ¬ ((fun n : ℕ => (f n : ℝ)) ~[atTop]
      (fun n : ℕ => ((n : ℝ) / 2) ^ (3 / 2 : ℝ))) := by
  intro hequiv
  have hz : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have hratio : Tendsto
      (fun n : ℕ => (f n : ℝ) / (((n : ℝ) / 2) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hz).mp hequiv
  have hu : ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) / (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) <
        (25001 : ℝ) / 25000 :=
    hratio.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let h : ℕ := N + 1
  have hh : 0 < h := by dsimp [h]; omega
  have hnN : N ≤ constructionOrder h := by
    have := order_ge_index h
    dsimp [h] at *
    omega
  have hn0 : 0 < constructionOrder h := by
    have := order_ge_index h
    omega
  have hn0r : (0 : ℝ) < constructionOrder h := by exact_mod_cast hn0
  have hbench : 0 < (((constructionOrder h : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hupper :
      (f (constructionOrder h) : ℝ) <
      (25001 : ℝ) / 25000 *
        ((((constructionOrder h : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ)) :=
    (div_lt_iff₀ hbench).mp (hN (constructionOrder h) hnN)
  have hlower :
      (constructionEdges h : ℝ) ≤ (f (constructionOrder h) : ℝ) := by
    exact_mod_cast hf h
  have hlinear : 25000 * (constructionEdges h : ℝ) <
      25001 * ((((constructionOrder h : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ)) := by
    linarith
  have hsum : 0 < 25001 * ((((constructionOrder h : ℕ) : ℝ) / 2) ^
      (3 / 2 : ℝ)) + 25000 * (constructionEdges h : ℝ) := by
    positivity
  have hsquares :
      (25000 : ℝ) ^ 2 * (constructionEdges h : ℝ) ^ 2 <
      (25001 : ℝ) ^ 2 *
        (((((constructionOrder h : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ)) ^ 2) := by
    have hp := mul_pos (sub_pos.mpr hlinear) hsum
    nlinarith [hp]
  rw [benchmark_square] at hsquares
  have ht : (659 : ℝ) ≤ (659 : ℝ) ^ h := by
    exact_mod_cast (Nat.le_pow hh : 659 ≤ 659 ^ h)
  have hgap := strict_density_gap ((659 : ℝ) ^ h) ht
  rw [← order_cast, ← edges_cast] at hgap
  nlinarith

end Erdos573.Asymptotic

/-
# Disproof of the leading asymptotic in Erdős Problem 573

The extremal number below is the maximum over all finite simple graphs
with neither an ordinary triangle nor an ordinary four-cycle.
The construction uses the affine equations credited to Lv, Lu and Fang
(Electronic Journal of Combinatorics 29(4), 2022, P4.44), together with the
shared-root reciprocal-label partition formalized above.
-/

namespace Erdos573

open scoped Erdos573 Erdos573.Construction

open scoped Classical in
theorem edges_le_cycleExtremalNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (h₃ : (cycleGraph 3).Free G) (h₄ : (cycleGraph 4).Free G) :
    G.edgeFinset.card ≤ cycleExtremalNumber {3, 4} (Fintype.card V) := by
  classical
  let H := G.overFin rfl
  have i : G ≃g H := G.overFinIso rfl
  have hH₃ : (cycleGraph 3).Free H := (free_congr .refl i).mp h₃
  have hH₄ : (cycleGraph 4).Free H := (free_congr .refl i).mp h₄
  rw [i.card_edgeFinset_eq, cycleExtremalNumber]
  apply Finset.le_sup (b := H) (f := fun H : SimpleGraph (Fin (Fintype.card V)) =>
    H.edgeFinset.card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro k hk
  rcases (show k = 3 ∨ k = 4 by simpa using hk) with rfl | rfl
  · exact hH₃
  · exact hH₄

open scoped Classical in
theorem constructed_graph_lower_bound (h : ℕ) :
    Asymptotic.constructionEdges h ≤
      cycleExtremalNumber {3, 4} (Asymptotic.constructionOrder h) := by
  let F := GaloisField 659 (h + 1)
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨ℓ, hℓ⟩ := exists_normalized_functional (P := PrimeField) (F := F)
  have hF : Fintype.card F = 659 ^ (h + 1) := by
    simpa only [Nat.card_eq_fintype_card] using
      GaloisField.card 659 (h + 1) (by omega)
  have hK : Fintype.card (Construction.Kernel ℓ) = 659 ^ h := by
    have heq := cardinal_coordinate ℓ hℓ
    rw [hF, ZMod.card, pow_succ] at heq
    nlinarith
  let d := Construction.data ℓ
  let G := d.graph
  have hG₃ : (cycleGraph 3).Free G := d.free_three (Construction.data_valid ℓ hℓ)
  have hG₄ : (cycleGraph 4).Free G := d.free_four (Construction.data_valid ℓ hℓ)
  have hN : Fintype.card (Affine.Vertex F (Construction.Root ℓ)
      (Construction.Leaf ℓ) (Construction.Leaf ℓ)) = Asymptotic.constructionOrder h := by
    rw [Construction.vertex_card ℓ hℓ, hF, hK]
    simp only [Asymptotic.constructionOrder, pow_succ]
    ring
  have hE : Asymptotic.constructionEdges h ≤ G.edgeFinset.card := by
    have hb := Construction.edge_lower_bound ℓ hℓ
    rw [hF, hK] at hb
    dsimp [G, d]
    convert hb using 1
    simp only [Asymptotic.constructionEdges, pow_succ]
    ring
  have hm := edges_le_cycleExtremalNumber G hG₃ hG₄
  rw [hN] at hm
  exact hE.trans hm

end Erdos573

end Erdos573DisproofHelpers

namespace Erdos573

/--
Is it true that
$$\mathrm{ex}(n;\{C_3,C_4\})\sim (n/2)^{3/2}?$$

A problem of Erdős and Simonovits. This problem is asking whether the threshold is the same as
for forbidding $C_4$ and all odd cycles (see `erdos_573.variants.kst`) if one only forbids the odd
cycle of length $3$. See also [574] for the general case, and [765] for $\mathrm{ex}(n;C_4)$.

This problem is #48 in Extremal Graph Theory in the graphs problem collection.

Disproved by Howe, Huffman, Kohlmeyer, and Kruer [HHKK26].
-/
@[category research solved, question, AMS 5]
theorem erdos_573 :
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) :=
  Asymptotic.not_isEquivalent_of_dominates
    (cycleExtremalNumber {3, 4}) constructed_graph_lower_bound

/--
Erdős and Simonovits [ErSi82] proved that
$$\mathrm{ex}(n;\{C_4,C_5\})=(n/2)^{3/2}+O(n).$$

The source writes an equality; only the upper bound is stated here.
-/
@[category research solved, AMS 5]
theorem erdos_573.variants.c4_c5 :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (cycleExtremalNumber {4, 5} n : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) + C * n := by
  sorry

/--
Kővári, Sós, and Turán [KST54] proved that the extremal number of edges for containing either
$C_4$ or an odd cycle of any length is $\sim (n/2)^{3/2}$, that is,
$$\mathrm{ex}(n;\{C_4, C_3, C_5, C_7, \ldots\})\sim (n/2)^{3/2}.$$
Equivalently, the maximum number of edges of a bipartite $C_4$-free graph on $n$ vertices is
$\sim (n/2)^{3/2}$. The attribution follows erdosproblems.com; the matching lower bound comes from
finite-geometry constructions.
-/
@[category research solved, AMS 5]
theorem erdos_573.variants.kst :
    (fun n : ℕ ↦ (cycleExtremalNumber ({4} ∪ {k | Odd k ∧ 3 ≤ k}) n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) := by
  sorry

end Erdos573
