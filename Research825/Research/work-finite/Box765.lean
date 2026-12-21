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
import Std

/-! Three-dimensional counterexample to Rotgé–Tenenbaum uniqueness.
The volume and minimizers are due to Robert Smith (2026). This file independently
checks the finite certificate, using only natural numbers and the Lean kernel.
The mathematical translation to the general Fin-indexed formulation is in README.md.
-/
namespace Box765

def V : Nat := 3232819590
def M : Nat := 6644911

def area (a b c : Nat) := a*b + a*c + b*c

def valid (a b c : Nat) : Prop := 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a*b*c = V

def checkB (a b : Nat) : Bool :=
  if V % (a*b) = 0 then decide (M ≤ area a b (V / (a*b))) else true

def candidates : List Nat :=
  [490, 507, 539, 546, 637, 686, 715, 735, 770, 845, 858, 910, 1001, 1014, 1029,
   1078, 1155, 1183, 1274, 1365, 1430, 1470, 1617, 1690, 1715, 1859, 1911, 2002,
   2058, 2145, 2197, 2310, 2366, 2535]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem sieve : (List.range 2580).filter (fun a => decide (480 ≤ a ∧ V % a = 0)) =
    candidates := by decide +kernel

theorem mem {a : Nat} (ha : 480 ≤ a) (hb : a < 2580) (hd : a ∣ V) : a ∈ candidates := by
  rw [← sieve, List.mem_filter, List.mem_range]
  exact ⟨hb, decide_eq_true ⟨ha, Nat.mod_eq_zero_of_dvd hd⟩⟩

set_option maxHeartbeats 3000000 in
theorem certificate : candidates.all (fun a => candidates.all (checkB a)) = true := by
  decide +kernel

theorem lower_bound {a b c : Nat} (h : valid a b c) : M ≤ area a b c := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  by_cases hmin : M ≤ area a b c
  · exact hmin
  have hsmall : b*c < M := by unfold area at hmin; omega
  have ha480 : 480 ≤ a := by
    apply Decidable.byContradiction
    intro ht
    have hu := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_not_ge ht)) (Nat.le_of_lt hsmall)
    rw [← Nat.mul_assoc, he] at hu
    exact (by decide : ¬ V ≤ 480*M) hu
  have hb2580 : b < 2580 := by
    apply Nat.lt_of_not_ge
    intro ht
    have hu := Nat.mul_le_mul ht (Nat.le_trans ht hbc)
    exact (by decide : ¬ 2580*2580 < M) (Nat.lt_of_le_of_lt hu hsmall)
  have a_mem := mem ha480 (Nat.lt_of_le_of_lt hab hb2580) (show a ∣ V from
    ⟨b*c, by rw [← Nat.mul_assoc, he]⟩)
  have b_mem := mem (Nat.le_trans ha480 hab) hb2580 (show b ∣ V from
    ⟨a*c, by rw [← Nat.mul_assoc, Nat.mul_comm b a, he]⟩)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp certificate a a_mem) b b_mem
  have hdiv : V % (a*b) = 0 := Nat.mod_eq_zero_of_dvd ⟨c, he.symm⟩
  have hq : V / (a*b) = c := Nat.div_eq_of_eq_mul_right
    (Nat.mul_pos ha (Nat.lt_of_lt_of_le ha hab)) he.symm
  simpa only [checkB, hdiv, if_true, hq, decide_eq_true_eq] using ok

def minimal (a b c : Nat) : Prop :=
  valid a b c ∧ ∀ x y z : Nat, valid x y z → area a b c ≤ area x y z

theorem two_minima : minimal 1183 1617 1690 ∧ minimal 1274 1365 1859 ∧
    (1183, 1617, 1690) ≠ (1274, 1365, 1859) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by decide⟩
  · unfold valid V; decide
  · intro x y z h; exact lower_bound h
  · unfold valid V; decide
  · intro x y z h; exact lower_bound h

theorem refutation : ¬ (∀ a b c x y z, minimal a b c → minimal x y z →
    (a,b,c) = (x,y,z)) := by
  obtain ⟨h₁,h₂,hne⟩ := two_minima
  intro h
  exact hne (h _ _ _ _ _ _ h₁ h₂)

/-- Original tuple type specialized to the witness volume and dimension. -/
abbrev T := Fin 3 → Fin (V + 1)

def admissible (d : T) : Prop :=
  (∀ i, 0 < (d i : Nat)) ∧ (∀ i j, i ≤ j → d i ≤ d j) ∧
  (d 0 : Nat) * d 1 * d 2 = V

def halfSurface (d : T) : Nat :=
  (d 1 : Nat) * d 2 + (d 0 : Nat) * d 2 + (d 0 : Nat) * d 1

def optimizer (d : T) : Prop :=
  admissible d ∧ ∀ e : T, admissible e → halfSurface d ≤ halfSurface e

def d₁ (i : Fin 3) : Fin (V + 1) := if i=0 then 1183 else if i=1 then 1617 else 1690
def d₂ (i : Fin 3) : Fin (V + 1) := if i=0 then 1274 else if i=1 then 1365 else 1859

theorem min_surface (d : T) (h : admissible d) : M ≤ halfSurface d := by
  obtain ⟨hp, ho, hm⟩ := h
  have v : valid (d 0) (d 1) (d 2) :=
    ⟨hp 0, ho 0 1 (by decide), ho 1 2 (by decide), hm⟩
  have hl := lower_bound v
  unfold area at hl
  unfold halfSurface
  omega

theorem refutation_fin : ¬ ∃ d : T, optimizer d ∧ ∀ e : T, optimizer e → e = d := by
  have m₁ : optimizer d₁ := by
    refine ⟨?_, ?_⟩
    · unfold admissible; decide +kernel
    · exact min_surface
  have m₂ : optimizer d₂ := by
    refine ⟨?_, ?_⟩
    · unfold admissible; decide +kernel
    · exact min_surface
  rintro ⟨d, _, hu⟩
  have h := congrFun ((hu d₁ m₁).trans (hu d₂ m₂).symm) 0
  exact (by decide : d₁ 0 ≠ d₂ 0) h

#print axioms Box765.refutation
#print axioms Box765.refutation_fin
end Box765
