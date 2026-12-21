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

namespace Mixed53

def geom (p : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => geom p k + p^(k+1)

def value : List (Nat × Nat) → Nat
  | [] => 1
  | (p,k)::s => p^k * value s

def factorSum : List (Nat × Nat) → Nat
  | [] => 1
  | (p,k)::s => geom p k * factorSum s

def AllOdd (s : List (Nat × Nat)) := ∀ x ∈ s, x.1 % 2 = 1

theorem powOdd (p k : Nat) (hp : p % 2 = 1) : p^k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

theorem geomOdd (p k : Nat) (hp : p % 2 = 1) :
    geom p k % 2 = 1 ↔ k % 2 = 0 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom, Nat.add_mod, powOdd p _ hp]
    omega

theorem geomTwo (k : Nat) : geom 2 k + 1 = 2^k * 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geom, Nat.pow_succ]; omega

theorem splitOdd {x y : Nat} (h : x*y % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  rw [Nat.mul_mod] at h
  by_cases hx : x % 2 = 0
  · rw [hx, Nat.zero_mul] at h
    contradiction
  by_cases hy : y % 2 = 0
  · rw [hy, Nat.mul_zero] at h
    contradiction
  omega

theorem square {s : List (Nat × Nat)} (h : AllOdd s) (odd : factorSum s % 2 = 1) :
    ∃ u, value s = u*u := by
  induction s with
  | nil => exact ⟨1,rfl⟩
  | cons x s ih =>
    obtain ⟨p,k⟩ := x
    rw [factorSum] at odd
    obtain ⟨head,tail⟩ := splitOdd odd
    have pe : p % 2 = 1 := h (p,k) (by simp)
    have ke := (geomOdd p k pe).mp head
    obtain ⟨u,hu⟩ := ih (fun z hz => h z (by simp [hz])) tail
    refine ⟨p^(k/2)*u, ?_⟩
    rw [value, hu, Nat.mul_mul_mul_comm (p^(k/2)) u, ← Nat.pow_add]
    rw [show k/2 + k/2 = k by omega]

/-- A representation with the powers of two separated from the odd factors. -/
structure Pair (k : Nat) (s t : List (Nat × Nat)) : Prop where
  left : AllOdd s
  right : AllOdd t
  odd : (2^k * value s + value t) % 2 = 1
  eqA : geom 2 k * factorSum s = 2^k * value s + value t
  eqB : factorSum t = 2^k * value s + value t

variable {k : Nat} {s t : List (Nat × Nat)}

theorem structureOfPair (h : Pair k s t) :
    ∃ u v, value s = u*u ∧ value t = v*v ∧ geom 2 k ∣ u*u + 2*(v*v) := by
  have a := h.odd
  have b := h.odd
  rw [← h.eqA] at a
  rw [← h.eqB] at b
  obtain ⟨u,hu⟩ := square h.left (splitOdd a).2
  obtain ⟨v,hv⟩ := square h.right b
  refine ⟨u,v,hu,hv,?_⟩
  have e := congrArg (fun z : Nat => z*2) h.eqA
  change geom 2 k * factorSum s * 2 = (2^k * value s + value t) * 2 at e
  rw [Nat.add_mul, Nat.mul_right_comm (2^k), ← geomTwo, Nat.add_mul,
      Nat.one_mul, hu, hv, Nat.mul_comm (v*v), Nat.mul_assoc] at e
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right (geom 2 k) (u*u))).mpr
    (by rw [← Nat.add_assoc, ← e]; exact Nat.dvd_mul_right _ _)

def inert (d : Nat) := ∀ i j : Fin d, (i.val*i.val+2*(j.val*j.val)) % d = 0 →
    i.val = 0 ∧ j.val = 0

theorem inert5 : inert 5 := by unfold inert; decide
theorem inert7 : inert 7 := by unfold inert; decide

theorem shares {d : Nat} (hd : 0 < d) (hi : inert d) (hm : d ∣ geom 2 k)
    (h : Pair k s t) : d ∣ value s ∧ d ∣ value t := by
  obtain ⟨u,v,hu,hv,div⟩ := structureOfPair h
  have q := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hm div)
  have q' : (u%d*(u%d) + 2*(v%d*(v%d))) % d = 0 := by
    rw [Nat.add_mod, Nat.mul_mod 2, ← Nat.mul_mod v, ← Nat.mul_mod u,
        ← Nat.mul_mod 2, ← Nat.add_mod]
    exact q
  obtain ⟨a,b⟩ := hi ⟨u%d,Nat.mod_lt _ hd⟩ ⟨v%d,Nat.mod_lt _ hd⟩ q'
  rw [hu,hv]
  exact ⟨Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr a) (Nat.dvd_mul_right _ _),
    Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr b) (Nat.dvd_mul_right _ _)⟩

theorem sharedFive (j : Nat) (h : Pair (4*j+3) s t) :
    5 ∣ value s ∧ 5 ∣ value t := by
  apply shares (by decide : 0 < 5) inert5 _ h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    have step := geomTwo (4*j+3)
    have next := geomTwo (4*(j+1)+3)
    rw [show 4*(j+1)+3 = 4*j+3+4 by omega, Nat.pow_add, Nat.mul_right_comm (2^(4*j+3))] at next
    rw [show 4*(j+1)+3 = 4*j+3+4 by omega]
    omega

theorem sharedSeven (j : Nat) (h : Pair (3*j+2) s t) :
    7 ∣ value s ∧ 7 ∣ value t := by
  apply shares (by decide : 0 < 7) inert7 _ h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    have step := geomTwo (3*j+2)
    have next := geomTwo (3*(j+1)+2)
    rw [show 3*(j+1)+2 = 3*j+2+3 by omega, Nat.pow_add, Nat.mul_right_comm (2^(3*j+2))] at next
    rw [show 3*(j+1)+2 = 3*j+2+3 by omega]
    omega

#print axioms powOdd
#print axioms geomOdd
#print axioms geomTwo
#print axioms splitOdd
#print axioms square
#print axioms structureOfPair
#print axioms inert5
#print axioms inert7
#print axioms shares
#print axioms sharedFive
#print axioms sharedSeven


theorem inert13 : inert 13 := by unfold inert; decide

theorem sharedThirteen (j : Nat) (h : Pair (12*j+11) s t) :
    13 ∣ value s ∧ 13 ∣ value t := by
  apply shares (by decide : 0 < 13) inert13 _ h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    have step := geomTwo (12*j+11)
    have next := geomTwo (12*(j+1)+11)
    rw [show 12*(j+1)+11 = 12*j+11+12 by omega, Nat.pow_add,
      Nat.mul_right_comm (2^(12*j+11))] at next
    rw [show 12*(j+1)+11 = 12*j+11+12 by omega]
    omega

/-- Reciprocal abundancy on an odd square, restricted to divisors of 455². -/
def Bound (s : List (Nat × Nat)) :=
  5 ∣ value s → 7 ∣ value s → 13 ∣ value s →
  323361 * value s ≤ 207025 * factorSum s

theorem geomLower (n : Nat) : 31 * 2^(n+4) ≤ 16 * geom 2 (n+4) := by
  have g := geomTwo (n+4)
  have a : 1 ≤ 2^n := Nat.one_le_two_pow
  rw [Nat.pow_add] at g ⊢
  omega

theorem exclude (j : Nat) (h : Pair (12*j+11) s t)
    (hs : Bound s) (ht : Bound t) : False := by
  have f := sharedFive (3*j+2) (s := s) (t := t) (by
    rw [show 4*(3*j+2)+3=12*j+11 by omega]; exact h)
  have g := sharedSeven (4*j+3) (s := s) (t := t) (by
    rw [show 3*(4*j+3)+2=12*j+11 by omega]; exact h)
  have r := sharedThirteen j h
  have l := Nat.mul_le_mul_left (geom 2 (12*j+11)) (hs f.1 g.1 r.1)
  have p := geomLower (12*j+7)
  rw [show 12*j+7+4=12*j+11 by omega] at p
  have m := Nat.mul_le_mul_right (value s) p
  rw [Nat.mul_left_comm, Nat.mul_left_comm (geom 2 (12*j+11)) 207025, h.eqA] at l
  rw [Nat.mul_assoc, Nat.mul_assoc 16] at m
  have b := ht f.2 g.2 r.2
  rw [h.eqB] at b
  have o := h.odd
  omega

#print axioms inert13
#print axioms sharedThirteen
#print axioms geomLower
#print axioms exclude
end Mixed53
