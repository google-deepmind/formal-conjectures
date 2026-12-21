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

namespace Step58

def Root (t a y : Int) : Prop := 0 ≤ y ∧ y*y = t*t+a

def Run (M : Nat) (x a : Int) : Prop :=
  ∀ n : Nat, n < M → ∃ y : Int, Root (x + (n : Int)) a y

variable {x a t u v w : Int} {M n : Nat}

theorem flip (h : Root t a u) : Root (-t) a u :=
  ⟨h.1, by rw [Int.neg_mul_neg,h.2]⟩

theorem sqMono (hu : 0 ≤ u) (h : u ≤ v) : u*u ≤ v*v :=
  Int.mul_le_mul h h hu (by omega)

theorem increment (t : Int) : (t+1)*(t+1)=t*t+t+t+1 := by
  rw [Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one]
  omega

theorem step (ht : 0 ≤ t) (h : Root t a u) (k : Root (t+1) a v) :
    u+1 ≤ v ∧ u ≤ t ∧ a ≤ 0 := by
  obtain ⟨hu,h⟩ := h
  obtain ⟨hv,k⟩ := k
  rw [increment] at k
  have uv : u+1 ≤ v := by
    by_cases h' : v ≤ u
    · have := sqMono hv h'
      omega
    · omega
  have m := sqMono (by omega) uv
  rw [increment] at m
  have ut : u ≤ t := by omega
  have := sqMono hu ut
  exact ⟨uv,ut,by omega⟩

theorem negative (hm : 2 ≤ M) (ha : a ≠ 0) (r : Run M x a) : a < 0 := by
  obtain ⟨u,h⟩ := r 0 (by omega)
  obtain ⟨v,k⟩ := r 1 (by omega)
  rw [show x + ((0 : Nat) : Int) = x by omega] at h
  rw [Int.ofNat_one] at k
  by_cases hx : 0 ≤ x
  · have := (step hx h k).2.2
    omega
  · have j := flip h
    rw [show -x = -(x+1)+1 by omega] at j
    have := (step (by omega) (flip k) j).2.2
    omega

theorem missesZero (ha : a < 0) (r : Run M x a) (hn : n < M) :
    x + (n : Int) ≠ 0 := by
  obtain ⟨u,hu,e⟩ := r n hn
  intro z
  rw [z, Int.zero_mul] at e
  have := Int.mul_le_mul_of_nonneg_right hu hu
  rw [Int.zero_mul] at this
  omega

theorem orient (hm : 2 ≤ M) (ha : a ≠ 0) (r : Run M x a) :
    ∃ z, 0 < z ∧ (z = x ∨ z = -(x + ((M-1 : Nat) : Int))) ∧ Run M z a := by
  by_cases hx : 0 < x
  · exact ⟨x,hx,Or.inl rfl,r⟩
  have h := negative hm ha r
  have pos : 0 < -(x + ((M-1 : Nat) : Int)) := by
    by_cases h' : (-x).toNat < M
    · have := missesZero h r h'
      omega
    · omega
  refine ⟨_,pos,Or.inr rfl,?_⟩
  intro n hn
  obtain ⟨u,k⟩ := r (M-1-n) (by omega)
  refine ⟨u,?_⟩
  rw [show -(x + ((M-1 : Nat) : Int)) + (n : Int) =
    -(x + ((M-1-n : Nat) : Int)) by omega]
  exact flip k

theorem gap (ht : 0 ≤ t) (ha : a < 0) (h : Root t a u) (k : Root (t+1) a v) :
    u+2 ≤ v := by
  have m := (step ht h k).1
  by_cases z : v = u+1
  · have e := k.2
    rw [z, increment, increment] at e
    have f := h.2
    have g : u = t := by omega
    rw [g] at f
    omega
  · omega

theorem concave (ht : 0 ≤ t) (ha : a < 0)
    (h : Root t a u) (k : Root (t+1) a v) (l : Root (t+1+1) a w) :
    w-v < v-u := by
  have g := gap ht ha h k
  have e := h.2
  have f := k.2
  have j := l.2
  rw [increment] at f
  rw [increment,increment] at j
  have hu := h.1
  by_cases z : v-u ≤ w-v
  · have m := sqMono (by omega : 0 ≤ v+(v-u)) (by omega : v+(v-u) ≤ w)
    have b := sqMono (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ v-u)
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (v-u) v,
        Int.mul_sub v v u] at m
    rw [Int.sub_mul (v) u (v-u), Int.mul_sub, Int.mul_sub,Int.mul_comm u v] at m
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,Int.mul_comm u v] at b
    omega
  · omega

theorem oddGap (h : Root t a u) (k : Root (t+1) a v) : (v-u)%2 = 1 := by
  have e := k.2
  rw [increment] at e
  have f := h.2
  have d : (v-u)*(v+u) = t+t+1 := by
    rw [Int.mul_add,Int.sub_mul,Int.sub_mul,Int.mul_comm u v]
    omega
  by_cases z : (v-u)%2 = 0
  · have j := congrArg (fun w : Int => w%2) d
    change (v-u)*(v+u)%2 = (t+t+1)%2 at j
    rw [Int.mul_emod,z,Int.zero_mul] at j
    omega
  · omega

theorem firstGap (ht : 0 ≤ t) (ha : a < 0) (h : Root t a u)
    (k : Root (t+1) a v) (r : Run (n+2) t a) : 2*(n : Int)+3 ≤ v-u := by
  induction n generalizing t u v with
  | zero =>
    have := gap ht ha h k
    have := oddGap h k
    omega
  | succ n ih =>
    obtain ⟨w,j⟩ := r 2 (by omega)
    rw [show t + ((2 : Nat) : Int) = t+1+1 by omega] at j
    have r' : Run (n+2) (t+1) a := by
      intro i hi
      rw [show t+1+(i : Int) = t+((i+1 : Nat) : Int) by omega]
      exact r _ (by omega)
    have b := ih (by omega) k j r'
    have c := concave ht ha h k j
    have p := oddGap h k
    have q := oddGap k j
    omega

#print axioms oddGap
#print axioms firstGap
#print axioms flip
#print axioms sqMono
#print axioms increment
#print axioms step
#print axioms negative
#print axioms missesZero
#print axioms orient
#print axioms gap
#print axioms concave
end Step58
