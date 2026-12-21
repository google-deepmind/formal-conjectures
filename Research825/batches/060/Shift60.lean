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

namespace Shift60

variable {x y : Int} {n : Nat}

theorem squareNN (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

theorem sq (x : Int) : x^2=x*x := by
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem nextPow (y : Int) (n : Nat) : y^(n+2) = y^n*(y*y) := by
  rw [Int.pow_succ,Int.pow_succ,Int.mul_assoc]

theorem oddMinus (n : Nat) : (-1 : Int)^(2*n+1) = -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,nextPow,ih]
    decide

theorem veryNegative (hy : y ≤ -2) (n : Nat) : y^(2*n+3) ≤ -8 := by
  have f := Int.mul_le_mul (by omega : (2:Int) ≤ -y) (by omega : 2 ≤ -y)
    (by decide) (by omega)
  rw [Int.neg_mul_neg] at f
  induction n with
  | zero =>
    change y^3 ≤ -8
    rw [Int.pow_succ,sq,Int.mul_comm]
    have := Int.mul_le_mul_of_nonpos_left (by omega : y ≤ 0) f
    omega
  | succ n ih =>
    rw [show 2*(n+1)+3 = 2*n+3+2 by omega,nextPow]
    have := Int.mul_le_mul_of_nonpos_left (by omega : y^(2*n+3) ≤ 0) f
    omega

def res (x : Int) : Fin 24 := ⟨(x%24).toNat,by omega⟩

theorem repr24 (x : Int) : ((res x).val : Int) = x%24 := by
  unfold res
  exact Int.toNat_of_nonneg (by omega)

theorem modPow (y : Int) (n : Nat) : y^n%24 = (y%24)^n%24 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ (y%24),Int.mul_emod,ih,← Int.emod_emod y 24,
      ← Int.mul_emod]
    simp only [Int.emod_emod]

theorem oddCube (y : Int) (n : Nat) : y^(2*n+3)%24 = y^3%24 := by
  have table : ∀ i : Fin 24, (i.val:Int)^5%24 = (i.val:Int)^3%24 := by decide
  have five := table (res y)
  rw [repr24,← modPow,← modPow] at five
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+3 = 2*n+3+2 by omega,nextPow,Int.mul_emod,ih,
        ← Int.mul_emod,← nextPow]
    exact five

theorem classes (e : x^2-2=y^(2*n+3)) :
    x%2=1 ∧ (y%24=7 ∨ y%24=23) := by
  have table : ∀ i j : Fin 24, ((i.val:Int)^2-2)%24 = (j.val:Int)^3%24 →
    (i.val:Int)%2=1 ∧ ((j.val:Int)=7 ∨ (j.val:Int)=23) := by decide
  have t := table (res x) (res y)
  rw [repr24,repr24,Int.sub_emod,← modPow,← modPow,← Int.sub_emod,← oddCube y n,e] at t
  specialize t rfl
  omega

theorem unitRoot (h : x^2=1) : x=1 ∨ x= -1 := by
  rw [sq] at h
  by_cases a : 2 ≤ x
  · have := Int.mul_le_mul a a (by decide) (by omega)
    omega
  by_cases b : 2 ≤ -x
  · have t := Int.mul_le_mul b b (by decide) (by omega)
    rw [Int.neg_mul_neg] at t
    omega
  by_cases c : x = 0
  · rw [c,Int.zero_mul] at h
    omega
  omega

theorem nonpositive (h : y ≤ 0) :
    x^2-2=y^(2*n+3) ↔ (x=1 ∨ x= -1) ∧ y= -1 := by
  have a : (-1 : Int)^(2*n+3) = -1 := by
    rw [show 2*n+3=2*(n+1)+1 by omega,oddMinus]
  constructor
  · intro e
    have := classes e
    have b := squareNN x
    have c := sq x
    have hy : y= -1 := by
      by_cases d : y ≤ -2
      · have := veryNegative d n
        omega
      omega
    rw [hy,a] at e
    exact ⟨unitRoot (by omega),hy⟩
  · rintro ⟨hx,rfl⟩
    rw [a]
    rcases hx with rfl|rfl <;> decide

theorem splitPower (y : Int) (n : Nat) :
    ∃ z : Int, y^(2*n+1)=y+(y*y-1)*z := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    rw [Int.mul_zero,Int.add_zero]
    change y^1 = y
    rw [Int.pow_succ,Int.pow_zero,Int.one_mul]
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+y^(2*n+1),?_⟩
    rw [show 2*(n+1)+1=2*n+1+2 by omega,nextPow,
        Int.mul_add (y*y-1),Int.sub_mul (y*y) 1 (y^(2*n+1)),Int.one_mul,
        Int.mul_comm (y*y) (y^(2*n+1))]
    omega

theorem positive (e : x^2-2=y^(2*n+3)) (h : 0 < y) :
    7 ≤ y ∧ ∃ z : Int, x^2-y-2=(y*y-1)*z ∧
      x^2-1=(y+1)*(1+(y-1)*z) ∧ (1+(y-1)*z)%2=1 := by
  have t := classes e
  obtain ⟨z,k⟩ := splitPower y (n+1)
  rw [show 2*(n+1)+1=2*n+3 by omega,← e] at k
  refine ⟨by omega,z,by omega,?_,?_⟩
  · rw [Int.mul_add,Int.mul_one,← Int.mul_assoc,Int.add_mul,Int.mul_sub,
        Int.mul_one,Int.one_mul,show y*y-y+(y-1)=y*y-1 by omega]
    omega
  · have f : (y-1)%2=0 := by omega
    rw [Int.add_emod,Int.mul_emod,f,Int.zero_mul]
    decide

theorem powLower {u v : Int} (hu : 1 ≤ u) (hv : u ≤ v) {k l : Nat} (h : k ≤ l) :
    1 ≤ u^k ∧ u^k ≤ v^l := by
  have b : 1 ≤ u^k ∧ u^k ≤ v^k := by
    clear h
    induction k with
    | zero => rw [Int.pow_zero, Int.pow_zero]; decide
    | succ k ih =>
      rw [Int.pow_succ,Int.pow_succ]
      exact ⟨by simpa using Int.mul_le_mul ih.1 hu (by decide) (by omega),
          Int.mul_le_mul ih.2 hv (by omega) (by omega)⟩
  refine ⟨b.1, ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => exact b.2
  | succ l ih =>
    rw [← Nat.add_assoc, Int.pow_succ]
    have w := Int.mul_le_mul ih (by omega : 1 ≤ v) (by decide) (by omega)
    simpa using w

theorem noSquare {m : Nat} (hm : 0 < m) (t : Int)
    (test : ∀ i : Fin m, ((i.val:Int)*(i.val:Int))%m ≠ t%m) : x^2 ≠ t := by
  intro e
  have k := Int.emod_nonneg x (by omega : (m:Int) ≠ 0)
  have f := Int.emod_lt_of_pos x (by omega : (m:Int) > 0)
  apply test ⟨(x%m).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg k]
  rw [← Int.mul_emod, ← sq, e]

theorem lowHeight (e : x^2-2=y^(2*n+3)) (h : 0 < y)
    (hp : 17 ≤ 2*n+3) (ht : x^2 < 2^74) : False := by
  have t := classes e
  have gy : 7 ≤ y := by omega
  have uy : y < 23 := by
    apply Int.lt_of_not_ge
    intro w
    have q := (powLower (by decide : (1:Int) ≤ 23) w hp).2
    have l : (2:Int)^74 < 23^17 := by decide
    omega
  have k : 2*n+3 < 27 := by
    by_cases w : 27 ≤ 2*n+3
    · have q := (powLower (by decide : (1:Int) ≤ 7) gy w).2
      have l : (2:Int)^74 < 7^27 := by decide
      omega
    · omega
  have hy : y = 7 := by omega
  have h' : x^2 = 7^(2*n+3)+2 := by rw [hy] at e; omega
  have cases : 2*n+3=17 ∨ 2*n+3=19 ∨ 2*n+3=21 ∨ 2*n+3=23 ∨ 2*n+3=25 := by omega
  rcases cases with a|a|a|a|a <;> rw [a] at h'
  · exact noSquare (m:=9) (by decide) _ (by decide) h'
  · exact noSquare (m:=11) (by decide) _ (by decide) h'
  · exact noSquare (m:=9) (by decide) _ (by decide) h'
  · exact noSquare (m:=9) (by decide) _ (by decide) h'
  · exact noSquare (m:=17) (by decide) _ (by decide) h'

#print axioms powLower
#print axioms noSquare
#print axioms lowHeight
#print axioms squareNN
#print axioms sq
#print axioms nextPow
#print axioms oddMinus
#print axioms veryNegative
#print axioms repr24
#print axioms modPow
#print axioms oddCube
#print axioms classes
#print axioms unitRoot
#print axioms nonpositive
#print axioms splitPower
#print axioms positive
end Shift60
