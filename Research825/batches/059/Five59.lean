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
import Step58

namespace Five59

open Step58

def rem (m : Nat) (h : 0 < m) (x : Int) : Fin m :=
  ⟨(x%m).toNat, by
    have a := Int.emod_nonneg x (by omega : (m:Int) ≠ 0)
    have b := Int.emod_lt_of_pos x (by omega : 0 < (m:Int))
    omega⟩

theorem remEq (m : Nat) (h : 0 < m) (x : Int) :
    ((rem m h x).val : Int) = x%m :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

def Test (m : Nat) (x a : Fin m) : Prop :=
  ∀ n : Fin 5, ¬ ∀ y : Fin m,
    (((x.val : Int) + n.val) * ((x.val : Int) + n.val) % m + a.val) % m ≠ (y.val : Int)*y.val % m

theorem table (m : Nat) (h : 0 < m) {x a : Int} (r : Run 5 x a) :
    Test m (rem m h x) (rem m h a) := by
  intro n
  obtain ⟨y,_,e⟩ := r n.val n.isLt
  intro hn
  apply hn (rem m h y)
  rw [remEq, remEq, remEq, ← Int.mul_emod, e, Int.add_emod ((x + n.val)*(x+n.val)) a]
  rw [Int.mul_emod,Int.emod_add_emod x,← Int.mul_emod]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem small {x a : Int} (r : Run 5 x a) :
    a%3=0 ∧ a%5=0 ∧ a%7=0 ∧ a%8=0 := by
  have t3 : ∀ i j : Fin 3, Test 3 i j → (j.val : Int) = 0 := by unfold Test; set_option synthInstance.maxSize 2000 in decide
  have w3 := t3 _ _ (table 3 (by decide) r)
  rw [remEq] at w3
  have t5 : ∀ i j : Fin 5, Test 5 i j → (j.val : Int) = 0 := by unfold Test; set_option synthInstance.maxSize 2000 in decide
  have w5 := t5 _ _ (table 5 (by decide) r)
  rw [remEq] at w5
  have t7 : ∀ i j : Fin 7, Test 7 i j → (j.val : Int) = 0 := by unfold Test; set_option synthInstance.maxSize 2000 in decide
  have w7 := t7 _ _ (table 7 (by decide) r)
  rw [remEq] at w7
  have t8 : ∀ i j : Fin 8, Test 8 i j → (j.val : Int) = 0 := by unfold Test; set_option synthInstance.maxSize 2000 in decide
  have w8 := t8 _ _ (table 8 (by decide) r)
  rw [remEq] at w8
  exact ⟨w3,w5,w7,w8⟩

def delta {m : Nat} (i j : Fin m) : Int :=
  (j.val : Int)*j.val - (i.val : Int)*i.val

theorem upgrade (m : Nat) (k D z : Int) (hm : 0 < m)
    (hk : 0 < k) (hle : k ≤ 5) (hd : k ∣ (m : Int)) (hd' : D ∣ (m : Int))
    (h : ∀ i j : Fin m, (i.val : Int)%k = z → delta i j % D = 0 →
      delta i j % m = 0)
    {x a : Int} (r : Run 5 x a) (ha : a%D = 0) (hz : 0 ≤ z) (hz' : z < k) :
    a % m = 0 := by
  let n := ((z-x)%k).toNat
  have t := Int.emod_nonneg (z-x) (by omega : k ≠ 0)
  have f := Int.emod_lt_of_pos (z-x) hk
  obtain ⟨y,_,e⟩ := r n (by unfold n; omega)
  let i := rem m hm (x+n)
  let j := rem m hm y
  have hi : (i.val : Int)%k = z := by
    unfold i n
    rw [remEq,Int.emod_emod_of_dvd _ hd,Int.toNat_of_nonneg t,Int.add_emod_emod,
        show x+(z-x) = z by omega,Int.emod_eq_of_lt hz hz']
  have eq : delta i j % m = a % m := by
    unfold delta i j
    rw [remEq,remEq,Int.sub_emod,← Int.mul_emod,← Int.mul_emod,← Int.sub_emod,e]
    congr 1; omega
  have cmp := congrArg (fun w : Int => w%D) eq
  change delta i j % m % D = a % m % D at cmp
  rw [Int.emod_emod_of_dvd _ hd',Int.emod_emod_of_dvd _ hd',ha] at cmp
  exact eq.symm.trans (h i j hi cmp)

theorem combine (a i j k l : Int) (hi : a=9*i) (hj : a=25*j) (hk : a=7*k) (hl : a=64*l) :
    a = 100800 * ((-11)*i + 18*j + k + 23*l) := by
  calc
    a = (-123200+72576+14400+36225)*a := by
      rw [show (-123200+72576+14400+36225 : Int) = 1 by decide,Int.one_mul]
    _ = (-123200)*(9*i) + 72576*(25*j) + 14400*(7*k) + 36225*(64*l) := by
      rw [←hi,←hj,←hk,←hl,Int.add_mul,Int.add_mul,Int.add_mul]
    _ = _ := by
      simp only [Int.mul_add,← Int.mul_assoc]
      rfl

theorem big {x a : Int} (r : Run 5 x a) : a % 100800 = 0 := by
  obtain ⟨w3,w5,w7,w8⟩ := small r
  have m9 := upgrade 9 3 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold delta; decide) r w3 (by decide) (by decide)
  have m25 := upgrade 25 5 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold delta; decide) r w5 (by decide) (by decide)
  have m16 := upgrade 16 4 8 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold delta; decide) r w8 (by decide) (by decide)
  have m32 := upgrade 32 4 16 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold delta; decide) r m16 (by decide) (by decide)
  have m64 := upgrade 64 4 32 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold delta; decide) r m32 (by decide) (by decide)
  have hh := combine a (a/9) (a/25) (a/7) (a/64)
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero m9)).symm
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero m25)).symm
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero w7)).symm
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero m64)).symm
  exact Int.emod_eq_zero_of_dvd ⟨_,hh⟩

#print axioms combine
#print axioms remEq
#print axioms table
#print axioms small
#print axioms upgrade
#print axioms big
end Five59
