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

namespace Order54

/-- All exponents giving the residue one are exactly the multiples of d. -/
def Exact (b p d : Nat) : Prop := ∀ n : Nat, b^n % p = 1 ↔ d ∣ n

def Full (b p : Nat) : Prop := Exact b p (p-1)

/-- This disjunction holds at a prime by Fermat's little theorem. -/
def Fermat (b p : Nat) : Prop := p ∣ b ∨ b^(p-1) % p = 1

variable {b p d m n : Nat}

theorem unique (h : Exact b p d) (k : Exact b p n) : d = n := by
  apply Nat.dvd_antisymm
  · exact (h n).mp ((k n).mpr (Nat.dvd_refl _))
  · exact (k d).mp ((h d).mpr (Nat.dvd_refl _))

theorem cancelOrder (hd : 0 < d) :
    d ∣ m*n ↔ d / d.gcd m ∣ n := by
  have hdg := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
  constructor
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left m hd)
    rw [hdg]
    have w := Nat.gcd_mul_dvd_mul_gcd d m n
    rw [Nat.gcd_eq_left_iff_dvd.mp h] at w
    exact Nat.dvd_trans w (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))
  · intro h
    have w := Nat.mul_dvd_mul (Nat.gcd_dvd_right d m) h
    rw [hdg] at w
    exact w

theorem orderPower (h : Exact b p d) (hd : 0 < d) (m : Nat) :
    Exact (b^m) p (d / d.gcd m) := by
  intro n
  rw [← Nat.pow_mul, h, cancelOrder hd]

theorem zeroBranch (h : p ∣ b) (hm : 0 < m) : b^m % p = 0 := by
  cases m with
  | zero => omega
  | succ t =>
    rw [Nat.pow_succ]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h (Nat.dvd_mul_left b _))

theorem baseFull (hp : 1 < p) (hm : 0 < m) (hf : Fermat b p)
    (h : Full (b^m) p) : Full b p := by
  have one : b^(p-1) % p = 1 := by
    rcases hf with hz|ho
    · have h1 := (h (p-1)).mpr (Nat.dvd_refl _)
      rw [← Nat.pow_mul, zeroBranch hz (Nat.mul_pos hm (by omega))] at h1
      contradiction
    · exact ho
  intro n
  constructor
  · intro hn
    apply (h n).mp
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    clear h hm
    induction m with
    | zero => exact Nat.mod_eq_of_lt hp
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, hn, ih, Nat.one_mul, Nat.mod_eq_of_lt hp]
  · rintro ⟨t,rfl⟩
    rw [Nat.pow_mul]
    induction t with
    | zero => exact Nat.mod_eq_of_lt hp
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, one, ih, Nat.one_mul, Nat.mod_eq_of_lt hp]

theorem fullPower (hp : 1 < p) (hm : 0 < m) (hf : Fermat b p) :
    Full (b^m) p ↔ Full b p ∧ (p-1).gcd m = 1 := by
  constructor
  · intro h
    have hb := baseFull hp hm hf h
    refine ⟨hb, ?_⟩
    have he := unique (orderPower hb (by omega) m) h
    have hd := Nat.mul_div_cancel' (Nat.gcd_dvd_left (p-1) m)
    rw [he] at hd
    exact Nat.mul_right_cancel (by omega : 0 < p-1) (hd.trans (Nat.one_mul _).symm)
  · rintro ⟨hb,hg⟩
    have w := orderPower hb (by omega) m
    rw [hg, Nat.div_one] at w
    exact w

theorem coprimeProduct : d.gcd (m*n) = 1 ↔ d.gcd m = 1 ∧ d.gcd n = 1 := by
  constructor
  · intro h
    have h1 := Nat.gcd_dvd_gcd_of_dvd_right d (Nat.dvd_mul_right m n)
    have h2 := Nat.gcd_dvd_gcd_of_dvd_right d (Nat.dvd_mul_left n m)
    rw [h] at h1 h2
    exact ⟨Nat.eq_one_of_dvd_one h1, Nat.eq_one_of_dvd_one h2⟩
  · rintro ⟨h1,h2⟩
    have w := Nat.gcd_mul_dvd_mul_gcd d m n
    rw [h1,h2,Nat.one_mul] at w
    exact Nat.eq_one_of_dvd_one w

theorem intersect (hp : 1 < p) (hm : 0 < m) (hn : 0 < n) (hf : Fermat b p) :
    Full (b^(m*n)) p ↔ Full (b^m) p ∧ Full (b^n) p := by
  rw [fullPower hp (Nat.mul_pos hm hn) hf, fullPower hp hm hf,
      fullPower hp hn hf, coprimeProduct]
  exact ⟨fun ⟨a,c,e⟩ => ⟨⟨a,c⟩,a,e⟩, fun ⟨⟨a,c⟩,_,e⟩ => ⟨a,c,e⟩⟩

theorem repeated (hp : 1 < p) (hm : 0 < m) (hf : Fermat b p) (t : Nat) :
    Full (b^(m^(t+1))) p ↔ Full (b^m) p := by
  induction t with
  | zero => rw [Nat.pow_one]
  | succ k ih =>
    rw [Nat.pow_succ m (k+1), intersect hp (Nat.pow_pos hm) hm hf, ih, and_self]

theorem antitone (hp : 1 < p) (hm : 0 < m) (hn : 0 < n) (hf : Fermat b p)
    (div : m ∣ n) (h : Full (b^n) p) : Full (b^m) p := by
  obtain ⟨hb,w⟩ := (fullPower hp hn hf).mp h
  have v := Nat.gcd_dvd_gcd_of_dvd_right (p-1) div
  rw [w] at v
  exact (fullPower hp hm hf).mpr ⟨hb,Nat.eq_one_of_dvd_one v⟩

theorem sameSupport (hp : 1 < p) (hm : 0 < m) (hn : 0 < n) (hf : Fermat b p)
    {i j : Nat} (u : m ∣ n^(i+1)) (v : n ∣ m^(j+1)) :
    Full (b^m) p ↔ Full (b^n) p := by
  exact ⟨fun h => antitone hp hn (Nat.pow_pos hm) hf v ((repeated hp hm hf j).mpr h),
         fun h => antitone hp hm (Nat.pow_pos hn) hf u ((repeated hp hn hf i).mpr h)⟩

#print axioms antitone
#print axioms sameSupport
#print axioms unique
#print axioms cancelOrder
#print axioms orderPower
#print axioms zeroBranch
#print axioms baseFull
#print axioms fullPower
#print axioms coprimeProduct
#print axioms intersect
#print axioms repeated
end Order54
