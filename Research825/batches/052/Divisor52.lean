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

namespace Divisor52

def geom (p : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => geom p k + p^(k+1)

theorem shift (p k : Nat) : geom p (k+1) = p * geom p k + 1 := by
  induction k with
  | zero => simp [geom, Nat.add_comm]
  | succ k ih =>
    rw [geom, Nat.pow_succ p (k+1), Nat.mul_comm (p^(k+1)) p]
    conv => rhs; rw [geom, Nat.mul_add]
    rw [ih]
    omega

theorem positive (p k : Nat) : 0 < geom p k := by
  cases k with
  | zero => simp [geom]
  | succ k => rw [shift]; omega

theorem tall (p k : Nat) (hp : 0 < p) : p ≤ p^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)

theorem twoGeom (a : Nat) : geom 2 a + 1 = 2^(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [shift, Nat.pow_succ 2 (a+1), ← ih]
    omega

/-- After using multiplicativity at 2^a, p^(k+1) and m, U denotes the sum of divisors of m. -/
def LocalEq (a p k m U : Nat) : Prop :=
  geom 2 a * geom p (k+1) * U + 1 = 2^(a+1) * (p^(k+1) * m)

variable {a p k m U : Nat}

theorem size (h : LocalEq a p k m U) (hu : m ≤ U) :
    geom 2 a < p := by
  unfold LocalEq at h
  rw [← twoGeom, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at h
  have cmp := Nat.mul_le_mul_left (geom 2 a * geom p (k+1)) hu
  rw [geom, Nat.mul_add, Nat.add_mul, Nat.add_mul] at cmp
  rw [geom, Nat.mul_add, Nat.add_mul] at h
  have aux : p^(k+1) ≤ p * geom p k := by
    have e := shift p k
    rw [geom] at e
    have pos : 1 ≤ geom p k := positive p k
    omega
  by_cases hp : geom 2 a < p
  · exact hp
  have large := Nat.mul_le_mul_right m
    (Nat.le_trans aux (Nat.mul_le_mul_right (geom p k) (Nat.le_of_not_gt hp)))
  omega

theorem powerSize (h : LocalEq a p k m U) (hu : m ≤ U) (odd : p % 2 = 1) :
    2^(a+1) < p := by
  have h1 := size h hu
  have h2 := twoGeom a
  rw [Nat.pow_succ] at h2 ⊢
  omega

theorem split (h : LocalEq a p k m U) :
    ∃ w, geom p (k+1) * w = 2^(a+1) * m * geom p k + 1 ∧
        w + geom 2 a * U = 2^(a+1) * m := by
  let s := geom p (k+1)
  let x := 2^(a+1) * m
  let v := geom 2 a * U
  have e : s * v + 1 = x * p^(k+1) := by
    unfold LocalEq at h
    unfold s x v
    rw [← Nat.mul_assoc, Nat.mul_comm (geom p (k+1)), Nat.mul_assoc (2^(a+1)),
        Nat.mul_comm m]
    exact h
  have b : s * v + (x * geom p k + 1) = s * x := by
    have b1 : s * x = x * geom p k + x * p^(k+1) := by
      rw [Nat.mul_comm]; unfold s; rw [geom, Nat.mul_add]
    omega
  have l := Nat.lt_of_mul_lt_mul_left (show s * v < s * x by omega)
  refine ⟨x-v, ?_, Nat.sub_add_cancel (Nat.le_of_lt l)⟩
  change s * (x-v) = x * geom p k + 1
  have c := congrArg (fun z => s*z) (Nat.sub_add_cancel (Nat.le_of_lt l))
  change s * (x-v+v) = s*x at c
  rw [Nat.mul_add] at c
  omega

theorem quotient (h : LocalEq a p k m U) (odd : p % 2 = 1) :
    ∃ y, y % 2 = 1 ∧ 2^(a+1) * m = p + geom p (k+1) * y ∧
      geom p k * y + 1 + geom 2 a * U = 2^(a+1) * m := by
  obtain ⟨w, hw, hv⟩ := split h
  have eq := hw
  rw [shift, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm p] at eq
  have pos : 0 < w := by
    by_cases hw0 : w = 0
    · rw [hw0, Nat.mul_zero] at hw
      omega
    omega
  have dvd : geom p k ∣ w-1 := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left (geom p k) (p*w))).mpr
    rw [show p*w*geom p k + (w-1) = 2^(a+1)*m*geom p k by omega]
    exact Nat.dvd_mul_left _ _
  obtain ⟨y,hy⟩ := dvd
  have wy : w = geom p k * y + 1 := by omega
  have ct : 2^(a+1)*m = p + geom p (k+1)*y := by
    apply Nat.eq_of_mul_eq_mul_right (positive p k)
    rw [Nat.add_mul, Nat.mul_right_comm (geom p (k+1)) y,
        Nat.mul_assoc (geom p (k+1)) (geom p k) y]
    rw [wy, Nat.mul_add, Nat.mul_one] at hw
    have aux := shift p k
    omega
  have even : (2^(a+1)*m) % 2 = 0 := by
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega
  rw [ct, Nat.add_mod, Nat.mul_mod] at even
  refine ⟨y, ?_, ct, by omega⟩
  by_cases yy : y % 2 = 0
  · rw [yy, Nat.mul_zero] at even
    omega
  omega

theorem cofactor (h : LocalEq a p k m U) (hu : m ≤ U) (odd : p % 2 = 1) :
    geom p k < m ∧ p + geom p (k+1) ≤ 2^(a+1)*m := by
  obtain ⟨y, hy, ey, ew⟩ := quotient h odd
  have pos : 0 < y := by omega
  have large := Nat.le_mul_of_pos_right (geom p k) pos
  have larger := Nat.le_mul_of_pos_right (geom p (k+1)) pos
  have lower := Nat.mul_le_mul_left (geom 2 a) hu
  rw [← twoGeom, Nat.add_mul, Nat.one_mul] at ew
  omega

theorem noSingle (a p k : Nat) (odd : p % 2 = 1) :
    ¬ LocalEq a p k 1 1 := by
  intro h
  have hs := (cofactor h (Nat.le_refl _) odd).1
  have := positive p k
  omega

#print axioms shift
#print axioms positive
#print axioms tall
#print axioms twoGeom
#print axioms size
#print axioms powerSize
#print axioms split
#print axioms quotient
#print axioms cofactor
#print axioms noSingle

end Divisor52
