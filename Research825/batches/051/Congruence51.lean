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

namespace Congruence51

/-- Weight of X^j in one residue class modulo r. -/
def hit (r t j : Nat) : Int := if j % r = t then 1 else 0

/-- Apply the weight w to the coefficients of X^s (X-1)^m. -/
def coeff (w : Nat → Int) : Nat → Nat → Int
  | 0, s => w s
  | m+1, s => coeff w m (s+1) - coeff w m s

def Pass (p r m : Nat) : Prop :=
  ∀ t, t < r → (p : Int) ∣ coeff (hit r t) m 0 - (hit r t m - hit r t 0)

variable {w : Nat → Int} {t r m s : Nat}

theorem below (h : ∀ j, j < t → w j = 0) (e : s+m < t) :
    coeff w m s = 0 := by
  induction m generalizing s with
  | zero => exact h s e
  | succ m ih =>
    rw [coeff, ih (s := s+1) (by omega), ih (s := s) (by omega)]
    decide

theorem leading (h : ∀ j, j < t → w j = 0) (ht : w t = 1) (e : s+m = t) :
    coeff w m s = 1 := by
  induction m generalizing s with
  | zero => simpa [coeff, ← e] using ht
  | succ m ih =>
    rw [coeff, ih (s := s+1) (by omega), below h (s := s) (by omega)]
    decide

theorem adjacent (h : ∀ j, j < t → w j = 0) (ht : w t = 1)
    (hu : w (t+1) = 0) (e : s+m = t+1) : coeff w m s = -(m : Int) := by
  induction m generalizing s with
  | zero =>
    have : s = t+1 := by omega
    rw [coeff, this, hu]
    decide
  | succ m ih =>
    rw [coeff, ih (s := s+1) (by omega), leading h ht (s := s) (by omega)]
    omega

theorem noWrap {p : Nat} (hm : 1 < m) (hr : m ≤ r) (pass : Pass p r m) :
    (p : Int) ∣ (m : Int) := by
  let t := m - 1
  have pos : 0 < t := by unfold t; omega
  have eq : m = t+1 := by unfold t; omega
  have lt : t < r := by omega
  have low : ∀ j, j < t → hit r t j = 0 := by
    intro j hj
    simp [hit, Nat.mod_eq_of_lt (show j < r by omega), Nat.ne_of_lt hj]
  have top : hit r t t = 1 := by simp [hit, Nat.mod_eq_of_lt lt]
  have miss : hit r t m = 0 := by
    unfold hit
    split
    · rename_i h
      by_cases a : m < r
      · rw [Nat.mod_eq_of_lt a] at h
        omega
      have : m = r := by omega
      rw [this, Nat.mod_self] at h
      omega
    · rfl
  have adj := adjacent low top (eq ▸ miss) (s := 0) (m := m) (by omega)
  have f := pass t lt
  rw [adj, miss, low 0 pos] at f
  apply Int.dvd_neg.mp; simpa using f

theorem impulse (hz : w 0 = 1) (h : ∀ j, 0 < j → w j = 0) :
    coeff w (2*m+1) 0 = -1 := by
  have away : ∀ k s, 0 < s → coeff w k s = 0 := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro s hs
      rw [coeff, ih (s+1) (by omega), ih s hs]
      decide
  induction m with
  | zero => rw [coeff,away _ _ (by omega),coeff,hz]; decide
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,coeff,away _ _ (by omega),
      coeff,away _ _ (by omega),ih]
    decide

theorem difference (v : Nat → Int) (m s : Nat) :
    coeff (fun j => w j - v j) m s = coeff w m s - coeff v m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    simp only [coeff, ih]
    omega

theorem once {p : Nat} (hr : 1 < r) (hm : m = r+1) (odd : ∃ k, m = 2*k+1)
    (pass : Pass p r m) : (p : Int) ∣ (m : Int) := by
  let e := fun j : Nat => if j = 0 then (1 : Int) else 0
  let v := fun j => hit r 0 j - e j
  have hz : hit r 0 0 = 1 := by simp [hit]
  have h : ∀ j, j < r → v j = 0 := by
    intro j hj
    simp [v, e, hit, Nat.mod_eq_of_lt hj]
  have ht : v r = 1 := by simp [v, hit, e, show r ≠ 0 by omega]
  have hu : hit r 0 (r+1) = 0 := by
    have mod : (r+1)%r = 1 := by
      rw [Nat.mod_eq_sub_mod (show r+1 ≥ r by omega), show r+1-r=1 by omega,
          Nat.mod_eq_of_lt hr]
    simp [hit, mod]
  have z := adjacent h ht (by simp [v,hu,e]) (m := m) (s := 0) (by omega)
  unfold v at z
  rw [difference] at z
  have he : coeff e m 0 = -1 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk]
    exact impulse (by simp [e]) (by intro j hj; simp [e, Nat.ne_of_gt hj])
  have f := pass 0 (by omega)
  have ep : hit r 0 m = 0 := hm.symm ▸ hu
  rw [hz, ep, show (0:Int)-1 = -1 by decide, ← he, z] at f
  exact Int.dvd_neg.mp f

theorem obstruction {p : Nat} (hm : 1 < m) (_hr : 0 < r)
    (cop : ¬ (p : Int) ∣ (m : Int)) (pass : Pass p r m) :
    r < m ∧ ((∃ k, m = 2*k+1) → r+1 < m) := by
  have bound : r < m := Nat.lt_of_not_ge (fun he => cop (noWrap hm he pass))
  refine ⟨bound, ?_⟩
  intro odd
  by_cases eq : m = r+1
  · have g : 1 < r := by obtain ⟨k,hk⟩ := odd; omega
    exact False.elim (cop (once g eq odd pass))
  omega

#print axioms below
#print axioms leading
#print axioms adjacent
#print axioms noWrap
#print axioms impulse
#print axioms difference
#print axioms once
#print axioms obstruction

end Congruence51
