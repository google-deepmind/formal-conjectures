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

namespace Odd65

variable {m s w q : Nat}

def Eqn (m s w : Nat) := s*(w+1) = 2*m*w

theorem deficient (hs : 0 < s) (h : Eqn m s w) : s < 2*m := by
  unfold Eqn at h
  rw [Nat.mul_succ] at h
  by_cases z : 2*m ≤ s
  · have := Nat.mul_le_mul_right w z
    omega
  · omega

theorem product (hs : 0 < s) (h : Eqn m s w) : (2*m-s)*w = s := by
  have a := Nat.add_sub_of_le (Nat.le_of_lt (deficient hs h))
  have b := congrArg (fun t => t*w) a
  change (s+(2*m-s))*w = 2*m*w at b
  rw [Nat.add_mul] at b
  unfold Eqn at h
  rw [Nat.mul_succ] at h
  omega

theorem split (hs : 0 < s) (h : Eqn m s w) (hw : w+1=2*q) :
    (2*m-s)*q = m := by
  have t := product hs h
  have d := deficient hs h
  have a := congrArg (fun x => (2*m-s)*x) hw
  change (2*m-s)*(w+1)=(2*m-s)*(2*q) at a
  rw [Nat.mul_succ,t,Nat.mul_left_comm (2*m-s) 2] at a
  omega

theorem consecutive (hw : w+1=2*q) : q.gcd w = 1 := by
  have a := Nat.dvd_trans (Nat.gcd_dvd_left q w) (Nat.dvd_mul_left q 2)
  rw [← hw] at a
  have b := Nat.dvd_sub (by omega : w ≤ w+1) a (Nat.gcd_dvd_right q w)
  rw [show w+1-w=1 by omega] at b
  exact Nat.eq_one_of_dvd_one b

theorem deficiencyGcd (hs : 0 < s) (h : Eqn m s w) (hw : w%2=1) :
    m.gcd s = 2*m-s := by
  have z := split hs h (by omega : w+1=2*(w/2+1))
  have a := Nat.gcd_mul_left (2*m-s) (w/2+1) w
  rw [z, product hs h,consecutive (by omega : w+1=2*(w/2+1)),Nat.mul_one] at a
  exact a

theorem quotient (hs : 0 < s) (h : Eqn m s w) (hw : w%2=1) :
    s / m.gcd s = w := by
  have a := Nat.mul_div_cancel_left w (by have := deficient hs h; omega : 0 < 2*m-s)
  rw [product hs h] at a
  rw [deficiencyGcd hs h hw]
  exact a

theorem equationIff (hs : 0 < s) (hw : w%2=1) :
    Eqn m s w ↔ s+m.gcd s=2*m ∧ s/m.gcd s=w := by
  constructor
  · intro h
    exact ⟨by rw [deficiencyGcd hs h hw]; have := deficient hs h; omega,
      quotient hs h hw⟩
  · rintro ⟨a,b⟩
    have d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m s)
    rw [b] at d
    unfold Eqn
    rw [Nat.mul_succ,← a,Nat.add_mul,d]

theorem squareGcd (m s : Nat) :
    (m*m).gcd s = m.gcd s * (m * (m / m.gcd s)).gcd (s / m.gcd s) := by
  have a := Nat.gcd_mul_left (m.gcd s) (m*(m/m.gcd s)) (s/m.gcd s)
  rw [Nat.mul_left_comm (m.gcd s) m,Nat.mul_div_cancel' (Nat.gcd_dvd_left m s),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m s)] at a
  exact a

theorem saturation (hm : 0 < m) (s : Nat) :
    (m*m).gcd s = m.gcd s ↔ m.gcd (s / m.gcd s) = 1 := by
  have pos := Nat.gcd_pos_of_pos_left s hm
  have c := Nat.gcd_div (Nat.gcd_dvd_left m s) (Nat.gcd_dvd_right m s)
  rw [Nat.div_self pos] at c
  rw [squareGcd]
  constructor
  · intro e
    have z := Nat.mul_left_cancel pos (e.trans (Nat.mul_one _).symm)
    have t := Nat.gcd_dvd_gcd_of_dvd_left (s/m.gcd s) (Nat.dvd_mul_right m (m/m.gcd s))
    rw [z] at t
    exact Nat.eq_one_of_dvd_one t
  · intro e
    have t := Nat.gcd_mul_dvd_mul_gcd (s/m.gcd s) m (m/m.gcd s)
    rw [Nat.gcd_comm _ m,e,Nat.gcd_comm (s/m.gcd s) (m/m.gcd s),c,Nat.one_mul] at t
    rw [Nat.gcd_comm (m*(m/m.gcd s)),Nat.eq_one_of_dvd_one t,Nat.mul_one]

theorem filter (hs : 0 < s) (hm : 0 < m) (Comp : Nat → Prop) :
    (∃ w, Comp w ∧ w%2=1 ∧ m.gcd w = 1 ∧ Eqn m s w) ↔
      s+m.gcd s=2*m ∧ (m*m).gcd s=m.gcd s ∧ Comp (s/m.gcd s) := by
  constructor
  · rintro ⟨w,co,hw,cop,e⟩
    obtain ⟨a,b⟩ := (equationIff hs hw).mp e
    rw [saturation hm,b]
    exact ⟨a,cop,co⟩
  · rintro ⟨a,b,c⟩
    have d := Nat.mul_div_cancel' (Nat.gcd_dvd_left m s)
    have f := Nat.mul_div_cancel' (Nat.gcd_dvd_right m s)
    have pos := Nat.gcd_pos_of_pos_left s hm
    have h : m.gcd s * (s / m.gcd s + 1) = m.gcd s * (2*(m/m.gcd s)) := by
      rw [Nat.mul_succ,f,Nat.mul_left_comm (m.gcd s) 2,d,a]
    have z := Nat.mul_left_cancel pos h
    have hw : (s/m.gcd s)%2=1 := by omega
    exact ⟨_,c,hw,(saturation hm s).mp b,(equationIff hs hw).mpr ⟨a,rfl⟩⟩

def geom (p : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => geom p t + p^(t+1)

theorem telescope (p t : Nat) : p * geom p t + 1 = p * p^t + geom p t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [geom,Nat.mul_add,show p^(t+1)=p*p^t by rw [Nat.pow_succ,Nat.mul_comm]]
    omega

theorem finalFactor {p t M S d : Nat} (h : d+S*geom p t=2*M*p^t) :
    p*d + 2*M*p^t + S*(p*p^t) = d + 2*M*(p*p^t) + S := by
  have a := congrArg (fun x => p*x) h
  change p*(d+S*geom p t)=p*(2*M*p^t) at a
  rw [Nat.mul_add,Nat.mul_left_comm p S,Nat.mul_left_comm p (2*M)] at a
  have b := congrArg (fun x => S*x) (telescope p t)
  change S*(p*geom p t+1)=S*(p*p^t+geom p t) at b
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at b
  omega

#print axioms deficient
#print axioms product
#print axioms split
#print axioms consecutive
#print axioms deficiencyGcd
#print axioms quotient
#print axioms equationIff
#print axioms squareGcd
#print axioms saturation
#print axioms filter
#print axioms telescope
#print axioms finalFactor
end Odd65
