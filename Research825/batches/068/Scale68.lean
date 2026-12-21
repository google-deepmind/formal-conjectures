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
namespace Scale68

def mass (E : Nat → Nat) (H : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass E H k + E (H / ((k+1)*(k+1)))

def Small (E : Nat → Nat) := ∀ q : Nat, 0 < q → ∃ N, ∀ H, N ≤ H → q * E H ≤ H

variable {E F : Nat → Nat} {H M q N : Nat}

theorem telescope (H k : Nat) (hk : 0 < k) :
    H / ((k+1)*(k+1)) + H / (k+1) ≤ H / k := by
  rw [← Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [Nat.add_mul _ _ k]
  have t := Nat.div_mul_le_self (H / (k+1)) (k+1)
  have s := Nat.div_mul_le_self H (k+1)
  rw [Nat.mul_add, Nat.mul_one] at t s
  have d := Nat.zero_le (H / (k+1) / (k+1))
  omega

theorem tail (hE : ∀ X, E X ≤ 2*X) (hM : 0 < M) (n : Nat) :
    mass E H (M+n) + 2*(H/(M+n)) ≤ mass E H M + 2*(H/M) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [← Nat.add_assoc,mass]
    have := telescope H (M+n) (by omega)
    have := hE (H/((M+n+1)*(M+n+1)))
    omega

theorem headBound (h : ∀ X, N ≤ X → q * E X ≤ X) (hH : N*(M*M) ≤ H)
    (k : Nat) (hk : k ≤ M) : q * mass E H k ≤ k*H := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have u := Nat.mul_le_mul_left N (Nat.mul_le_mul hk hk)
    have a := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))).mpr
      (Nat.le_trans u hH)
    have b := Nat.le_trans (h _ a) (Nat.div_le_self H _)
    rw [mass,Nat.mul_add,Nat.succ_mul k H]
    exact Nat.add_le_add (ih (by omega)) b

theorem transfer (hE : ∀ X, E X ≤ 2*X) (hF : ∀ H, F H ≤ mass E H H)
    (hs : Small E) : Small F := by
  intro q hq
  let M := 4*q
  have hm : 0 < M := by unfold M; omega
  obtain ⟨N,hn⟩ := hs (M*(2*q)) (Nat.mul_pos hm (by omega))
  refine ⟨M+N*(M*M),?_⟩
  intro H hH
  have first := headBound hn (H:=H) (M:=M) (by omega) M (Nat.le_refl _)
  rw [Nat.mul_assoc] at first
  have b := Nat.le_of_mul_le_mul_left first hm
  have last := tail (H:=H) hE hm (H-M)
  rw [show M+(H-M)=H by omega] at last
  have f : F H ≤ mass E H M + 2*(H/M) := by have := hF H; omega
  have g := Nat.mul_le_mul_left (2*q) f
  rw [Nat.mul_add,show 2*q*(2*(H/M)) = M*(H/M) by
    unfold M
    rw [show (4:Nat)=2*2 by decide]
    ac_rfl] at g
  have h := Nat.mul_div_le H M
  rw [Nat.mul_assoc, Nat.mul_assoc 2 q] at g
  rw [Nat.mul_assoc] at b
  omega

theorem both (hE : ∀ X, E X ≤ 2*X) (hF : ∀ X, F X ≤ 2*X)
    (h : ∀ H, F H ≤ mass E H H) (j : ∀ H, E H ≤ mass F H H) :
    Small E ↔ Small F := ⟨transfer hE h, transfer hF j⟩

def signed (X : Nat) := 2*X

theorem lower (S : Nat → Nat)
    (hu : ∀ H, 2*H + signed H ≤ S H + mass signed H H)
    (hh : 2 ≤ H) : H ≤ 2*S H := by
  have t := tail (E:=signed) (H:=H) (M:=2) (fun _ => Nat.le_refl _) (by decide) (H-2)
  rw [show 2+(H-2)=H by omega] at t
  have h := hu H
  simp [mass,signed] at t h
  omega

def Relative (E S : Nat → Nat) := ∀ q : Nat, 0 < q → ∃ N, ∀ H, N ≤ H → q * E H ≤ S H

theorem normalize (S : Nat → Nat) (hu : ∀ H, S H ≤ 2*H)
    (hl : ∀ H, 2 ≤ H → H ≤ 2*S H) : Relative E S ↔ Small E := by
  constructor
  · intro h q hq
    obtain ⟨N,n⟩ := h (2*q) (by omega)
    refine ⟨N,fun H hH => ?_⟩
    have := Nat.le_trans (n H hH) (hu H)
    rw [Nat.mul_assoc] at this
    omega
  · intro h q hq
    obtain ⟨N,n⟩ := h (2*q) (by omega)
    refine ⟨N+2,fun H hH => ?_⟩
    have := Nat.le_trans (n H (by omega)) (hl H (by omega))
    rw [Nat.mul_assoc] at this
    omega

#print axioms telescope
#print axioms tail
#print axioms headBound
#print axioms transfer
#print axioms both
#print axioms lower
#print axioms normalize
end Scale68
