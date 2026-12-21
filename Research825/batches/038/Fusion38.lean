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

namespace Fusion38

def P (x : Nat) := ∃ k : Nat, x = 2^k

theorem pos {x} (h : P x) : 0 < x := by
  obtain ⟨k,rfl⟩ := h
  exact Nat.pow_pos (by decide)

theorem twice {x} (h : P x) : P (2*x) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

theorem half {x} (h : P (2*x)) : P x := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => simp at hk; omega
  | succ k => rw [Nat.pow_succ] at hk; exact ⟨k,by omega⟩

theorem jump {x y} (h : P x) (g : P y) (l : x < y) : 2*x ≤ y := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  have ij : i+1 ≤ j := by
    apply Classical.byContradiction; intro e
    have := Nat.pow_le_pow_right (show (2 : Nat) > 0 by decide) (show j ≤ i by omega)
    omega
  have := Nat.pow_le_pow_right (show (2 : Nat) > 0 by decide) ij
  rw [Nat.pow_succ] at this
  omega

inductive F (D : Nat) : Nat → Prop
  | zero : F D 0
  | fuse {a b q} : F D a → F D b → a < b+D → b < a+D → 2*q = a+b+D → F D q

def S (D q : Nat) : Prop :=
  (q < D → P (D-q) ∧ (q = 0 ∨ D ≤ 2*q)) ∧
  (D ≤ q → 2*q < 3*D →
    ∃ g h : Nat, P g ∧ P h ∧ h ≤ g ∧ 2*g ≤ D ∧ 2*q+g+h = 3*D)

theorem splitGap {D q} (e : D%2=0) (h : P (3*D-2*q))
    (l : D ≤ q) (u : 2*q < 3*D) :
    ∃ g t : Nat, P g ∧ P t ∧ t ≤ g ∧ 2*g ≤ D ∧ 2*q+g+t = 3*D := by
  let g := (3*D-2*q)/2
  have hg : 2*g = 3*D-2*q := by unfold g; omega
  have hp := half (x:=g) (hg.symm ▸ h : P (2*g))
  exact ⟨g,g,hp,hp,by omega,by omega,by omega⟩

theorem step {D a b q} (p : P D) (e : D%2=0) (ab : a ≤ b) (near : b < a+D)
    (eq : 2*q = a+b+D) (sa : S D a) (sb : S D b) : S D q := by
  have dp := pos p
  constructor
  · intro l
    have ha := sa.1 (by omega)
    have hb := sb.1 (by omega)
    have a0 : a = 0 := by omega
    exact ⟨half (by rw [show 2*(D-q) = D-b by omega]; exact hb.1), Or.inr (by omega)⟩
  intro l u
  obtain ⟨pa,ha⟩ := sa.1 (by omega)
  have a2 : D ≤ 2*a := by omega
  by_cases small : b < D
  · have pb := (sb.1 small).1
    exact ⟨D-a,D-b,pa,pb,by omega,by omega,by omega⟩
  obtain ⟨g,h,pg,ph,hg,gd,bs⟩ := sb.2 (by omega) (by omega)
  by_cases aeq : D = 2*a
  · have ge : g%2=0 := by
      by_cases hlt : h < g
      · obtain ⟨i,hi⟩ := pg
        have := pos ph
        cases i with
        | zero => simp at hi; omega
        | succ i => rw [Nat.pow_succ] at hi; omega
      · omega
    have gh := half (x:=g/2) (by rw [show 2*(g/2)=g by omega]; exact pg)
    have hh := half (x:=h/2) (by rw [show 2*(h/2)=h by omega]; exact ph)
    exact ⟨g/2,h/2,gh,hh,by omega,by omega,by omega⟩
  have a4 := jump (twice pa) p (by omega)
  have geq : 2*g = D := by
    apply Classical.byContradiction; intro hh
    have := jump (twice pg) p (by omega)
    omega
  apply splitGap e _ l u
  by_cases eq4 : 4*(D-a) = D
  · apply half
    rw [show 2*(3*D-2*q)=h by omega]
    exact ph
  have a8 := jump (twice (twice pa)) p (by omega)
  have heq : h = g := by
    apply Classical.byContradiction; intro hh
    have := jump ph pg (by omega)
    omega
  rw [show 3*D-2*q = D-a by omega]
  exact pa

theorem shape {D q} (p : P D) (e : D%2=0) (f : F D q) : S D q := by
  induction f with
  | zero =>
    have := pos p
    exact ⟨fun _ => ⟨by simpa using p,Or.inl rfl⟩,fun h => by omega⟩
  | @fuse a b q _ _ l r eq sa sb =>
    by_cases h : a ≤ b
    · exact step p e h r eq sa sb
    · exact step p e (by omega) l (by omega) sb sa

theorem ladder {D} (p : P D) (x : Nat) (l : x < D) (h : P (D-x)) : F D x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · rw [z]; exact F.zero
    have := jump h p (by omega)
    have g := ih (2*x-D) (by omega) (by omega) (by rw [show D-(2*x-D) = 2*(D-x) by omega]; exact twice h)
    exact F.fuse F.zero g (by omega) (by omega) (by omega)

theorem origin {D q t} (p : P D) (e : D%2=0) (pt : P t) (m : 2*t ≤ D)
    (f : F D q) (l : 3*D ≤ 2*q+2*t) (u : 2*q+t < 3*D) :
    F D (2*q+t-2*D) := by
  obtain ⟨g,h,pg,ph,hg,_,eq⟩ := (shape p e f).2 (by omega) (by omega)
  have := pos ph
  have gt : g=t := by
    by_cases d : g < t
    · have := jump pg pt d
      omega
    by_cases b : t < g
    · have := jump pt pg b
      omega
    omega
  apply ladder p _ (by omega)
  rw [show D-(2*q+t-2*D)=h by omega]
  exact ph

#print axioms pos
#print axioms twice
#print axioms half
#print axioms jump
#print axioms splitGap
#print axioms step
#print axioms shape
#print axioms ladder
#print axioms origin

end Fusion38
