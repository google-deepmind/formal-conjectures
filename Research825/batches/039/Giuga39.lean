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

namespace Giuga39

def prod : List Nat → Nat
  | [] => 1
  | t :: s => t * prod s

def cof : List Nat → Nat
  | [] => 0
  | t :: s => t * cof s + prod s

def Valid (s : List Nat) := s.Nodup ∧ ∀ x ∈ s, 1 < x

def Seed (s : List Nat) :=
  Valid s ∧ 6 ≤ prod s ∧ (∀ x ∈ s, x+2 ≤ prod s) ∧ cof s + 1 = prod s

def Giuga (s : List Nat) := Valid s ∧ cof s = prod s + 1

def Covered (n : Nat) := ∃ s, Giuga s ∧ n ∈ s

theorem addLarge {s : List Nat} (v : Valid s) {t : Nat} (ht : 1 < t)
    (b : ∀ x ∈ s, x < t) : Valid (t :: s) := by
  constructor
  · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl t (b t h), v.1⟩
  · intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact e.symm ▸ ht
    · exact v.2 x e

theorem grow {s : List Nat} (h : Seed s) :
    Seed ((prod s+1) :: s) ∧ prod s < prod ((prod s+1) :: s) := by
  obtain ⟨v,m,b,e⟩ := h
  have big := Nat.mul_le_mul_left (prod s+1) (show 2 ≤ prod s by omega)
  simp only [Seed,prod,cof]
  refine ⟨⟨addLarge v (by omega) (by intro x hx; have := b x hx; omega), by omega, ?_, ?_⟩,
    by omega⟩
  · intro x hx
    rcases List.mem_cons.mp hx with ex | ex
    · omega
    · have := b x ex
      omega
  · have eq := congrArg (fun z => (prod s + 1)*z) e
    simp only [Nat.mul_add, Nat.mul_one] at eq
    omega

theorem close {s : List Nat} (h : Seed s) : Giuga ((prod s-1) :: s) := by
  obtain ⟨v,m,b,e⟩ := h
  refine ⟨addLarge v (by omega) (by intro x hx; have := b x hx; omega), ?_⟩
  have eq := congrArg (fun z => (prod s - 1)*z) e
  simp only [Nat.mul_add, Nat.mul_one] at eq
  simp only [prod,cof]
  omega

theorem doubleClose {s : List Nat} (h : Seed s) (t u : Nat)
    (gt : prod s < t) (tu : t < u) (eq : u*(t-prod s)+1 = t*prod s) :
    Giuga (u :: t :: s) := by
  obtain ⟨v,m,b,e⟩ := h
  have lt : ∀ x ∈ s, x < t := by intro x hx; have := b x hx; omega
  refine ⟨addLarge (addLarge v (by omega) lt) (by omega) ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with ex | ex
    · omega
    · exact Nat.lt_trans (lt x ex) tu
  · have a : t*cof s + prod s + (t-prod s) = t*prod s := by
      have z := congrArg (fun k => t*k) e
      simp only [Nat.mul_add,Nat.mul_one] at z
      omega
    have d := congrArg (fun k => u*k) a
    change u*(t*cof s + prod s + (t-prod s)) = u*(t*prod s) at d
    rw [Nat.mul_add] at d
    simp only [cof,prod]
    omega

theorem adjacent {s : List Nat} (h : Seed s) :
    Giuga ((2*prod s+1) :: (2*prod s-1) :: s) := by
  have m := h.2.1
  apply doubleClose h _ _ (by omega) (by omega)
  rw [show 2*prod s - 1 - prod s = prod s - 1 by omega]
  have a : (2*prod s+1)*(prod s-1+1) = (2*prod s+1)*prod s := by
    rw [show prod s-1+1 = prod s by omega]
  rw [Nat.mul_add, Nat.mul_one] at a
  have b : (2*prod s-1+2)*prod s = (2*prod s+1)*prod s := by
    rw [show 2*prod s - 1 + 2 = 2*prod s + 1 by omega]
  rw [Nat.add_mul] at b
  omega

def chain : Nat → List Nat
  | 0 => [3,2]
  | k+1 => (prod (chain k)+1) :: chain k

theorem good (k : Nat) : Seed (chain k) ∧ k+6 ≤ prod (chain k) := by
  induction k with
  | zero => simp [chain,Seed,Valid,prod,cof]
  | succ k ih =>
    rw [chain]
    exact ⟨(grow ih.1).1, Nat.lt_of_le_of_lt ih.2 (grow ih.1).2⟩

theorem four (k : Nat) :
    let p := prod (chain k)
    k+6 ≤ p ∧ Covered (p-1) ∧ Covered (p+1) ∧ Covered (2*p-1) ∧ Covered (2*p+1) := by
  obtain ⟨h,m⟩ := good k
  exact ⟨m,⟨_,close h,by simp⟩,⟨_,close (grow h).1,by simp⟩,
    ⟨_,adjacent h,by simp⟩,⟨_,adjacent h,by simp⟩⟩

#print axioms addLarge
#print axioms grow
#print axioms close
#print axioms doubleClose
#print axioms adjacent
#print axioms good
#print axioms four

end Giuga39
