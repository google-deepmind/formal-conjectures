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

namespace Pair66

def Prime (p : Nat) := 1 < p ∧ ∀ d, 1 < d → d < p → p%d ≠ 0

def Many (P : Nat → Prop) := ∀ N, ∃ p, N < p ∧ P p

def Gap (k p : Nat) := Prime p ∧ Prime (p+2*k)
def Safe (p : Nat) := Prime p ∧ Prime (2*p+1)
def Cousin (p : Nat) := Prime p ∧ Prime (p+4)
def Next (p q : Nat) := Prime p ∧ Prime q ∧ ∀ r, p < r → r < q → ¬Prime r

variable {p k : Nat}

theorem odd (h : Prime p) (a : 2 < p) : p%2 = 1 := by
  have t := h.2 2 (by decide) a
  omega

theorem modSix (h : Prime p) (a : 3 < p) : p%6 = 1 ∨ p%6 = 5 := by
  have t := odd h (by omega)
  have f := h.2 3 (by decide) a
  omega

theorem gapPattern (h : Gap k p) (a : 3 < p) :
    (k%3=0 ∧ p%6=(p+2*k)%6) ∨ (k%3=1 ∧ p%6=5 ∧ (p+2*k)%6=1) ∨
    (k%3=2 ∧ p%6=1 ∧ (p+2*k)%6=5) := by
  have t := modSix h.1 a
  have f := modSix h.2 (by omega)
  omega

theorem gapMid (h : Gap k p) (a : 3 < p) (b : k%3 ≠ 0) : (p+k)%3=0 := by
  rcases gapPattern h a with c|c|c <;> omega

theorem manyGap : Many (Gap k) ↔
    (k%3 ≠ 1 ∧ Many (fun t => Gap k (6*t+1))) ∨
    (k%3 ≠ 2 ∧ Many (fun t => Gap k (6*t+5))) := by
  constructor
  · intro h
    classical
    by_cases w : ∀ N, ∃ t, N < t ∧ k%3 ≠ 1 ∧ Gap k (6*t+1)
    · obtain ⟨_,_,a,_⟩ := w 0
      left
      refine ⟨a,?_⟩
      intro N
      obtain ⟨t,l,_,q⟩ := w N
      exact ⟨t,l,q⟩
    · have a : ∃ K, ¬∃ t, K < t ∧ k%3 ≠ 1 ∧ Gap k (6*t+1) := by
        apply Classical.byContradiction
        intro z
        apply w
        intro K
        exact Classical.byContradiction (fun u => z ⟨K,u⟩)
      obtain ⟨K,f⟩ := a
      have alt : ∀ N, ∃ t, N < t ∧ k%3 ≠ 2 ∧ Gap k (6*t+5) := by
        intro N
        obtain ⟨p,l,j⟩ := h (6*(K+N)+6)
        have u := gapPattern j (by omega)
        have z := modSix j.1 (by omega)
        by_cases c : p%6=1
        · exact False.elim (f ⟨p/6,by omega,by omega,by rw [show 6*(p/6)+1=p by omega];exact j⟩)
        · exact ⟨p/6,by omega,by omega,by rw [show 6*(p/6)+5=p by omega];exact j⟩
      obtain ⟨_,_,z,_⟩ := alt 0
      right
      refine ⟨z,?_⟩
      intro N
      obtain ⟨t,l,_,q⟩ := alt N
      exact ⟨t,l,q⟩
  · rintro (⟨_,a⟩|⟨_,a⟩) N
    · obtain ⟨t,l,q⟩ := a N
      exact ⟨_,by show N < 6*t+1;omega,q⟩
    · obtain ⟨t,l,q⟩ := a N
      exact ⟨_,by show N < 6*t+5;omega,q⟩

theorem gapTwo (p : Nat) : Gap 2 p ↔ Cousin p := Iff.rfl

theorem cousinForm (h : Cousin p) (a : 3 < p) :
    ∃ t, p=6*t+1 ∧ p+4=6*t+5 := by
  have s := gapPattern ((gapTwo p).mpr h) a
  exact ⟨p/6,by omega,by omega⟩

theorem safeForm (h : Safe p) (a : 3 < p) :
    ∃ t, p=6*t+5 ∧ 2*p+1=12*t+11 := by
  have s := modSix h.1 a
  have f := h.2.2 3 (by decide) (by omega)
  exact ⟨p/6,by omega,by omega⟩

theorem disjoint (h : Cousin p) (h' : Safe p) : p = 3 := by
  have k := h.1.1
  have q := h.2.2 2 (by decide) (by omega)
  by_cases a : 3 < p
  · obtain ⟨t,b,_⟩ := cousinForm h a
    obtain ⟨u,c,_⟩ := safeForm h' a
    omega
  · omega

theorem consecutive (h : Cousin p) (a : 3 < p) : Next p (p+4) := by
  obtain ⟨t,b,_⟩ := cousinForm h a
  refine ⟨h.1,h.2,?_⟩
  intro r l u hr
  have j := modSix hr (by omega)
  omega

theorem manyNext : Many Cousin ↔ Many (fun p => Next p (p+4)) := by
  constructor
  · intro h N
    obtain ⟨p,a,b⟩ := h (N+3)
    exact ⟨p,by omega,consecutive b (by omega)⟩
  · intro h N
    obtain ⟨p,a,b,c,_⟩ := h N
    exact ⟨p,a,b,c⟩

theorem manyCousin : Many Cousin ↔ Many (fun t => Prime (6*t+1) ∧ Prime (6*t+5)) := by
  constructor
  · intro h N
    obtain ⟨p,a,b⟩ := h (6*N+6)
    obtain ⟨t,c,d⟩ := cousinForm b (by omega)
    exact ⟨t,by omega, c ▸ b.1, by rw [←d]; exact b.2⟩
  · intro h N
    obtain ⟨t,a,b,c⟩ := h N
    exact ⟨6*t+1,by omega,b,c⟩

theorem manySafe : Many Safe ↔ Many (fun t => Prime (6*t+5) ∧ Prime (12*t+11)) := by
  constructor
  · intro h N
    obtain ⟨p,a,b⟩ := h (6*N+6)
    obtain ⟨t,c,d⟩ := safeForm b (by omega)
    exact ⟨t,by omega,c ▸ b.1,by rw [←d]; exact b.2⟩
  · intro h N
    obtain ⟨t,a,b,c⟩ := h N
    refine ⟨6*t+5,by omega,b,?_⟩
    rw [show 2*(6*t+5)+1=12*t+11 by omega]
    exact c

#print axioms manyGap
#print axioms odd
#print axioms modSix
#print axioms gapMid
#print axioms gapPattern
#print axioms gapTwo
#print axioms cousinForm
#print axioms safeForm
#print axioms disjoint
#print axioms consecutive
#print axioms manyNext
#print axioms manyCousin
#print axioms manySafe
end Pair66
