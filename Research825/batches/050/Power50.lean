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

namespace Power50

abbrev Triple := Nat × Nat × Nat

def height (t : Triple) := t.2.2

structure Data where
  good : Triple → Prop
  rad : Triple → Nat
  add : ∀ t, good t → t.1 + t.2.1 = height t
  positive : ∀ t, good t → 0 < rad t

def box (H : Nat) : List Triple :=
  (List.range H).flatMap fun c => (List.range (c+1)).map fun a => (a,c-a,c)

theorem inside {t : Triple} {H : Nat} (add : t.1 + t.2.1 = height t)
    (bound : height t < H) : t ∈ box H := by
  rcases t with ⟨a,b,c⟩
  change a+b=c at add
  exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr bound,
    List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),by simp [show c-a=b by omega]⟩⟩

theorem finiteBound (l : List Triple) : ∃ H, ∀ t ∈ l, height t < H := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨H,h⟩ := ih
    refine ⟨H + height a + 1,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with eq | e
    · subst t
      omega
    · have := h t e
      omega

theorem absorb {p q c r M : Nat}
    (exceptional : r^(q+p) ≤ c^q)
    (half : c^(2*q) < M * r^(2*q+p)) : r^p < M := by
  have cmp := Nat.pow_le_pow_left exceptional 2
  rw [← Nat.pow_mul, ← Nat.pow_mul, show (q+p)*2=p+(2*q+p) by omega,
      Nat.pow_add, Nat.mul_comm q 2] at cmp
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt cmp half)

theorem cutoff {p q c r M : Nat} (hp : 0 < p) (hq : 0 < q)
    (exceptional : r^(q+p) ≤ c^q)
    (half : c^(2*q) < M * r^(2*q+p)) : c < M^2 := by
  have rad := absorb exceptional half
  have pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) rad
  have p1 : p ≤ p*q := Nat.le_mul_of_pos_right _ hq
  have q1 : q ≤ p*q := Nat.le_mul_of_pos_left _ hp
  have p2 : (2*q+p)+p ≤ 2*(2*q*p) := by
    rw [Nat.mul_assoc 2 q p,Nat.mul_comm q p]
    omega
  by_cases zero : c = 0
  · rw [zero]
    exact Nat.pow_pos pos
  have lift := Nat.pow_le_pow_left (Nat.le_of_lt rad) (2*q+p)
  rw [← Nat.pow_mul, Nat.mul_comm p _, Nat.pow_mul] at lift
  have high : (c^(2*q))^p < (M*r^(2*q+p))^p := by
    have e := Nat.mul_lt_mul_of_pos_right half
      (Nat.pow_pos (n := p-1) (show 0 < c^(2*q) from Nat.pow_pos (by omega)))
    have f := Nat.mul_le_mul_left (M*r^(2*q+p)) (Nat.pow_le_pow_left (Nat.le_of_lt half) (p-1))
    have z := Nat.lt_of_lt_of_le e f
    rw [← Nat.pow_succ', ← Nat.pow_succ', show (p-1).succ=p by omega] at z
    exact z
  rw [Nat.mul_pow] at high
  have top := Nat.lt_of_lt_of_le high (Nat.mul_le_mul_left (M^p) lift)
  rw [← Nat.pow_mul, ← Nat.pow_add] at top
  have final := Nat.lt_of_lt_of_le top
    (Nat.pow_le_pow_right pos (show p+(2*q+p) ≤ 2*(2*q*p) by omega))
  rw [Nat.pow_mul M 2] at final
  apply Classical.byContradiction
  intro bad
  exact Nat.not_lt_of_le (Nat.pow_le_pow_left (Nat.le_of_not_gt bad) _) final

variable (D : Data)

def FiniteAt (p q : Nat) := ∃ l : List Triple, ∀ t, D.good t →
    D.rad t ^ (q+p) < height t ^ q → t ∈ l

def BoundedAt (p q : Nat) := ∃ M : Nat, ∀ t, D.good t →
    height t ^ q < M * D.rad t ^ (q+p)

def ClosedAt (p q : Nat) := ∃ l : List Triple, ∀ t, D.good t →
    D.rad t ^ (q+p) ≤ height t ^ q → t ∈ l

theorem finiteToBound {p q : Nat} (fin : FiniteAt D p q) : BoundedAt D p q := by
  obtain ⟨l,hl⟩ := fin
  obtain ⟨H,hH⟩ := finiteBound l
  refine ⟨H^q+2,?_⟩
  intro t ht
  have pos := Nat.pow_pos (n := q+p) (D.positive t ht)
  by_cases e : D.rad t ^ (q+p) < height t ^ q
  · have a := Nat.pow_le_pow_left (Nat.le_of_lt (hH t (hl t ht e))) q
    have d := Nat.le_mul_of_pos_right (H^q+2) pos
    omega
  · have a := Nat.mul_le_mul_right (D.rad t ^ (q+p)) (show 2 ≤ H^q+2 by omega)
    omega

theorem boundToClosed {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (bound : BoundedAt D p (2*q)) : ClosedAt D p q := by
  obtain ⟨M,hM⟩ := bound
  exact ⟨box (M^2),fun t ht e => inside (D.add t ht) (cutoff hp hq e (hM t ht))⟩

theorem closedToFinite {p q : Nat} (h : ClosedAt D p q) : FiniteAt D p q := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,fun t ht e => hl t ht (Nat.le_of_lt e)⟩

def Every (P : Nat → Nat → Prop) := ∀ p q, 0 < p → 0 < q → P p q

theorem equiv : Every (FiniteAt D) ↔ Every (BoundedAt D) := by
  constructor
  · exact fun h p q hp hq => finiteToBound D (h p q hp hq)
  · exact fun h p q hp hq =>
      closedToFinite D (boundToClosed D hp hq (h p (2*q) hp (by omega)))

theorem boundary : Every (FiniteAt D) ↔ Every (ClosedAt D) := by
  constructor
  · exact fun h p q hp hq =>
      boundToClosed D hp hq ((equiv D).mp h p (2*q) hp (by omega))
  · exact fun h p q hp hq => closedToFinite D (h p q hp hq)

#print axioms inside
#print axioms finiteBound
#print axioms absorb
#print axioms cutoff
#print axioms finiteToBound
#print axioms boundToClosed
#print axioms closedToFinite
#print axioms equiv
#print axioms boundary

end Power50
