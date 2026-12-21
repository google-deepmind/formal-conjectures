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

/-! Conditional transfer of the product-prime-divisor statement of Erdős 334.
B n stands for the natural floor of n^ε at a fixed positive real ε.
Using an arbitrary predicate on divisors makes primality unnecessary here. -/
namespace SmoothTransfer

def Smooth (P : Nat → Prop) (y a : Nat) : Prop :=
  ∀ p : Nat, P p → p ∣ a → p ≤ y

def Pointwise (P : Nat → Prop) (B : Nat → Nat) : Prop :=
  ∃ t : Nat, ∀ n : Nat, t ≤ n →
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a + b = n ∧ Smooth P (B n) (a*b)

def Uniform (P : Nat → Prop) (B : Nat → Nat) : Prop :=
  ∃ u : Nat, ∀ N : Nat, u ≤ N → ∀ n : Nat, 2 ≤ n → n ≤ N →
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a + b = n ∧ Smooth P (B N) a ∧ Smooth P (B N) b

theorem small (P : Nat → Prop) (a y : Nat) (ha : 0 < a) (h : a ≤ y) :
    Smooth P y a :=
  fun _ _ hd => Nat.le_trans (Nat.le_of_dvd ha hd) h

theorem transfer (P : Nat → Prop) (B : Nat → Nat)
    (mono : ∀ i j, i ≤ j → B i ≤ B j)
    (large : ∀ t : Nat, ∃ u : Nat, ∀ N : Nat, u ≤ N → t ≤ B N)
    (ext : Pointwise P B) : Uniform P B := by
  obtain ⟨t, ht⟩ := ext
  obtain ⟨u, hu⟩ := large t
  refine ⟨u, ?_⟩
  intro N hN n hn hnN
  by_cases h : t ≤ n
  · obtain ⟨a,b,ha,hb,hs,hp⟩ := ht n h
    refine ⟨a,b,ha,hb,hs,?_,?_⟩
    · intro p hpr hd
      exact Nat.le_trans (hp p hpr (Nat.dvd_trans hd (Nat.dvd_mul_right a b))) (mono n N hnN)
    · intro p hpr hd
      exact Nat.le_trans (hp p hpr (Nat.dvd_trans hd (Nat.dvd_mul_left b a))) (mono n N hnN)
  · have hB := hu N hN
    exact ⟨1,n-1,by omega,by omega,by omega,small P 1 _ (by omega) (by omega),
      small P (n-1) _ (by omega) (by omega)⟩

theorem reverse (P : Nat → Prop) (B : Nat → Nat)
    (prime : ∀ p a b : Nat, P p → p ∣ a*b → p ∣ a ∨ p ∣ b)
    (unif : Uniform P B) : Pointwise P B := by
  obtain ⟨u,hu⟩ := unif
  refine ⟨max 2 u, ?_⟩
  intro n hn
  obtain ⟨a,b,ha,hb,hs,h1,h2⟩ := hu n (by omega) n (by omega) (Nat.le_refl n)
  refine ⟨a,b,ha,hb,hs,?_⟩
  intro p hpr hd
  exact (prime p a b hpr hd).elim (h1 p hpr) (h2 p hpr)

#print axioms small
#print axioms transfer
#print axioms reverse
end SmoothTransfer
