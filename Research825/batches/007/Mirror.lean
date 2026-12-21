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

/-! A coefficient induction for Green 28. We work in a nonnegative
weight domain, with the needed arithmetic laws specified explicitly.
Endpoint saturation and the coefficient identities are input hypotheses. -/
namespace Mirror

variable {W : Type} [OfNat W 0] [OfNat W 1] [Add W] [Mul W]

def Binary (x : W) : Prop := x = 0 ∨ x = 1

structure Laws (W : Type) [OfNat W 0] [OfNat W 1] [Add W] [Mul W] : Prop where
  left : ∀ x : W, 0 + x = x
  right : ∀ x : W, x + 0 = x
  trivialSum : ∀ x y : W, x + y = 0 → x = 0 ∧ y = 0
  cancel : ∀ x y z : W, x + y = x + z → y = z
  product : ∀ x y : W, Binary x → Binary y → Binary (x * y)

variable (L : Laws W)
include L

theorem boundary (x y u v : W) (h : x + y = u + v)
    (b : Binary (x + y)) (hv : x = 0 ∨ v = 0) (hu : y = 0 ∨ u = 0) :
    x = u ∧ y = v ∧ Binary x ∧ Binary y := by
  rcases hv with hx | hv <;> rcases hu with hy | hu
  · rw [hx, hy, L.left] at h
    obtain ⟨hu, hv⟩ := L.trivialSum u v h.symm
    exact ⟨hx.trans hu.symm, hy.trans hv.symm, Or.inl hx, Or.inl hy⟩
  · rw [hx, hu, L.left, L.left] at h
    rw [hx, L.left] at b
    exact ⟨hx.trans hu.symm, h, Or.inl hx, b⟩
  · rw [hy, hv, L.right, L.right] at h
    rw [hy, L.right] at b
    exact ⟨h, hy.trans hv.symm, b, Or.inl hy⟩
  · rw [hu, hv, L.left] at h
    obtain ⟨hx, hy⟩ := L.trivialSum x y h
    exact ⟨hx.trans hu.symm, hy.trans hv.symm, Or.inl hx, Or.inl hy⟩

/-- Add terms indexed by 1 through k to a boundary contribution. -/
def addTerms (f : Nat → W) (z : W) : Nat → W
  | 0 => z
  | i + 1 => f (i + 1) + addTerms f z i

theorem peel (f g : Nat → W) (x y : W) (k : Nat)
    (hfg : ∀ i, 1 ≤ i → i ≤ k → f i = g i ∧ Binary (f i))
    (h : addTerms f x k = addTerms g y k)
    (b : Binary (addTerms f x k)) : x = y ∧ Binary x := by
  induction k with
  | zero => exact ⟨h, b⟩
  | succ k ih =>
    obtain ⟨e, hb⟩ := hfg (k+1) (by omega) (by omega)
    rw [addTerms, addTerms, ← e] at h
    apply ih (fun i hi hi' => hfg i hi (by omega)) (L.cancel _ _ _ h)
    rw [addTerms] at b
    rcases hb with hz | ho
    · rwa [hz, L.left] at b
    · left
      rcases b with b0 | b1
      · exact (L.trivialSum _ _ b0).2
      · rw [ho] at b1
        exact L.cancel 1 _ 0 (b1.trans (L.right 1).symm)

/-- For n positive and both constant coefficients one this is [z^n](P Q). -/
def coeff (p q : Nat → W) (n : Nat) : W :=
  addTerms (fun i => p i * q (n - i)) (p n + q n) (n - 1)

/-- Here u,v are intended as the two reversed sequences. -/
theorem mirroredPrefix (p q u v : Nat → W) (t : Nat)
    (sat : ∀ i, 1 ≤ i → i ≤ t → (p i = 0 ∨ v i = 0) ∧ (q i = 0 ∨ u i = 0))
    (sym : ∀ i, 1 ≤ i → i ≤ t → coeff p q i = coeff u v i ∧ Binary (coeff p q i)) :
    ∀ n, 1 ≤ n → n ≤ t → p n = u n ∧ q n = v n ∧ Binary (p n) ∧ Binary (q n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn ht
    obtain ⟨eq, bin⟩ := sym n hn ht
    have low : ∀ i, 1 ≤ i → i ≤ n - 1 →
        p i * q (n-i) = u i * v (n-i) ∧ Binary (p i * q (n-i)) := by
      intro i h hi
      obtain ⟨pe, _, pb, _⟩ := ih i (by omega) h (by omega)
      obtain ⟨_, qe, _, qb⟩ := ih (n-i) (by omega) (by omega) (by omega)
      exact ⟨by rw [pe, qe], L.product _ _ pb qb⟩
    obtain ⟨e, b⟩ := peel L (fun i => p i * q (n-i)) (fun i => u i * v (n-i))
        (p n + q n) (u n + v n) (n-1) low eq bin
    exact boundary L _ _ _ _ e b (sat n hn ht).1 (sat n hn ht).2

#print axioms boundary
#print axioms peel
#print axioms mirroredPrefix
end Mirror
