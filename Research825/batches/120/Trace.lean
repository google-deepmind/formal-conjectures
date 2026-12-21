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
import FormalConjectures.Wikipedia.WallSunSun

/-! A trace test over rings with square-zero errors and the two exceptional primes. -/

namespace Batch120

theorem trace_test {R : Type*} [CommRing R] (a b z w v : R)
    (hu : (a - b) * v = 1) (hz : (z - a)^2 = 0)
    (hn : z * w = a * b) (hi : IsUnit a) :
    z + w = a + b ↔ z = a := by
  constructor
  · intro ht
    linear_combination v * z * ht - v * hn - v * hz - (z - a) * hu
  · intro he
    subst z
    have hw : w = b := by
      obtain ⟨u, rfl⟩ := hi
      simpa [← mul_assoc] using congrArg (fun x : R => (↑u⁻¹ : R) * x) hn
    rw [hw]

theorem exclude_two : ¬ IsWallSunSunPrime 2 := by
  intro h
  exact (by decide : ¬ (lucasNumber 2 ≡ 1 [ZMOD ((2 : ℤ)^2)])) h.lucasNumber_modeq

theorem exclude_five : ¬ IsWallSunSunPrime 5 := by
  intro h
  exact (by decide : ¬ (lucasNumber 5 ≡ 1 [ZMOD ((5 : ℤ)^2)])) h.lucasNumber_modeq

theorem witnesses (h : {p : ℕ | IsWallSunSunPrime p}.Infinite) :
    ∃ p, IsWallSunSunPrime p ∧ p ≠ 2 ∧ p ≠ 5 := by
  obtain ⟨p,hp⟩ := h.nonempty
  change IsWallSunSunPrime p at hp
  exact ⟨p,hp,fun he => exclude_two (he ▸ hp),fun he => exclude_five (he ▸ hp)⟩

#print axioms trace_test
#print axioms exclude_two
#print axioms exclude_five
#print axioms witnesses
end Batch120
