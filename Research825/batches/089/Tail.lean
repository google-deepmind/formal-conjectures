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
import FormalConjectures.Wikipedia.LychrelNumbers

/-! Exact tail reduction with the initial palindrome check retained. -/

namespace Batch089

open LychrelNumbers

theorem tail_iff (n : ℕ) :
    IsLychrel10 n ↔ ¬ IsPalindrome10 n ∧ IsLychrel10 (lychrelStep n) := by
  constructor
  · intro h
    exact ⟨h 0, fun k => h (k + 1)⟩
  · rintro ⟨h, ht⟩ (_ | k)
    · exact h
    · exact ht k

theorem collision (m n : ℕ) (hm : ¬ IsPalindrome10 m) (hn : ¬ IsPalindrome10 n)
    (e : lychrelStep m = lychrelStep n) : IsLychrel10 m ↔ IsLychrel10 n := by
  rw [tail_iff m, tail_iff n, e]
  exact and_congr (iff_of_true hm hn) Iff.rfl

theorem seed : IsLychrel10 196 ↔ IsLychrel10 295 := by
  apply collision
  · unfold IsPalindrome10
    decide
  · unfold IsPalindrome10
    decide
  · decide

#print axioms tail_iff
#print axioms collision
#print axioms seed

end Batch089
