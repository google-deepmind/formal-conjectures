/-
Copyright 2025 The Formal Conjectures Authors.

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
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 645

*References:*
- [erdosproblems.com/645](https://www.erdosproblems.com/645)
- [BrLa99] Brown, Tom C. and Landman, Bruce M., Monochromatic arithmetic progressions with large
  differences. Bull. Austral. Math. Soc. (1999), 21--35.
-/

@[expose] public section


namespace Erdos645

/--
If ℕ is $2$-coloured then there must exist a monochromatic three-term arithmetic progression
$x,x+d,x+2d$ such that $d>x$.

This was first proved by Brown and Landman [BrLa99], who in fact show that this is always possible
with $d>f(x)$ for any increasing function $f$.

This was formalized in Lean by Alexeev using Aristotle and ChatGPT.
-/
@[category research solved, AMS 5 11]
theorem erdos_645 (c : ℕ → Bool) : ∃ x d, 0 < x ∧ x < d ∧
    (∃ C, c x = C ∧ c (x + d) = C ∧ c (x + 2 * d) = C) := by
  have other {p q r : Bool} (hp : p ≠ q) (hr : r ≠ p) : r = q := by
    cases p <;> cases q <;> cases r <;> simp_all
  by_contra h
  have avoid (x y z : ℕ) (hx : 0 < x) (hy : 2 * x < y) (hz : x + z = 2 * y)
      (hxy : c y = c x) : c z ≠ c x := fun hxz =>
    h ⟨x, y - x, hx, by omega, c x, rfl, by rwa [show x + (y - x) = y by omega],
      by rwa [show x + 2 * (y - x) = z by omega]⟩
  obtain ⟨a, ha, hab⟩ : ∃ a : ℕ, 0 < a ∧ c a ≠ c (a + 2) := by
    by_cases e : c 1 = c 3
    · exact ⟨3, by decide, fun f => h ⟨1, 2, by decide, by decide, c 3, e, rfl, f.symm⟩⟩
    · exact ⟨1, by decide, e⟩
  -- The progressions through n and n + 1 share the endpoint 2 * n - a.
  have step (n : ℕ) (hn : 2 * (a + 2) ≤ n) (hc : c n = c a) : c (n + 1) = c a := by
    by_contra he
    have hz := avoid a n (2 * n - a) ha (by omega) (by omega) hc
    exact avoid (a + 2) (n + 1) (2 * n - a) (by omega) (by omega) (by omega)
      (other hab he) (other hab hz)
  have large (n : ℕ) (hn : 2 * (a + 2) ≤ n) : c n = c (a + 2) := other hab fun hc => by
    have tail (k : ℕ) : c (n + k) = c a := by
      induction k with
      | zero => exact hc
      | succ k ih => exact step (n + k) (by omega) ih
    exact h ⟨n, n + 1, by omega, by omega, c a, hc, tail _, tail _⟩
  exact h ⟨a + 2, 2 * (a + 2), by omega, by omega, _, rfl, large _ (by omega), large _ (by omega)⟩

end Erdos645
