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

/-! Local and long-run divisibility tests for decimal prime prefixes. -/
namespace Decimal33

/-- The suffix at index n+1 is p (n+1), with width d (p (n+1)). -/
def Step (a p d : Nat → Nat) : Prop :=
  ∀ n, a (n+1) = a n * 10 ^ d (p (n+1)) + p (n+1)

def Composite (x : Nat) : Prop := ∃ q, 1 < q ∧ q < x ∧ q ∣ x

theorem dropWidth (x w : Nat) : x * 10^w % 3 = x % 3 := by
  induction w with
  | zero => simp
  | succ w ih => rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

variable {a p d : Nat → Nat}

theorem reduce (hs : Step a p d) (n : Nat) :
    a (n+1) % 3 = (a n % 3 + p (n+1) % 3) % 3 := by
  rw [hs n, Nat.add_mod, dropWidth]

theorem growth (hs : Step a p d) (h0 : a 0 = 2)
    (hp : ∀ i, 2 ≤ p (i+1)) (n : Nat) : 2 + 2*n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have u := Nat.mul_le_mul_left (a n)
      (show 1 ≤ 10 ^ d (p (n+1)) from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at u
    rw [hs n]
    specialize hp n
    omega

theorem obstruction (hs : Step a p d) (h0 : a 0 = 2)
    (hp : ∀ i, 2 ≤ p (i+1)) (n : Nat) (hn : 0 < n) (h : a n % 3 = 0) :
    Composite (a n) := by
  have := growth hs h0 hp n
  exact ⟨3, by decide, by omega, Nat.dvd_of_mod_eq_zero h⟩

/-- In a tail avoiding multiples, each new suffix has the old residue. -/
theorem forced (hs : Step a p d) (n : Nat) (u : a n % 3 ≠ 0)
    (v : a (n+1) % 3 ≠ 0) (w : p (n+1) % 3 ≠ 0) :
    p (n+1) % 3 = a n % 3 ∧ a (n+1) % 3 = 3 - a n % 3 := by
  have e := reduce hs n
  omega

theorem alternate (hs : Step a p d) (n : Nat)
    (u : a n % 3 ≠ 0) (v : a (n+1) % 3 ≠ 0) (w : a (n+2) % 3 ≠ 0)
    (r : p (n+1) % 3 ≠ 0) (s : p (n+2) % 3 ≠ 0) :
    p (n+1) % 3 + p (n+2) % 3 = 3 := by
  obtain ⟨e,f⟩ := forced hs n u v r
  have g : p (n+2) % 3 = a (n+1) % 3 := (forced hs (n+1) v w s).1
  omega

def hit (x : Nat) : Nat := if x % 3 = 0 then 1 else 0

/-- Count exactly the indices n+1 through n+k. -/
def hits (a : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits a n k + hit (a (n+k+1))

theorem triple (hs : Step a p d) (n r : Nat) (nr : r ≠ 0)
    (e : p (n+1) % 3 = r) (f : p (n+2) % 3 = r) (g : p (n+3) % 3 = r) :
    a (n+3) % 3 = a n % 3 ∧
    hit (a (n+1)) + hit (a (n+2)) + hit (a (n+3)) = 1 := by
  have u := reduce hs n
  have v := reduce hs (n+1)
  have w := reduce hs (n+2)
  change a (n+2) % 3 = (a (n+1) % 3 + p (n+2) % 3) % 3 at v
  change a (n+3) % 3 = (a (n+2) % 3 + p (n+3) % 3) % 3 at w
  unfold hit
  rw [e] at u
  rw [f,u] at v
  rw [g,v] at w
  rw [w,v,u]
  have hr : r = 1 ∨ r = 2 := by omega
  have ha : a n % 3 = 0 ∨ a n % 3 = 1 ∨ a n % 3 = 2 := by omega
  rcases hr with hr|hr <;> rcases ha with ha|ha|ha <;> rw [hr,ha] <;> decide

theorem blocks (hs : Step a p d) (n k r : Nat) (nr : r ≠ 0)
    (h : ∀ j, j < 3*k → p (n+j+1) % 3 = r) :
    a (n+3*k) % 3 = a n % 3 ∧ hits a n (3*k) = k := by
  induction k with
  | zero => exact ⟨by simp, rfl⟩
  | succ k ih =>
    obtain ⟨z,s⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨e,t⟩ := triple hs (n+3*k) r nr
      (h (3*k) (by omega))
      (by rw [show n+3*k+2 = n+(3*k+1)+1 by omega]; exact h _ (by omega))
      (by rw [show n+3*k+3 = n+(3*k+2)+1 by omega]; exact h _ (by omega))
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨e.trans z, ?_⟩
    rw [hits,hits,hits,s]
    simp only [← Nat.add_assoc]
    rw [Nat.add_assoc k, Nat.add_assoc k]
    exact congrArg (fun x => k+x) t

/-- Only equal-residue pairs of arbitrarily late suffixes are needed. -/
theorem lateComposite (hs : Step a p d) (h0 : a 0 = 2)
    (hp : ∀ i, 2 ≤ p (i+1))
    (pairs : ∀ N, ∃ n, N < n ∧ p (n+1) % 3 = p (n+2) % 3 ∧ p (n+1) % 3 ≠ 0) :
    ∀ N, ∃ i, N < i ∧ Composite (a i) := by
  intro N
  obtain ⟨n, hn, e, r⟩ := pairs N
  by_cases u : a n % 3 = 0
  · exact ⟨n, hn, obstruction hs h0 hp n (by omega) u⟩
  by_cases v : a (n+1) % 3 = 0
  · exact ⟨n+1, by omega, obstruction hs h0 hp _ (by omega) v⟩
  by_cases w : a (n+2) % 3 = 0
  · exact ⟨n+2, by omega, obstruction hs h0 hp _ (by omega) w⟩
  have t := alternate hs n u v w r (by omega)
  omega

#print axioms dropWidth
#print axioms reduce
#print axioms growth
#print axioms obstruction
#print axioms forced
#print axioms alternate
#print axioms triple
#print axioms blocks
#print axioms lateComposite
end Decimal33
