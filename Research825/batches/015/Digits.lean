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

/-! Digit and cube identities for local 080, Green 56. -/
namespace Digits

def width (L : Nat) := (L + 1) / 2

structure Pair (L : Nat) where
  hi : Nat
  lo : Nat
  hhi : hi < width L
  hlo : lo < width L

variable {p L : Nat}

def val (a : Pair L) := L * a.hi + a.lo

theorem density (hL : 2 ≤ L) (hp : p < (L+1)*(L+1)) :
    p < 9 * (width L * width L) := by
  have h : L + 1 ≤ 3 * width L := by unfold width; omega
  calc
    p < (L+1)*(L+1) := hp
    _ ≤ (3 * width L) * (3 * width L) := Nat.mul_le_mul h h
    _ = 9 * (width L * width L) := by
      rw [Nat.mul_mul_mul_comm]

theorem small (x y : Nat) (hx : x < width L) (hy : y < width L) :
    x + y < L := by
  unfold width at *
  omega

theorem add_val (a b : Pair L) :
    val a + val b = L * (a.hi + b.hi) + (a.lo + b.lo) := by
  unfold val
  rw [Nat.mul_add]
  omega

theorem no_wrap (hp : L*L ≤ p) (a b : Pair L) : val a + val b < p := by
  have hh := small _ _ a.hhi b.hhi
  have hl := small _ _ a.hlo b.hlo
  have h := Nat.mul_le_mul_left L hh
  rw [Nat.mul_succ] at h
  rw [add_val]
  omega

theorem split_sum (hp : L*L ≤ p) (a b c d : Pair L)
    (h : (val a + val b) % p = (val c + val d) % p) :
    a.hi + b.hi = c.hi + d.hi ∧ a.lo + b.lo = c.lo + d.lo := by
  rw [Nat.mod_eq_of_lt (no_wrap hp a b), Nat.mod_eq_of_lt (no_wrap hp c d),
    add_val, add_val] at h
  have low := congrArg (fun n => n % L) h
  dsimp only at low
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (small _ _ a.hlo b.hlo),
    Nat.mod_eq_of_lt (small _ _ c.hlo d.hlo)] at low
  rw [low] at h
  have hl := small _ _ a.hlo b.hlo
  exact ⟨Nat.mul_left_cancel (by omega : 0 < L) (Nat.add_right_cancel h), low⟩

theorem unique (hp : L*L ≤ p) (a b : Pair L) (h : val a % p = val b % p) :
    a = b := by
  have ha := no_wrap hp a a
  have hb := no_wrap hp b b
  rw [Nat.mod_eq_of_lt (by omega : val a < p), Nat.mod_eq_of_lt (by omega : val b < p)] at h
  have hu := split_sum hp a a b b (by rw [h])
  cases a; cases b
  simp only [Pair.mk.injEq] at *
  omega


def Face (p : Nat) (a b c d : Pair L) : Prop :=
  (val a + val d) % p = (val b + val c) % p

theorem weighted (hp : L*L ≤ p) {a b c d : Pair L}
    (h : Face p a b c d) (r : Nat) :
    a.hi*r + d.hi*r = b.hi*r + c.hi*r := by
  rw [← Nat.add_mul, ← Nat.add_mul, (split_sum hp a d b c h).1]

/-- Vertex numbers are 0,1,2,3,4,5,6,7 with step bits 1,2,4. -/
theorem cube (hp : L*L ≤ p) (x : Fin 8 → Pair L)
    (h0 : Face p (x 0) (x 1) (x 2) (x 3))
    (h4 : Face p (x 4) (x 5) (x 6) (x 7))
    (h1 : Face p (x 1) (x 3) (x 5) (x 7))
    (h2 : Face p (x 2) (x 3) (x 6) (x 7))
    (y r s t : Nat) :
    (x 0).hi*y + (x 3).hi*(y+r+s) + (x 5).hi*(y+r+t) + (x 6).hi*(y+s+t) =
    (x 1).hi*(y+r) + (x 2).hi*(y+s) + (x 4).hi*(y+t) + (x 7).hi*(y+r+s+t) := by
  have b0 := weighted hp h0 y
  have b4 := weighted hp h4 y
  have br := weighted hp h1 r
  have bs := weighted hp h2 s
  have bt := weighted hp h4 t
  simp only [Nat.mul_add]
  omega

#print axioms density
#print axioms small
#print axioms add_val
#print axioms no_wrap
#print axioms split_sum
#print axioms unique
#print axioms weighted
#print axioms cube
end Digits
