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

namespace Ono44

inductive Integral : (Nat → Int) → Prop where
  | const (z : Int) : Integral (fun _ => z)
  | var : Integral (fun n => (n : Int))
  | add {f g} : Integral f → Integral g → Integral (fun n => f n + g n)
  | mul {f g} : Integral f → Integral g → Integral (fun n => f n * g n)

def affine (D k r n : Nat) := r + D * (k * n)

theorem product (a b d u v : Int) :
    (a + d*u) * (b + d*v) = a*b + d*(u*(b + d*v) + a*v) := by
  rw [Int.add_mul, Int.mul_add a b, Int.mul_add d, Int.mul_assoc d u, Int.mul_left_comm a d]
  omega

theorem difference {P : Nat → Int} (h : Integral P) (D k r : Nat) :
    ∃ Q, Integral Q ∧ ∀ n, P (affine D k r n) = P r + (D : Int) * Q n := by
  induction h with
  | const z => exact ⟨_, .const 0, by simp⟩
  | var =>
    refine ⟨_, .mul (.const (k : Int)) .var, ?_⟩
    simp [affine, Int.ofNat_add, Int.ofNat_mul]
  | add hf hg ihf ihg =>
    obtain ⟨u, hu, eu⟩ := ihf
    obtain ⟨v, hv, ev⟩ := ihg
    refine ⟨_, .add hu hv, ?_⟩
    intro n
    dsimp
    rw [eu, ev, Int.mul_add]
    omega
  | @mul f g hf hg ihf ihg =>
    obtain ⟨u, hu, eu⟩ := ihf
    obtain ⟨v, hv, ev⟩ := ihg
    refine ⟨_, .add (.mul hu (.add (.const (g r)) (.mul (.const (D : Int)) hv)))
      (.mul (.const (f r)) hv), ?_⟩
    intro n
    dsimp
    rw [eu, ev, product]

theorem clearDenominator {g : Nat → Int} {D : Nat} (hd : 0 < D)
    (hg : Integral (fun n => (D : Int) * g n)) (k r : Nat) :
    Integral (fun n => g (affine D k r n)) := by
  obtain ⟨Q, hQ, eq⟩ := difference hg D k r
  have he : (fun n => g (affine D k r n)) = fun n => g r + Q n := by
    funext n
    apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd))
    rw [Int.mul_add]
    exact eq n
  rw [he]
  exact .add (.const _) hQ

def Grows (g : Nat → Int) := ∀ M : Int, ∃ N : Nat, ∀ n, N ≤ n → M < g n
def Often (p : Nat → Prop) := ∀ N : Nat, ∃ n, N ≤ n ∧ p n

theorem advance {D k : Nat} (hd : 0 < D) (hk : 0 < k) (r n : Nat) :
    n ≤ affine D k r n :=
  Nat.le_trans (Nat.le_mul_of_pos_left n hk)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ r))

theorem along {D k : Nat} (hd : 0 < D) (hk : 0 < k) (r : Nat)
    {g : Nat → Int} (h : Grows g) : Grows (fun n => g (affine D k r n)) := by
  intro M
  obtain ⟨N, hN⟩ := h M
  exact ⟨N, fun n hn => hN _ (Nat.le_trans hn (advance hd hk r n))⟩

theorem reduce (p : Nat → Prop)
    (base : ∀ f : Nat → Int, Integral f → Grows f → Often (fun n => p (f n).toNat))
    {g : Nat → Int} {D : Nat} (hd : 0 < D)
    (hg : Integral (fun n => (D : Int) * g n)) (hp : Grows g)
    {k : Nat} (hk : 0 < k) (r : Nat) :
    Often (fun n => p (g (r + k*n)).toNat) := by
  have ht := base _ (clearDenominator hd hg k r) (along hd hk r hp)
  intro N
  obtain ⟨n, hn, hw⟩ := ht N
  refine ⟨D*n, Nat.le_trans hn (Nat.le_mul_of_pos_left _ hd), ?_⟩
  dsimp
  rw [Nat.mul_left_comm k D]
  exact hw

theorem restricted (p : Nat → Prop) {q : Nat} (hq : 0 < q)
    (base : ∀ f : Nat → Int, Grows f → (∀ n, 0 < f n) →
      (∃ Q, Integral Q ∧ ∀ n, f n = f 0 + (q : Int) * Q n) →
      Often (fun n => p (f n).toNat))
    {g : Nat → Int} {D : Nat} (hd : 0 < D)
    (hg : Integral (fun n => (D : Int) * g n)) (hp : Grows g)
    {k : Nat} (hk : 0 < k) (r : Nat) :
    Often (fun n => p (g (r + k*n)).toNat) := by
  refine reduce p ?_ hd hg hp hk r
  intro f hf grow
  obtain ⟨R, pos⟩ := grow 0
  obtain ⟨Q, hQ, eq⟩ := difference hf q 1 R
  have b : 0 < 1 := by decide
  have aux := base _ (along hq b R grow)
    (fun n => pos _ (Nat.le_add_right R _))
    ⟨Q, hQ, fun n => by simpa [affine] using eq n⟩
  intro N
  obtain ⟨n, hn, hw⟩ := aux N
  exact ⟨affine q 1 R n, Nat.le_trans hn (advance hq b R n), hw⟩

#print axioms restricted
#print axioms product
#print axioms difference
#print axioms clearDenominator
#print axioms advance
#print axioms along
#print axioms reduce

end Ono44
