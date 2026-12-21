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

namespace Balance55

abbrev Seq := Nat → Nat

def shift (g : Seq) : Seq := fun i => g (i+1)

def dist (g : Seq) : Nat → Nat
  | 0 => 0
  | k+1 => dist g k + g k

def weight (g : Seq) : Nat → Nat
  | 0 => 0
  | k+1 => (k+1)*g 0 + weight (shift g) k

def shellSum (L R : Seq) : Nat → Nat
  | 0 => 0
  | k+1 => shellSum L R k + (L (k+1) + R (k+1))

def balanced (c : Nat) (L R : Seq) (k : Nat) :=
  2*k*c = shellSum L R k

structure Window (c : Nat) (L R u v : Seq) (K : Nat) : Prop where
  left : L 0 = c
  right : R 0 = c
  down : ∀ i, i < K → L (i+1) + u i = L i
  up : ∀ i, i < K → R i + v i = R (i+1)

variable {c k K : Nat} {L R u v : Seq}

theorem shiftDist (g : Seq) (k : Nat) : dist g (k+1) = g 0 + dist (shift g) k := by
  induction k with
  | zero => simp [dist]
  | succ k ih =>
    rw [dist, ih, dist, Nat.add_assoc]
    rfl

theorem weightStep (g : Seq) (k : Nat) :
    weight g (k+1) = weight g k + dist g (k+1) := by
  induction k generalizing g with
  | zero => simp [weight,dist]
  | succ k ih =>
    rw [shiftDist, weight, ih (shift g), weight, Nat.succ_mul]
    omega

theorem distances (w : Window c L R u v K) (h : k ≤ K) :
    L k + dist u k = c ∧ c + dist v k = R k := by
  induction k with
  | zero => simp [w.left,w.right,dist]
  | succ k ih =>
    obtain ⟨hl,hr⟩ := ih (by omega)
    have a := w.down k h
    have b := w.up k h
    rw [dist, dist]
    omega

theorem accounting (w : Window c L R u v K) (h : k ≤ K) :
    shellSum L R k + weight u k = 2*k*c + weight v k := by
  induction k with
  | zero => simp [shellSum,weight]
  | succ k ih =>
    obtain ⟨hl,hr⟩ := distances w h
    have s := ih (by omega)
    rw [shellSum, weightStep, weightStep v, Nat.mul_succ, Nat.add_mul]
    omega

theorem balanceIff (w : Window c L R u v K) (h : k ≤ K) :
    balanced c L R k ↔ weight u k = weight v k := by
  have a := accounting w h
  unfold balanced
  omega

theorem nextIff (h : balanced c L R k) :
    balanced c L R (k+1) ↔ L (k+1) + R (k+1) = 2*c := by
  unfold balanced at *
  rw [shellSum, Nat.mul_succ, Nat.add_mul]
  omega

theorem allIff (w : Window c L R u v K) :
    (∀ k, k ≤ K → balanced c L R k) ↔ (∀ i, i < K → u i = v i) := by
  constructor
  · intro h
    have eq : ∀ i, i ≤ K → dist u i = dist v i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have a := (balanceIff w hi).mp (h _ hi)
        have b := (balanceIff w (by omega : i ≤ K)).mp (h i (by omega))
        rw [weightStep, weightStep v] at a
        omega
    intro i hi
    have a := eq (i+1) hi
    have b := eq i (by omega)
    rw [dist, dist] at a
    omega
  · intro h
    have eq : ∀ i, i ≤ K → dist u i = dist v i := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => rw [dist, dist, ih (by omega), h i hi]
    intro i hi
    apply (balanceIff w hi).mpr
    induction i with
    | zero => rfl
    | succ i ih => rw [weightStep, weightStep v, ih (by omega), eq _ hi]

def primeTest (n : Nat) : Bool :=
  1 < n && (List.range n).all fun d => decide (d ≤ 1) || decide (n % d ≠ 0)

def sampleLeft (i : Nat) := [79,73,71].getD i 0
def sampleRight (i : Nat) := [79,83,89].getD i 0

theorem samplePrimes :
    ((List.range 19).map (fun i => 71+i)).filter primeTest = [71,73,79,83,89] := by
  decide

theorem sampleTwo : balanced 79 sampleLeft sampleRight 2 := by
  unfold balanced
  decide

theorem sampleOne : ¬ balanced 79 sampleLeft sampleRight 1 := by
  unfold balanced
  decide

#print axioms samplePrimes
#print axioms sampleTwo
#print axioms sampleOne
#print axioms shiftDist
#print axioms weightStep
#print axioms distances
#print axioms accounting
#print axioms balanceIff
#print axioms nextIff
#print axioms allIff
end Balance55
