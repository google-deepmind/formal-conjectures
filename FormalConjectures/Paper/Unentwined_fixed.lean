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
module

public import FormalConjecturesUtil

/-!
# The Unentwined Hypothesis

*Reference:* [The Four UH Hypotheses](https://doi.org/10.5281/zenodo.24623735),
pp. 1–2, Definitions 1.1 and 1.2 and Conjecture 2.1.
-/

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Unentwined

abbrev Coord (n : ℕ) := Fin (2 ^ (n - 1)) → ℤ

structure Path (n : ℕ) where
  positive : 0 < n
  ζ : ℂ
  primitive : IsPrimitiveRoot ζ (2 ^ n)
  start : Coord n
  step : Coord n

def Path.coord {n : ℕ} (P : Path n) (j : ℤ) : Coord n :=
  fun h => P.start h + j * P.step h

def Path.eval {n : ℕ} (P : Path n) (a : Coord n) : ℂ :=
  ∑ h : Fin (2 ^ (n - 1)), (a h : ℂ) * P.ζ ^ h.val

def Path.point {n : ℕ} (P : Path n) (j : ℤ) := P.eval (P.coord j)
def pathIndices (k : ℤ) : Finset ℤ := Finset.Icc (min 0 k) (max 0 k)
def visited (K : Finset ℤ) := K.biUnion pathIndices
def Path.product {n : ℕ} (P : Path n) (k : ℤ) := ∏ j ∈ pathIndices k, P.point j

def Admissible {n : ℕ} (P : Path n) (K : Finset ℤ) : Prop :=
  P.eval P.start ≠ 0 ∧ P.eval P.step ≠ 0 ∧ K.Nonempty ∧ 0 ∉ K ∧
  (∀ j ∈ visited K, P.point j ≠ 0) ∧
  ∀ (j k : ℤ) (h l : Fin (2 ^ (n - 1))), j ∈ visited K → k ∈ visited K →
    (j, h) ≠ (k, l) → P.coord j h ≠ 0 → P.coord k l ≠ 0 →
    let u := (P.coord j h).natAbs; let v := (P.coord k l).natAbs
    Nat.Coprime u v ∧ ¬ (u ∣ v) ∧ ¬ (v ∣ u)

inductive Value {n : ℕ} (P : Path n) : Finset ℤ → ℂ → Prop where
  | leaf (k e : ℤ) (hk : k ≠ 0) (he : e ≠ 0) (hb : 0 < e ∨ P.product k ≠ 0) :
      Value P {k} (P.product k ^ e)
  | node {p : ℕ} (hp : 0 < p) (S : Fin p → Finset ℤ) (v : Fin p → ℂ)
      (e : ℤ) (he : e ≠ 0) (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
      (hv : ∀ i, Value P (S i) (v i)) (hb : 0 < e ∨ (∑ i, v i) ≠ 0) :
      Value P (Finset.univ.biUnion S) ((∑ i, v i) ^ e)

/-- Conjecture 2.1: recursive values on admissible pairwise disjoint nonempty
supports are nonzero and multiplicatively independent. -/
@[category research open, AMS 11]
theorem unentwined {n : ℕ} (P : Path n) (K : Finset ℤ) (hK : Admissible P K)
    {r : ℕ} (hr : 0 < r) (S : Fin r → Finset ℤ) (E : Fin r → ℂ)
    (hS : ∀ i, (S i).Nonempty ∧ S i ⊆ K)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hE : ∀ i, Value P (S i) (E i)) :
    (∀ i, E i ≠ 0) ∧ (∀ b : Fin r → ℤ, (∏ i, E i ^ b i) = 1 → ∀ i, b i = 0) := by
  sorry

end Unentwined
