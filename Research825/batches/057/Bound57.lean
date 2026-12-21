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

namespace Bound57

variable {X Y : Type} {k : Nat}

def Colours (k : Nat) (R : X → X → Prop) : Prop :=
  ∃ f : X → Fin k, ∀ x y, R x y → f x ≠ f y

def Cover (k : Nat) (R : X → X → Prop) : Prop :=
  ∃ C : Fin k → X → Prop, (∀ x, ∃ i, C i x) ∧
    ∀ i x y, C i x → C i y → ¬ R x y

theorem assignments {R : X → X → Prop} : Cover k R ↔ Colours k R := by
  constructor
  · rintro ⟨C,h,s⟩
    refine ⟨fun x => Classical.choose (h x), ?_⟩
    intro x y he eq
    have a := Classical.choose_spec (h x)
    have b := Classical.choose_spec (h y)
    change Classical.choose (h x) = Classical.choose (h y) at eq
    rw [eq] at a
    exact s _ x y a b he
  · rintro ⟨f,h⟩
    refine ⟨fun i x => f x = i, fun x => ⟨f x,rfl⟩, ?_⟩
    intro i x y a b e
    exact h x y e (a.trans b.symm)

theorem pull {R : X → X → Prop} {S : Y → Y → Prop}
    (j : X → Y) (step : ∀ x y, R x y → S (j x) (j y))
    (h : Colours k S) : Colours k R := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun x => f (j x),fun x y e => hf _ _ (step x y e)⟩

/-- Level n is the larger set of forbidden pairs, level n+1 the smaller. -/
structure Nets (X : Type) (R : Nat → X → X → Prop) where
  size : Nat → Nat
  site : (n : Nat) → Fin (size n) → X
  snap : (n : Nat) → X → Fin (size n)
  transfer : ∀ n x y, R (n+1) x y →
    R n (site n (snap n x)) (site n (snap n y))

variable {R : Nat → X → X → Prop}

def graph (A : Nets X R) (n : Nat) (i j : Fin (A.size n)) :=
  R n (A.site n i) (A.site n j)

theorem restrict (A : Nets X R) (n : Nat) (h : Cover k (R n)) :
    Colours k (graph A n) :=
  pull (A.site n) (fun _ _ e => e) (assignments.mp h)

theorem lift (A : Nets X R) (n : Nat) (h : Colours k (graph A n)) :
    Cover k (R (n+1)) :=
  assignments.mpr (pull (A.snap n) (A.transfer n) h)

theorem atSomeScale (A : Nets X R) :
    (∃ n, Cover k (R n)) ↔ ∃ n, Colours k (graph A n) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,restrict A n h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,lift A n h⟩

theorem obstruction (A : Nets X R) :
    ¬ (∃ n, Cover k (R n)) ↔ ∀ n, ¬ Colours k (graph A n) := by
  rw [atSomeScale A]
  exact not_exists

theorem threshold {d r e D t : Nat}
    (perturb : d ≤ r + 2*e) (fine : 2*e ≤ t) (far : D ≤ d + t) :
    D ≤ r + 2*t := by omega

def Small (k D : Nat) (d : X → X → Nat) :=
  ∃ f : X → Fin k, ∃ B, B < D ∧ ∀ x y, f x = f y → d x y ≤ B

theorem integerCriterion {d : X → X → Nat} {D : Nat} (hD : 0 < D) :
    Small k D d ↔ Colours k (fun x y => D ≤ d x y) := by
  constructor
  · rintro ⟨f,B,hB,h⟩
    refine ⟨f, ?_⟩
    intro x y e eq
    have s := h x y eq
    change D ≤ d x y at e
    omega
  · rintro ⟨f,h⟩
    refine ⟨f,D-1, by omega, ?_⟩
    intro x y eq
    have s : ¬ D ≤ d x y := fun e => h x y e eq
    omega

#print axioms assignments
#print axioms pull
#print axioms restrict
#print axioms lift
#print axioms atSomeScale
#print axioms obstruction
#print axioms threshold
#print axioms integerCriterion
end Bound57
