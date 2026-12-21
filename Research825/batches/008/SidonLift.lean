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

/-! Indexed version of the Babai–Sós condition. The auxiliary and target
families have the same indices. All algebraic hypotheses are explicit. -/
namespace SidonLift

def Paired {X : Type} (x y z w : X) : Prop :=
  (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Weak {X G : Type} [Add G] (f : X → G) : Prop :=
  ∀ x y z w, f x + f y = f z + f w →
    Paired x y z w ∨ (x = y ∧ z = w)

structure Rules (G : Type) [Add G] : Prop where
  commute : ∀ a b : G, a + b = b + a
  swap : ∀ a b c d : G, a + b + (c + d) = a + c + (b + d)
  cancel : ∀ a b c : G, a + b = a + c → b = c

theorem pairSum {I G : Type} [Add G] (r : Rules G) (f : I → G)
    {i j k l : I} (p : Paired i j k l) : f i + f j = f k + f l := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact r.commute _ _

theorem lift {X I G Q : Type} [Add G] [Add Q] (r : Rules G)
    (label : X → I) (tag rep : I → G) (h : X → G) (π : G → Q)
    (hom : ∀ a b, π (a + b) = π a + π b)
    (coset : ∀ x, π (rep (label x) + h x) = π (rep (label x)))
    (unique : ∀ i j k l, π (rep i) + π (rep j) = π (rep k) + π (rep l) →
      Paired i j k l)
    (aux : Weak (fun x => tag (label x) + h x)) :
    Weak (fun x => rep (label x) + h x) := by
  intro x y z w eq
  have pq := congrArg π eq
  dsimp only at pq eq
  rw [hom, hom (rep (label z) + h z), coset, coset, coset, coset] at pq
  have p := unique _ _ _ _ pq
  rw [r.swap, r.swap (rep (label z)), pairSum r rep p] at eq
  have e := r.cancel _ _ _ eq
  apply aux
  dsimp only
  rw [r.swap, r.swap (tag (label z)), pairSum r tag p, e]

theorem distinct {X G : Type} [Add G] (f : X → G) (h : Weak f)
    {x y : X} (e : f x = f y) : x = y := by
  rcases h x y x x (by rw [e]) with (⟨_,u⟩ | ⟨_,u⟩) | ⟨u,_⟩
  · exact u.symm
  · exact u.symm
  · exact u

#print axioms distinct
#print axioms pairSum
#print axioms lift
end SidonLift
