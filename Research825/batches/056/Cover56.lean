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

namespace Cover56

variable {V E : Type}

structure Stars (V E : Type) where
  a : V → E
  b : V → E
  c : V → E
  seen : ∀ e, ∃ v, a v = e ∨ b v = e ∨ c v = e

abbrev Mark (E : Type) := E → Nat

def Perfect (s : Stars V E) (f : Mark E) : Prop :=
  ∀ v, f (s.a v) + f (s.b v) + f (s.c v) = 1

structure Five (s : Stars V E) where
  f : Mark E
  g : Mark E
  h : Mark E
  i : Mark E
  j : Mark E
  pf : Perfect s f
  pg : Perfect s g
  ph : Perfect s h
  pi : Perfect s i
  pj : Perfect s j

variable {s : Stars V E}

def score (F : Five s) (e : E) := F.f e + F.g e + F.h e + F.i e + F.j e

def Covers (F : Five s) := ∀ e, 1 ≤ score F e

def Double (F : Five s) (x : Mark E) := Perfect s x ∧ ∀ e, score F e + x e = 2

def completion (F : Five s) : Mark E := fun e => 2 - score F e

theorem bit {x : Mark E} (h : Perfect s x) (e : E) : x e ≤ 1 := by
  obtain ⟨v,hv⟩ := s.seen e
  have t := h v
  rcases hv with a|a|a <;> rw [← a] <;> omega

theorem total (F : Five s) (v : V) :
    score F (s.a v) + score F (s.b v) + score F (s.c v) = 5 := by
  have h1 := F.pf v
  have h2 := F.pg v
  have h3 := F.ph v
  have h4 := F.pi v
  have h5 := F.pj v
  unfold score
  omega

theorem drop {F : Five s} {x : Mark E} (d : Double F x) : Covers F := by
  intro e
  have h := bit d.1 e
  have j := d.2 e
  omega

theorem ceiling {F : Five s} {x : Mark E} (d : Double F x) (e : E) :
    score F e ≤ 2 := by
  have j := d.2 e
  omega

theorem extend {F : Five s} (h : ∀ e, score F e ≤ 2) : Double F (completion F) := by
  constructor
  · intro v
    have t := total F v
    have a := h (s.a v)
    have b := h (s.b v)
    have c := h (s.c v)
    unfold completion
    omega
  · intro e
    unfold completion
    have t := h e
    omega

theorem exact {F : Five s} :
    (∃ x, Double F x) ↔ ∀ e, score F e ≤ 2 :=
  ⟨fun ⟨_,d⟩ => ceiling d, fun h => ⟨_, extend h⟩⟩

theorem forced {F : Five s} {x : Mark E} (d : Double F x) : x = completion F := by
  funext e
  have t := d.2 e
  unfold completion
  omega

theorem noTriple {F : Five s} (h : ∀ e, score F e ≤ 2) (e : E) :
    ¬ (F.f e = 1 ∧ F.g e = 1 ∧ F.h e = 1) := by
  have t := h e
  unfold score at t
  omega

theorem fan {F : Five s} {x : Mark E} (d : Double F x) :
    ∀ e, ¬ (F.f e = 1 ∧ F.g e = 1 ∧ F.h e = 1) :=
  noTriple (ceiling d)

theorem tripleBound {F : Five s} (h : Covers F) (e : E) : score F e ≤ 3 := by
  obtain ⟨v,hv⟩ := s.seen e
  have t := total F v
  have a := h (s.a v)
  have b := h (s.b v)
  have c := h (s.c v)
  rcases hv with a|a|a <;> rw [← a] <;> omega

theorem badStars {F : Five s} (h : Covers F) (v : V) :
    score F (s.a v) = 3 ↔ score F (s.b v) = 1 ∧ score F (s.c v) = 1 := by
  have t := total F v
  have a := h (s.a v)
  have b := h (s.b v)
  have c := h (s.c v)
  omega

#print axioms bit
#print axioms total
#print axioms drop
#print axioms ceiling
#print axioms extend
#print axioms exact
#print axioms forced
#print axioms noTriple
#print axioms fan
#print axioms tripleBound
#print axioms badStars
end Cover56
