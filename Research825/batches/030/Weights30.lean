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

/-! Explicit linear certificates for the balanced purity of qubit factors.
All inputs are integer, with the normalization weight left homogeneous. -/
namespace Weights30

structure Levels where
  z : Int
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def levels10 (x : Levels) : Levels :=
  ⟨x.z, 10*x.z + x.a, 45*x.z + 9*x.a + x.b,
   120*x.z + 36*x.a + 8*x.b + x.c,
   210*x.z + 84*x.a + 28*x.b + 7*x.c + x.d,
   252*x.z + 126*x.a + 56*x.b + 21*x.c + 6*x.d + x.e, 0⟩

def levels11 (x : Levels) : Levels :=
  ⟨x.z, 11*x.z + x.a, 55*x.z + 10*x.a + x.b,
   165*x.z + 45*x.a + 9*x.b + x.c,
   330*x.z + 120*x.a + 36*x.b + 8*x.c + x.d,
   462*x.z + 210*x.a + 84*x.b + 28*x.c + 7*x.d + x.e, 0⟩

def levels12 (x : Levels) : Levels :=
  ⟨x.z, 12*x.z + x.a, 66*x.z + 11*x.a + x.b,
   220*x.z + 55*x.a + 10*x.b + x.c,
   495*x.z + 165*x.a + 45*x.b + 9*x.c + x.d,
   792*x.z + 330*x.a + 120*x.b + 36*x.c + 8*x.d + x.e,
   924*x.z + 462*x.a + 210*x.b + 84*x.c + 28*x.d + 7*x.e + x.f⟩

def swap10 (y : Levels) :=
  2880*y.z - 864*y.a + 208*y.b - 24*y.c - 12*y.d + 5*y.e

def all10 (y : Levels) :=
  64*y.z - 32*y.a + 16*y.b - 8*y.c + 4*y.d - y.e

def swap11 (y : Levels) :=
  5280*y.z - 1200*y.a + 168*y.b + 20*y.c - 22*y.d + 5*y.e

def swap12 (y : Levels) :=
  63360*y.z - 10560*y.a + 480*y.b + 432*y.c - 136*y.d - 20*y.e + 15*y.f

theorem certificate10 (x : Levels) :
    2*((levels10 x).e - 384*x.z) = swap10 (levels10 x) + 3*all10 (levels10 x) +
      384*x.a + 128*x.b + 48*x.c := by
  simp only [levels10, swap10, all10]
  omega

theorem certificate11 (x : Levels) :
    5*((levels11 x).e - 528*x.z) = swap11 (levels11 x) +
      1260*x.a + 444*x.b + 156*x.c + 22*x.d := by
  simp only [levels11, swap11]
  omega

theorem certificate12 (x : Levels) :
    15*((levels12 x).f - 1320*x.z) = swap12 (levels12 x) +
      10560*x.a + 3720*x.b + 1512*x.c + 296*x.d + 20*x.e := by
  simp only [levels12, swap12]
  omega

def Positive (x : Levels) : Prop :=
  0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 ≤ x.e

theorem mean10 (x : Levels) (h : Positive x)
    (s : 0 ≤ swap10 (levels10 x)) (t : 0 ≤ all10 (levels10 x)) :
    32*252*x.z ≤ 21*(levels10 x).e := by
  unfold Positive at h
  have := certificate10 x
  omega

theorem mean11 (x : Levels) (h : Positive x) (s : 0 ≤ swap11 (levels11 x)) :
    8*462*x.z ≤ 7*(levels11 x).e := by
  unfold Positive at h
  have := certificate11 x
  omega

theorem mean12 (x : Levels) (h : Positive x) (s : 0 ≤ swap12 (levels12 x)) :
    10*924*x.z ≤ 7*(levels12 x).f := by
  unfold Positive at h
  have := certificate12 x
  omega

#print axioms certificate10
#print axioms certificate11
#print axioms certificate12
#print axioms mean10
#print axioms mean11
#print axioms mean12

end Weights30
