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

/-! A parity certificate for binary differences. Vertices are indexed by
the last five trits in lexicographic order. The first makes their sum zero. -/
namespace OddLines

def digit (a j : Nat) : Nat :=
  if j = 0 then (3 - ((a/81 + a/27%3 + a/9%3 + a/3%3 + a%3) % 3)) % 3
  else a / 3^(5-j) % 3

def valid (a b c : Nat) : Bool :=
  let d := fun j => (digit b j + 3 - digit a j) % 3
  (List.range 6).all (fun j => decide (d j ≤ 1) &&
      decide ((digit a j + 2*d j) % 3 = digit c j)) &&
  decide (((List.range 6).map d).sum = 3)

def edges : List (Nat × Nat × Nat) :=
  [(216, 228, 240),
   (111, 121, 131),
   (1, 110, 216),
   (0, 13, 26),
   (8, 116, 224),
   (26, 116, 233),
   (8, 110, 221),
   (1, 14, 24),
   (0, 12, 24),
   (0, 111, 222),
   (12, 121, 230),
   (6, 115, 224),
   (14, 131, 221),
   (223, 233, 240),
   (8, 27, 58),
   (179, 213, 223),
   (177, 213, 222),
   (186, 189, 228),
   (49, 115, 199),
   (169, 179, 186),
   (8, 87, 169),
   (177, 199, 230),
   (6, 27, 57),
   (57, 87, 189),
   (13, 49, 58)]

set_option maxHeartbeats 5000000 in
theorem checked : edges.length = 25 ∧
    edges.all (fun e => valid e.1 e.2.1 e.2.2) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem odd (f : Nat → Nat) (h0 : f 0 = 1) :
    ∃ e ∈ edges, (f e.1 + f e.2.1 + f e.2.2) % 2 = 1 := by
  apply Classical.byContradiction
  intro hn
  have he (a b c : Nat) (hm : (a,b,c) ∈ edges) :
      f a + f b + f c = 2 * ((f a + f b + f c) / 2) := by
    have hh : (f a + f b + f c) % 2 ≠ 1 := fun h => hn ⟨(a,b,c),hm,h⟩
    omega
  have h1 := he 216 228 240 (by decide)
  have h2 := he 111 121 131 (by decide)
  have h3 := he 1 110 216 (by decide)
  have h4 := he 0 13 26 (by decide)
  have h5 := he 8 116 224 (by decide)
  have h6 := he 26 116 233 (by decide)
  have h7 := he 8 110 221 (by decide)
  have h8 := he 1 14 24 (by decide)
  have h9 := he 0 12 24 (by decide)
  have h10 := he 0 111 222 (by decide)
  have h11 := he 12 121 230 (by decide)
  have h12 := he 6 115 224 (by decide)
  have h13 := he 14 131 221 (by decide)
  have h14 := he 223 233 240 (by decide)
  have h15 := he 8 27 58 (by decide)
  have h16 := he 179 213 223 (by decide)
  have h17 := he 177 213 222 (by decide)
  have h18 := he 186 189 228 (by decide)
  have h19 := he 49 115 199 (by decide)
  have h20 := he 169 179 186 (by decide)
  have h21 := he 8 87 169 (by decide)
  have h22 := he 177 199 230 (by decide)
  have h23 := he 6 27 57 (by decide)
  have h24 := he 57 87 189 (by decide)
  have h25 := he 13 49 58 (by decide)

  omega

#print axioms checked
#print axioms odd
end OddLines
