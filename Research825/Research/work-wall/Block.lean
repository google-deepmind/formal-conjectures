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

/-! The 9-vertex block common to 392e, 392f and 395a.
For each i, bit i records membership in the proposed 2-dominating set.
A selected vertex satisfies its own constraint via the term 2 * bit.
We even count the external hub as selected, giving vertex 7 one free neighbor. -/

namespace WallBlock
def feasible (a b c d e f g h i : Bool) : Bool :=
  let v := Bool.toNat
  (2*v a + v f + v h >= 2) &&
  (2*v b + v c + v g + v f >= 2) &&
  (2*v c + v b + v e + v i >= 2) &&
  (2*v d + v h + v i >= 2) &&
  (2*v e + v c + v g + v f >= 2) &&
  (2*v f + v a + v b + v e >= 2) &&
  (2*v g + v b + v e + v i >= 2) &&
  (2*v h + v a + v d + 1 >= 2) &&
  (2*v i + v c + v d + v g >= 2)

def weight (a b c d e f g h i : Bool) : Nat :=
  let v := Bool.toNat
  v a + v b + v c + v d + v e + v f + v g + v h + v i

set_option maxHeartbeats 6000000 in
theorem lower : ∀ a b c d e f g h i : Bool,
    feasible a b c d e f g h i = true → 5 ≤ weight a b c d e f g h i := by
  decide +kernel

theorem sharp :
    feasible true true false false true false false true true = true ∧
    weight true true false false true false false true true = 5 := by
  decide +kernel

theorem joint (a b c d m upper : Nat)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hc : 5 ≤ c) (hd : 5 ≤ d)
    (hm : m ≤ 3+4*4) (hu : upper ≤ m + 30) :
    upper < 30 + a + b + c + d := by omega

#print axioms WallBlock.lower
#print axioms WallBlock.sharp
#print axioms WallBlock.joint
end WallBlock
