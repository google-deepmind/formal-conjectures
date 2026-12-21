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
/-! Kernel checks of 2-domination on two graphs from the literature.
See Eleven.md for the graph6 strings, source references and the calculations
of degree statistics, connectivity, WP and local independence. -/

namespace Eleven
def size (a b c d e f g h i j k : Bool) : Nat :=
  let v := Bool.toNat
  v a + v b + v c + v d + v e + v f + v g + v h + v i + v j + v k

-- J??FFfwt{__
def ok685 (a b c d e f g h i j k : Bool) : Bool :=
  let v := Bool.toNat
  (2*v a + v g + v h + v i + v j + v k >= 2) &&
  (2*v b + v g + v h + v i + v j >= 2) &&
  (2*v c + v g + v h + v i >= 2) &&
  (2*v d + v h + v i + v j + v k >= 2) &&
  (2*v e + v i >= 2) &&
  (2*v f + v j >= 2) &&
  (2*v g + v a + v b + v c + v h + v j >= 2) &&
  (2*v h + v a + v b + v c + v d + v g + v j >= 2) &&
  (2*v i + v a + v b + v c + v d + v e + v j >= 2) &&
  (2*v j + v a + v b + v d + v f + v g + v h + v i + v k >= 2) &&
  (2*v k + v a + v d + v j >= 2)
set_option maxHeartbeats 8000000 in
theorem lower685 : ∀ a b c d e f g h i j k : Bool,
    ok685 a b c d e f g h i j k = true → 6 ≤ size a b c d e f g h i j k := by
  decide +kernel

theorem upper685 :
    ok685 true true true true true true false false false false false = true ∧
    size true true true true true true false false false false false = 6 := by
  decide +kernel

#print axioms Eleven.lower685
#print axioms Eleven.upper685

-- JoZfnjtrwC?
def ok690 (a b c d e f g h i j k : Bool) : Bool :=
  let v := Bool.toNat
  (2*v a + v b + v c + v f + v g + v h + v i + v j >= 2) &&
  (2*v b + v a + v e + v f + v g + v h + v i + v j >= 2) &&
  (2*v c + v a + v e + v f + v g + v h + v i >= 2) &&
  (2*v d + v g + v h + v i >= 2) &&
  (2*v e + v b + v c + v j >= 2) &&
  (2*v f + v a + v b + v c + v g + v h + v i + v j >= 2) &&
  (2*v g + v a + v b + v c + v d + v f + v j + v k >= 2) &&
  (2*v h + v a + v b + v c + v d + v f + v i + v j >= 2) &&
  (2*v i + v a + v b + v c + v d + v f + v h + v j >= 2) &&
  (2*v j + v a + v b + v e + v f + v g + v h + v i >= 2) &&
  (2*v k + v g >= 2)
set_option maxHeartbeats 8000000 in
theorem lower690 : ∀ a b c d e f g h i j k : Bool,
    ok690 a b c d e f g h i j k = true → 5 ≤ size a b c d e f g h i j k := by
  decide +kernel

theorem upper690 :
    ok690 true true true true false false false false false false true = true ∧
    size true true true true false false false false false false true = 5 := by
  decide +kernel

#print axioms Eleven.lower690
#print axioms Eleven.upper690

end Eleven
