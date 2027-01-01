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
# Mathoverflow 514297

Do there exist positive integers $x, y, z, t$ satisfying $x^4 + 3y^4 = z^4 + t^4$?

*References:*
- [mathoverflow/514297](https://mathoverflow.net/questions/514297)
-/

@[expose] public section

namespace Mathoverflow514297

/-- Do there exist positive integers $x, y, z, t$ satisfying $x^4 + 3y^4 = z^4 + t^4$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_514297 :
    ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧ x^4 + 3 * y^4 = z^4 + t^4 := by
  sorry

end Mathoverflow514297
