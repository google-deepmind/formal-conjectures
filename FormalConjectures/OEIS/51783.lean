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
# OEIS A051783

The sequence A051783 consists of the integers `k` such that `3^k + 2` is prime.
Maheswara Rao Valluri conjectured that `n = 3^k + 2` is prime if and only if
`2^((n-1)/2) ≡ -1 (mod n)`.

*References:*
- [OEIS A051783](https://oeis.org/A051783)
-/

@[expose] public section

namespace OeisA051783

/--
The number `n = 3^k + 2` is prime if and only if `2^((n-1)/2) ≡ -1 (mod n)`.
Note that for `n` to be prime, `n` must be at least 2.
-/
@[category research open, AMS 11]
theorem prime_iff_euler_criterion :
    ∀ k : ℕ,
      (Nat.Prime (3 ^ k + 2) ↔
        (2 : ZMod (3 ^ k + 2)) ^ ((3 ^ k + 2 - 1) / 2) = -1) := by
  sorry

end OeisA051783
