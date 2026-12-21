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
import FormalConjectures.Wikipedia.Mersenne

/-! A support criterion for the squarefreeness question at prime exponents. -/

namespace Batch093

theorem support_iff {p : ℕ} (hp : p.Prime) :
    Squarefree (mersenne p) ↔
      ∀ q : ℕ, q.Prime → q ∣ mersenne p → ¬ IsWieferichPrime q := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h q hq hd hw
    have hs := (Mersenne.sq_dvd_mersenne_iff_isWieferichPrime hp hq hd).mpr hw
    exact h q hq (by simpa only [pow_two] using hs)
  · intro h q hq hs
    have hd : q ∣ mersenne p := dvd_trans (dvd_mul_right q q) hs
    apply h q hq hd
    apply (Mersenne.sq_dvd_mersenne_iff_isWieferichPrime hp hq hd).mp
    rwa [pow_two]

#print axioms Mersenne.sq_dvd_mersenne_iff_isWieferichPrime
#print axioms support_iff

end Batch093
