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
# Sloane's binary self-dual code problem

Sloane asks whether a binary self-dual linear code of length $72$ and dimension $36$
can have minimum Hamming distance $16$. Duality uses the standard binary dot product.

Sloane also requires every codeword to have weight divisible by four. This follows
from Rains's Theorem 5 with $m = 3$, since every binary self-dual code with parameters
$[24m,12m,4m+4]$ is doubly even.

*References:*
* N. J. A. Sloane, *Is there a $(72,36)$ $d = 16$ self-dual code?*,
  [IEEE Trans. Inf. Theory 19 (1973), p. 251](https://doi.org/10.1109/TIT.1973.1054975).
* E. M. Rains, [Shadow bounds for self-dual codes](https://doi.org/10.1109/18.651000),
  Theorem 5, p. 136.
* J.-H. Baek and J.-L. Kim, *The automorphism group of a self-dual $[72,36,16]$ code
  has order at most 2*, [Sections 1 and 2](https://arxiv.org/abs/2612.10610).
-/

@[expose] public section

namespace SelfDualCode72

/-- The minimum distance of a linear code is the least weight of a nonzero word. -/
def HasMinimumDistance {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  IsLeast {w | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = w} d

/-- The minimum bounds the Hamming distance between any two distinct codewords. -/
@[category API, AMS 94]
theorem HasMinimumDistance.le_hammingDist {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : HasMinimumDistance C d)
    {x y : Fin n → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    d ≤ hammingDist x y := by
  exact h.2 ⟨-x + y, C.add_mem (C.neg_mem hx) hy, mt neg_add_eq_zero.mp hxy,
    (hammingDist_eq_hammingNorm x y).symm⟩

/-- The full one-bit code has minimum distance one. -/
@[category test, AMS 94]
theorem one_bit : HasMinimumDistance (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) 1 := by
  refine ⟨⟨1, Submodule.mem_top, one_ne_zero, by simp [hammingNorm]⟩, ?_⟩
  rintro _ ⟨x, _, hx, rfl⟩
  exact hammingNorm_pos_iff.mpr hx

/-- The zero code has no nonzero word to attain a minimum. -/
@[category test, AMS 94]
theorem zero_code (n d : ℕ) :
    ¬ HasMinimumDistance (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) d := by
  intro h
  obtain ⟨x, hx, hne, _⟩ := h.1
  exact hne (by simpa using hx)

/-- Does a binary self-dual $[72,36,16]$ code exist? -/
@[category research open, question, AMS 94]
theorem self_dual_code_72 :
    ∃ C : Submodule (ZMod 2) (Fin 72 → ZMod 2),
      Module.finrank (ZMod 2) C = 36 ∧
      C = C.orthogonalBilin (dotProductBilin (ZMod 2) (ZMod 2)) ∧
      HasMinimumDistance C 16 := by
  sorry

end SelfDualCode72
