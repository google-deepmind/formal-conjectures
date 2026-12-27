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
# Erdős Problem 674

*References:*
- [erdosproblems.com/674](https://www.erdosproblems.com/674)
- [Ko40] Ko, Chao, *Note on the Diophantine equation $x^xy^y=z^z$*. J. Chinese Math. Soc.
  (1940), 31-39.
-/

@[expose] public section

namespace Erdos674

/-- The set of integer solutions to $x^x y^y = z^z$ with $x, y, z > 1$. -/
def solutionSet : Set (ℕ × ℕ × ℕ) :=
  {(x, y, z) | 1 < x ∧ 1 < y ∧ 1 < z ∧ x ^ x * y ^ y = z ^ z}

set_option linter.style.formal_proof_palomar false in
/--
Are there any integer solutions to $x^xy^y=z^z$ with $x,y,z>1$?

Ko [Ko40] proved there are none if $(x,y)=1$, but there are in fact infinitely many solutions in
general - for example, $x=2^{12}3^6$, $y = 2^83^8$, and $z = 2^{11}3^7$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos674.lean"]
theorem erdos_674 : solutionSet.Nonempty := by
  sorry

/--
There are in fact infinitely many integer solutions to $x^xy^y=z^z$ with $x,y,z>1$.
-/
@[category research solved, AMS 11]
theorem erdos_674.variants.infinite : solutionSet.Infinite := by
  intro hfin
  obtain ⟨m, hm⟩ := (hfin.image Prod.fst).bddAbove
  obtain ⟨d, hd⟩ := Nat.le.dest (@Nat.lt_two_pow_self (m + 2))
  let v := m + 2 + d
  have hv : 2 ^ (m + 2) = v + 1 := by dsimp only [v]; omega
  let a := (v + 1) ^ 2
  let b := v ^ 2
  let c := (v + 1) * 2 * v
  have hab : a + b = c + 1 := by dsimp only [a, b, c]; ring
  obtain ⟨_ | k, hk⟩ : a ^ a * b ^ b ∣ c ^ c := by
    change ((v + 1) ^ 2) ^ a * (v ^ 2) ^ b ∣ ((v + 1) * 2 * v) ^ c
    rw [← hv, ← pow_succ (2 : ℕ) (m + 2), mul_pow (2 ^ (m + 2 + 1)) v c]
    simp only [← pow_mul]
    apply mul_dvd_mul <;> apply pow_dvd_pow <;>
      dsimp only [a, b, c, v] <;> ring_nf <;> omega
  · have hc : 0 < c := by dsimp only [c, v]; positivity
    exact (ne_of_gt (pow_pos hc c)) (hk.trans (mul_zero _))
  let s := k + 1
  have hscale : (a * s) ^ a * (b * s) ^ b = (c * s) ^ c := by
    rw [mul_pow a s, mul_pow b s, mul_pow c s, mul_mul_mul_comm, ← pow_add s, hab,
      pow_succ' s c, ← mul_assoc, hk]
  have hlt : m < a * s := by dsimp only [a, v, s]; ring_nf; omega
  refine (not_le_of_gt hlt) (hm ⟨(a * s, b * s, c * s), ?_, rfl⟩)
  refine ⟨?_, ?_, ?_, by simpa only [pow_mul, mul_pow] using congrArg (· ^ s) hscale⟩ <;>
    dsimp only [a, b, c, v, s] <;> ring_nf <;> omega

end Erdos674
