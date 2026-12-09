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
# Erdős Problem 443

*References:*
- [erdosproblems.com/443](https://www.erdosproblems.com/443)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [He25] Hegyvári, Norbert, *An elementary question of Erdős and Graham*.
  arXiv:2503.24201 (2025).
-/

@[expose] public section

namespace Erdos443

/--
The set $\{k(m-k) : 1\leq k\leq m/2\}$, where `m / 2` is `ℕ` floor division.
-/
def A (m : ℕ) : Finset ℕ := (Finset.Icc 1 (m / 2)).image fun k => k * (m - k)

/--
Let $m,n\geq 1$. What is
$$\# \{ k(m-k) : 1\leq k\leq m/2\} \cap \{ l(n-l) : 1\leq l\leq n/2\}?$$
Can it be arbitrarily large?

This was solved independently by Hegyvári [He25] and Cambie (unpublished), who show that if
$m>n$ then the set in question has size
$$\leq m^{O(1/\log\log m)},$$
and that for any integer $s$ there exist infinitely many pairs $(m,n)$ such that the set in
question has size $s$.
-/
@[category research solved, question, AMS 11]
theorem erdos_443.parts.i :
    ∀ s : ℕ, ∃ m n : ℕ, n < m ∧ s ≤ (A n ∩ A m).card := by
  intro s
  let n := ((s + 8) * (s + 10)).factorial
  have hn : 0 < n := Nat.factorial_pos _
  have mem {a b t : ℕ} (ha : 0 < a) (hab : a ≤ b) (ht : a + b = t) : a * b ∈ A t :=
    Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, by simp [← ht]⟩
  have H (i : Fin s) : ∃ p ∈ A n ∩ A (2 * n), 2 * n ^ 2 / p = i.val + 11 := by
    obtain ⟨q, hq⟩ : (i.val + 8) * (i.val + 10) ∣ n :=
      Nat.dvd_factorial (by positivity) (by have hi := i.isLt; gcongr <;> omega)
    have hqpos : 0 < q := by cases q <;> simp_all
    have hq2 : 0 < q ^ 2 := by positivity
    let k := i.val + 9
    let x := (2 * i.val + 17) * q
    let y := (i.val + 7) * q
    have swap : y * (k * x) = x * (k * y) := by ac_rfl
    refine ⟨x * (k * y), Finset.mem_inter.mpr ⟨mem ?_ ?_ ?_, swap ▸ mem ?_ ?_ ?_⟩,
      Nat.div_eq_of_lt_le ?_ ?_⟩ <;>
      simp only [x, y, k, hq] <;> ring_nf <;> omega
  choose p hp decode using H
  let f (i : Fin s) : ↥(A n ∩ A (2 * n)) := ⟨p i, hp i⟩
  have hf : Function.Injective f := by
    intro i j h
    have hi := decode i
    rw [show p i = p j from congrArg Subtype.val h, decode j] at hi
    exact Fin.ext (Nat.add_right_cancel hi.symm)
  exact ⟨2 * n, n, by omega, by simpa using Fintype.card_le_of_injective f hf⟩

set_option linter.style.formal_proof_palomar false in
/--
Let $m,n\geq 1$. What is
$$\# \{ k(m-k) : 1\leq k\leq m/2\} \cap \{ l(n-l) : 1\leq l\leq n/2\}?$$
Is it $\leq (mn)^{o(1)}$ for all sufficiently large $m,n$?

This was solved independently by Hegyvári [He25] and Cambie (unpublished), who show that if
$m>n$ then the set in question has size
$$\leq m^{O(1/\log\log m)},$$
and that for any integer $s$ there exist infinitely many pairs $(m,n)$ such that the set in
question has size $s$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1d7b3f00780b85ed0462e79a1cd5650ee9055655/src/v4.29.1/ErdosProblems/Erdos443.lean"]
theorem erdos_443.parts.ii :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ < n → n < m →
      ((A n ∩ A m).card : ℝ) < ((m : ℝ) * n) ^ ε := by
  sorry

end Erdos443
