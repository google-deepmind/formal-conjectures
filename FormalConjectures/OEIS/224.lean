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
# Number of squares $\bmod n$

The number of squares modulo $n$.
This is the cardinality of the set $\{k^2 \bmod n \mid k \in \{0, 1, \dots, n-1\}\}$.

*References:*
- [A000224](https://oeis.org/A000224)
-/

@[expose] public section

namespace OeisA224

/-- The number of squares modulo $n$ for $n>0$, extended by $a(0)=1$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else
    Finset.card ((Finset.range n).image (fun k : ℕ => k ^ 2 % n))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

/-- The residues of $k$ and $n-k$ have the same square. -/
@[category API, AMS 11]
theorem a_eq_card_image {n : ℕ} (hn : 0 < n) :
    a n = ((Finset.range (n / 2 + 1)).image (fun k : ℕ ↦ k ^ 2 % n)).card := by
  rw [a, if_neg hn.ne']
  congr 1
  apply Finset.Subset.antisymm _ (Finset.image_subset_image (Finset.range_mono (by omega)))
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hk
  by_cases h : k ≤ n / 2
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  · refine Finset.mem_image.mpr ⟨n - k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_sub hk.le, ZMod.natCast_self,
      zero_sub, neg_sq, Nat.cast_pow]

/-- If $n = (2i+1)(2j+1)$ is odd and composite, then $j-i$ and $i+j+1$ give the same
square modulo $n$ even among representatives in the first half of the interval. -/
@[category API, AMS 11]
theorem a_le_half_of_not_prime {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) :
    a n ≤ n / 2 := by
  obtain ⟨u, v, hu, huv, h⟩ : ∃ u v : ℕ, 2 ≤ u ∧ u ≤ v ∧ u * v = n :=
    ⟨n.minFac, n / n.minFac, (Nat.minFac_prime (by omega)).two_le,
      Nat.minFac_le_div (by omega) hc, Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := Nat.odd_mul.mp (show Odd (u * v) by rwa [h])
  have hij : i ≤ j := by omega
  have hsum : i + j + 1 ≤ n / 2 := by
    have hpos : 0 < i * j := Nat.mul_pos (by omega) (by omega)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith
  have hsq : (i + j + 1) ^ 2 = (j - i) ^ 2 + n := by
    zify [hij] at h ⊢
    nlinarith
  rw [a_eq_card_image (by omega)]
  apply Nat.le_of_lt_succ
  rw [← Finset.card_range (n / 2).succ]
  apply lt_of_le_of_ne Finset.card_image_le
  intro hcard
  have hinj := Finset.injOn_of_card_image_eq hcard
  have heq : i + j + 1 = j - i := hinj
    (Finset.mem_range.mpr (by omega : i + j + 1 < n / 2 + 1))
    (Finset.mem_range.mpr (by omega : j - i < n / 2 + 1))
    (by dsimp; rw [hsq, Nat.add_mod_right])
  omega

/-- For an odd composite satisfying the congruence, the quotient would exceed four. -/
@[category API, AMS 11]
theorem exists_quotient_gt_four {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime)
    (h : n ^ 2 ≡ 1 [MOD a n * (a n - 1)]) :
    ∃ q > 4, n ^ 2 = 1 + a n * (a n - 1) * q := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow 2 n (by omega))).mp h.symm
  refine ⟨q, ?_, hq⟩
  by_contra! hle
  have ha := a_le_half_of_not_prime hn ho hc
  have hh : 2 * a n + 1 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left (a n) (Nat.sub_le (a n) 1)) hle
  by_cases hz : a n = 0
  · simp [hz] at hq
    nlinarith
  nlinarith [Nat.pow_le_pow_left hh 2]

/--
$n^2 \equiv 1 \pmod{a(n)(a(n)-1)}$ if and only if $n$ is an odd prime.
- Thomas Ordowski, Apr 13 2025
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) :
    (n.Prime ∧ n ≠ 2) ↔ n ^ 2 ≡ 1 [MOD a n * (a n - 1)] := by
  sorry

end OeisA224
