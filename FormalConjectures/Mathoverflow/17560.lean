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

/-! # Mathoverflow 17560


*Reference:* [mathoverflow/17560](https://mathoverflow.net/questions/17560)
asked by user [Alon-Amit](https://mathoverflow.net/users/25/alon-amit)
-/

@[expose] public section

namespace Mathoverflow17560

/--
If $2^x$ and $3^x$ are integers, then $x$ must be an integer.
-/
@[category research open, AMS 11 13]
theorem mathoverflow_17560 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m) (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  sorry

/--
If for each natural number $n$ the number $n^x$ is an integer then $x$ must also be an integer.
-/
@[category textbook, AMS 11 13]
theorem mathoverflow_17560.variants.all_nats {x : ℝ} (hx : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  have hx0 : 0 ≤ x := by
    by_contra hlt; obtain ⟨m, hm⟩ := hx 2; norm_num at hm
    have : (1 : ℝ) ≤ m := by
      exact_mod_cast Nat.cast_pos.mp (hm ▸ Real.rpow_pos_of_pos two_pos x : (0 : ℝ) < m)
    linarith [show (2 : ℝ) ^ x < 1 by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (not_le.mp hlt)]
  by_contra hne; let k : ℕ := ⌊x⌋₊
  have hkx : (k : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) fun h ↦ hne ⟨k, h.symm⟩
  let Δ : ℕ → (ℝ → ℝ) → ℝ → ℝ := Nat.rec id fun _ ih g t ↦ ih g (t + 1) - ih g t
  let G (r : ℕ) (t : ℝ) : ℝ := (∏ i ∈ Finset.range r, (x - i)) * t ^ (x - r)
  have hΔ_int (m : ℕ) : ∀ n : ℕ, ∃ z : ℤ, Δ m (G 0) n = z := Nat.rec
    (fun n ↦ let ⟨a, ha⟩ := hx n; ⟨a, by simpa [Δ, G] using ha⟩)
    (fun _ ih n ↦ let ⟨z₁, h₁⟩ := ih (n + 1); let ⟨z₂, h₂⟩ := ih n
      ⟨z₁ - z₂, by simp [Δ, ← h₁, ← h₂]⟩) m
  have hΔ_deriv (m : ℕ) (g g' : ℝ → ℝ) (hg : ∀ u > 0, HasDerivAt g (g' u) u) :
      ∀ u > 0, HasDerivAt (Δ m g) (Δ m g' u) u := Nat.rec hg
    (fun _ ih u hu ↦ ((ih (u + 1) (by linarith)).comp_add_const u 1).sub (ih u hu)) m
  have hG_deriv (r : ℕ) (u : ℝ) (hu : 0 < u) : HasDerivAt (G r) (G (r + 1) u) u :=
    (by simp only [G, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]; ring_nf :
      (∏ i ∈ Finset.range r, (x - i)) * ((x - r) * u ^ (x - r - 1)) = G (r + 1) u) ▸
      (Real.hasDerivAt_rpow_const (p := x - r) (Or.inl hu.ne')).const_mul _
  have hΔ_mvt (m : ℕ) : ∀ r t, 0 < t → ∃ ξ, t ≤ ξ ∧ Δ m (G r) t = G (r + m) ξ := by
    induction m with
    | zero => exact fun r t _ ↦ ⟨t, le_rfl, rfl⟩
    | succ m ih =>
      intro r t ht
      have hd : ∀ u ∈ Set.Icc t (t + 1), HasDerivAt (Δ m (G r)) (Δ m (G (r + 1)) u) u :=
        fun u hu ↦ hΔ_deriv m (G r) (G (r + 1)) (hG_deriv r) u (by linarith [hu.1])
      obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (Δ m (G r)) (Δ m (G (r + 1)))
        (by linarith : t < t + 1) (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ hd u ⟨hu.1.le, hu.2.le⟩)
      obtain ⟨ξ, hξ, heq⟩ := ih (r + 1) c (by linarith [hc.1])
      exact ⟨ξ, by linarith [hc.1], by
        rw [show Δ (m + 1) (G r) t = Δ m (G (r + 1)) c by simpa [Δ] using hs.symm, heq,
          show r + 1 + m = r + (m + 1) by omega]⟩
  let C : ℝ := ∏ i ∈ Finset.range (k + 1), (x - i); let δ : ℝ := (k + 1 : ℝ) - x
  have hC : 0 < C := Finset.prod_pos fun i hi ↦ sub_pos.mpr <|
    lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hkx
  have hδ : 0 < δ := sub_pos.mpr (Nat.lt_floor_add_one x)
  let n : ℕ := ⌊max C 1 ^ δ⁻¹⌋₊ + 1; have hn : (0 : ℝ) < n := by positivity
  obtain ⟨ξ, hξ, hEq⟩ := hΔ_mvt (k + 1) 0 n hn; obtain ⟨z, hz⟩ := hΔ_int (k + 1) n
  have hpos : (0 : ℝ) < z :=
    hz ▸ hEq ▸ (zero_add (k + 1)).symm ▸ mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  have hge1 : (1 : ℝ) ≤ z := by exact_mod_cast Int.cast_pos.mp hpos
  have hpow : max C 1 < (n : ℝ) ^ δ :=
    (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one] :
      max C 1 = (max C 1 ^ δ⁻¹) ^ δ) ▸ Real.rpow_lt_rpow (by positivity)
      (by simpa [n] using Nat.lt_floor_add_one (max C 1 ^ δ⁻¹)) hδ
  have hlt1 : (z : ℝ) < 1 := by
    rw [← hz, hEq, zero_add]; dsimp only [G]
    rw [show x - ((k + 1 : ℕ) : ℝ) = -δ by push_cast; dsimp [δ]; ring,
      Real.rpow_neg (by linarith), ← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mpr <|
      lt_of_le_of_lt (le_max_left C 1) <| hpow.trans_le (Real.rpow_le_rpow hn.le hξ hδ.le)
  linarith

/--
If $2^x$, $3^x$ and $5^x$ are integers, then $x$ must be an integer.
-/
@[category textbook, AMS 11 13]
theorem mathoverflow_17560.variants.with_5 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m)
    (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) (hx'' : ∃ m : ℕ, (5 : ℝ) ^ x = m) : ∃ m : ℕ, x = m := by
  sorry
end Mathoverflow17560
-- TODO(Paul-Lez): add the implications
