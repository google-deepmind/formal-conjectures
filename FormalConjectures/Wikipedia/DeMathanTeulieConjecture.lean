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
# de Mathan–Teulié conjecture ($p$-adic Littlewood conjecture)

The de Mathan–Teulié conjecture (also known as the $p$-adic Littlewood conjecture) asserts that
for every prime $p$ and every real number $\alpha$,
$$\liminf_{q \to \infty} q \cdot |q|_p \cdot \|q\alpha\| = 0,$$
where $q$ ranges over positive integers, $|q|_p = p^{-v_p(q)}$ is the $p$-adic absolute value,
and $\|x\| = \min_{m \in \mathbb{Z}} |x - m|$ is the distance from $x$ to the nearest integer.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Littlewood_conjecture)
- B. de Mathan and O. Teulié, *Problèmes diophantiens simultanés*,
  Monatsh. Math. **143** (2004), 229–245.
-/

@[expose] public section

namespace DeMathanTeulieConjecture

/-- The distance from a real number $x$ to the nearest integer,
$\|x\| = \min_{m \in \mathbb{Z}} |x - m|$. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  ⨅ m : ℤ, |x - m|

@[category test, AMS 11]
lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  le_ciInf fun m => abs_nonneg (x - m)

@[category test, AMS 11]
lemma distToInt_le_abs_sub (x : ℝ) (m : ℤ) : distToInt x ≤ |x - m| :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg (x - k)⟩ m

@[category test, AMS 11]
lemma distToInt_intCast (k : ℤ) : distToInt k = 0 :=
  le_antisymm (by simpa using distToInt_le_abs_sub k k) (distToInt_nonneg k)

/-- Sanity check: the infimum defining `distToInt` is attained at an integer. -/
@[category test, AMS 11]
lemma distToInt_attains_min (x : ℝ) : ∃ m : ℤ, distToInt x = |x - m| := by
  let m : ℤ := ⌊x + 1 / 2⌋
  refine ⟨m, le_antisymm (distToInt_le_abs_sub x m) ?_⟩
  have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have hle : |x - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_ciInf
  intro k
  by_cases hk : k = m
  · rw [hk]
  · have hcase : k ≤ m - 1 ∨ m + 1 ≤ k := by omega
    rcases hcase with hk1 | hk2
    · have hk1' : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hk1
      calc |x - m| ≤ 1 / 2 := hle
        _ ≤ x - k := by linarith
        _ ≤ |x - k| := le_abs_self _
    · have hk2' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk2
      calc |x - m| ≤ 1 / 2 := hle
        _ ≤ k - x := by linarith
        _ ≤ |x - k| := by rw [← neg_sub]; exact neg_le_abs _

/-- Sanity check: the de Mathan–Teulié conjecture holds for every rational number $\alpha$. -/
@[category test, AMS 11]
theorem de_mathan_teulie_of_rat (p : ℕ) (r : ℚ) :
    Filter.liminf
      (fun q : ℕ+ =>
        (q.val : ℝ) * (p : ℝ) ^ (-(padicValNat p q.val : ℤ)) * distToInt ((q.val : ℝ) * (r : ℝ)))
      Filter.atTop = 0 := by
  let u : ℕ+ → ℝ := fun q =>
    (q.val : ℝ) * (p : ℝ) ^ (-(padicValNat p q.val : ℤ)) * distToInt ((q.val : ℝ) * (r : ℝ))
  have hu_nonneg : ∀ q : ℕ+, 0 ≤ u q := fun q =>
    mul_nonneg
      (mul_nonneg (Nat.cast_nonneg q.val) (zpow_nonneg (Nat.cast_nonneg p) _))
      (distToInt_nonneg _)
  rw [Filter.liminf_eq]
  have hmem : (0 : ℝ) ∈ {a : ℝ | ∀ᶠ q : ℕ+ in Filter.atTop, a ≤ u q} :=
    Filter.Eventually.of_forall hu_nonneg
  have hupper : ∀ a ∈ {a : ℝ | ∀ᶠ q : ℕ+ in Filter.atTop, a ≤ u q}, a ≤ 0 := by
    intro a ha
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
    let q : ℕ+ := ⟨r.den * N.val, Nat.mul_pos r.den_pos N.2⟩
    have hNq : N ≤ q := Nat.le_mul_of_pos_left N.val r.den_pos
    have hqr : (q.val : ℝ) * (r : ℝ) = (((N.val : ℤ) * r.num : ℤ) : ℝ) := by
      have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
      rw [Rat.cast_def]
      calc ((r.den * N.val : ℕ) : ℝ) * ((r.num : ℝ) / (r.den : ℝ))
          = (N.val : ℝ) * ((r.den : ℝ) * ((r.num : ℝ) / (r.den : ℝ))) := by
            push_cast; ring
        _ = (N.val : ℝ) * (r.num : ℝ) := by rw [mul_div_cancel₀ _ hd]
        _ = (((N.val : ℤ) * r.num : ℤ) : ℝ) := by push_cast; ring
    have hdist : distToInt ((q.val : ℝ) * (r : ℝ)) = 0 := by
      rw [hqr]
      exact distToInt_intCast _
    have huq : u q = 0 := by
      simp [u, hdist]
    linarith [hN q hNq]
  exact le_antisymm (csSup_le ⟨0, hmem⟩ hupper) (le_csSup ⟨0, hupper⟩ hmem)

/--
The de Mathan–Teulié conjecture ($p$-adic Littlewood conjecture):
for every prime $p$ and every real number $\alpha$,
$$\liminf_{q \to \infty} q \cdot |q|_p \cdot \|q\alpha\| = 0,$$
where $q$ ranges over positive integers, $|q|_p = p^{-v_p(q)}$ is the $p$-adic absolute value,
and $\|x\| = \min_{m \in \mathbb{Z}} |x - m|$ is the distance from $x$ to the nearest integer.
-/
@[category research open, AMS 11]
theorem de_mathan_teulie_conjecture (p : ℕ) (hp : p.Prime) (α : ℝ) :
    Filter.liminf
      (fun q : ℕ+ =>
        (q.val : ℝ) * (p : ℝ) ^ (-(padicValNat p q.val : ℤ)) * distToInt ((q.val : ℝ) * α))
      Filter.atTop = 0 := by
  sorry

end DeMathanTeulieConjecture
