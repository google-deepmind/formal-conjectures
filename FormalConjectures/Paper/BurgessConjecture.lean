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
# Burgess's Conjecture on Short Character Sums

For a Dirichlet character $\chi \pmod q$ and $M, H \in \mathbb{N}$, let
$$S_\chi(M, H) = \sum_{n = M + 1}^{M + H} \chi(n).$$
By the Pólya–Vinogradov inequality (1918), $|S_\chi(M, H)| \ll q^{1/2} \log q$ for every
non-principal character $\chi \pmod q$, which is nontrivial only for $H \gg q^{1/2} \log q$.
D. A. Burgess (1962, 1963) proved that for every integer $r \ge 2$ and $\varepsilon > 0$ (assuming
$q$ is cube-free or $r \le 3$),
$$|S_\chi(M, H)| \ll_{r, \varepsilon} H^{1 - 1/r} q^{(r + 1)/(4r^2) + \varepsilon},$$
yielding nontrivial cancellation down to $H > q^{1/4 + \varepsilon}$.

It is a major open conjecture in analytic number theory (often called *Burgess's conjecture* or
the *square-root cancellation conjecture for short character sums*) that one in fact has
square-root cancellation at every length $H$: for every $\varepsilon > 0$,
$$|S_\chi(M, H)| \ll_\varepsilon H^{1/2} q^\varepsilon.$$
This bound would in particular imply the Lindelöf hypothesis for Dirichlet $L$-functions and
Vinogradov's conjecture on the least quadratic non-residue ($n_p \ll_\varepsilon p^\varepsilon$).

*References:*
- D. A. Burgess, *On character sums and $L$-series*, Proc. London Math. Soc. (3) **12** (1962),
  193–206.
- D. A. Burgess, *On character sums and $L$-series. II*, Proc. London Math. Soc. (3) **13**
  (1963), 524–536.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Amer. Math. Soc. Colloq. Publ. **53**,
  AMS, Providence, RI, 2004, §12.4.
- [Wikipedia: Burgess inequality](https://en.wikipedia.org/wiki/Burgess_inequality)
-/

@[expose] public section

namespace BurgessConjecture

/-- The Dirichlet character sum $S_\chi(M, H) = \sum_{n = M + 1}^{M + H} \chi(n)$. -/
def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (M H : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (M + H), χ (n : ZMod q)

/-- **Burgess's Conjecture (Square-Root Cancellation for Short Character Sums):**
For every $\varepsilon > 0$, there exists $C > 0$ such that for every modulus $q \ge 2$,
every non-principal Dirichlet character $\chi \pmod q$, and every $M, H \in \mathbb{N}$,
$$\left|\sum_{n = M + 1}^{M + H} \chi(n)\right| \le C \cdot H^{1/2} \cdot q^{\varepsilon}.$$ -/
@[category research open, AMS 11]
theorem burgess_conjecture :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          ∀ M H : ℕ, ‖charSum χ M H‖ ≤ C * (H : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ ε := by
  sorry

/-- **Burgess's Conjecture (prime moduli):** For every $\varepsilon > 0$, there exists $C > 0$
such that for every prime $p$, every non-principal Dirichlet character $\chi \pmod p$, and every
$M, H \in \mathbb{N}$,
$$\left|\sum_{n = M + 1}^{M + H} \chi(n)\right| \le C \cdot H^{1/2} \cdot p^{\varepsilon}.$$ -/
@[category research open, AMS 11]
theorem burgess_conjecture.variants.prime :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime →
        ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
          ∀ M H : ℕ, ‖charSum χ M H‖ ≤ C * (H : ℝ) ^ ((1 : ℝ) / 2) * (p : ℝ) ^ ε := by
  sorry

/-- An empty character sum equals $0$. -/
@[category test, AMS 11]
theorem charSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    charSum χ M 0 = 0 := by
  simp [charSum]

/-- Every value of a Dirichlet character has norm at most $1$. -/
@[category API, AMS 11]
theorem norm_apply_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    have hpow : (χ u) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ u‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have hle : ‖χ u‖ ≤ 1 := by
      by_contra hgt
      have hgt : 1 < ‖χ u‖ := lt_of_not_ge hgt
      have : 1 < ‖χ u‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt (Nat.ne_of_gt hpos)
      linarith
    exact hle
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

/-- Trivial triangle-inequality bound: $|S_\chi(M, H)| \le H$. -/
@[category test, AMS 11]
theorem norm_charSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M H : ℕ) :
    ‖charSum χ M H‖ ≤ H := by
  calc
    ‖charSum χ M H‖ ≤ ∑ n ∈ Finset.Ioc M (M + H), ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc M (M + H), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => norm_apply_le_one χ (n : ZMod q)
    _ = H := by simp

/-- Complete-period orthogonality: for any non-principal Dirichlet character $\chi \pmod q$,
the sum over any $q$ consecutive integers vanishes. -/
@[category test, AMS 11]
theorem charSum_full_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℕ) :
    charSum χ M q = 0 := by
  unfold charSum
  have hbij : ∑ n ∈ Finset.Ioc M (M + q), χ (n : ZMod q) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_nbij (fun n : ℕ => (n : ZMod q))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb
      have hsub : ((a : ℤ) - b : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        have hcast : ((a : ZMod q) : ZMod q) = (b : ZMod q) := hab
        have hsub0 : (((a : ℤ) - b : ℤ) : ZMod q) = 0 := by
          push_cast
          exact sub_eq_zero.mpr hcast
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
      rw [Int.modEq_zero_iff_dvd] at hsub
      rcases hsub with ⟨k, hk⟩
      have hlt : |(a : ℤ) - b| < q := by
        rw [abs_lt]
        omega
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
        have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr (NeZero.pos q)
        have : (q : ℤ) ≤ |(a : ℤ) - b| := by
          rw [hk, abs_mul, abs_of_pos hqpos]
          exact le_mul_of_one_le_right (le_of_lt hqpos) h1
        omega
      subst hk0
      simp only [mul_zero] at hk
      omega
    · intro a _
      let r : ℕ := ((a - ((M + 1 : ℕ) : ZMod q)).val)
      have hr : r < q := ZMod.val_lt _
      refine ⟨M + 1 + r, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Ioc]
        omega
      · push_cast
        have hval : (r : ZMod q) = a - ((M + 1 : ℕ) : ZMod q) := ZMod.natCast_zmod_val _
        rw [show (M : ZMod q) + 1 + (r : ZMod q) = ((M + 1 : ℕ) : ZMod q) + (r : ZMod q) by
          push_cast; ring, hval]
        ring
  rw [hbij]
  exact χ.sum_eq_zero_of_ne_one hχ

/-- Periodicity reduction: shifting the length $H$ by a full period $q$ does not change the
character sum of a non-principal character $\chi \pmod q$. -/
@[category test, AMS 11]
theorem charSum_add_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M H : ℕ) :
    charSum χ M (H + q) = charSum χ M H := by
  unfold charSum
  have hsplit : Finset.Ioc M (M + (H + q)) =
      Finset.Ioc M (M + H) ∪ Finset.Ioc (M + H) (M + H + q) := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioc M (M + H)) (Finset.Ioc (M + H) (M + H + q)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h0 : ∑ n ∈ Finset.Ioc (M + H) (M + H + q), χ (n : ZMod q) = 0 :=
    charSum_full_period χ hχ (M + H)
  rw [h0, add_zero]

/-- For a prime $p$, the principal character $\chi_0 \pmod p$ has full-period sum $p - 1$,
showing that the non-principal hypothesis $\chi \ne 1$ in Burgess's conjecture is essential. -/
@[category test, AMS 11]
theorem charSum_principal_prime (p : ℕ) (hp : p.Prime) :
    charSum (1 : DirichletCharacter ℂ p) 0 p = (p - 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold charSum
  rw [zero_add]
  have hsplit : Finset.Ioc 0 p = insert p (Finset.Ico 1 p) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hp0 : (1 : DirichletCharacter ℂ p) (p : ZMod p) = 0 := by
    rw [ZMod.natCast_self, MulChar.map_nonunit _ not_isUnit_zero]
  rw [hp0, zero_add]
  have h1 : ∀ n ∈ Finset.Ico 1 p, (1 : DirichletCharacter ℂ p) (n : ZMod p) = 1 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hne : (n : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)
  rw [Finset.sum_congr rfl h1]
  simp

end BurgessConjecture
