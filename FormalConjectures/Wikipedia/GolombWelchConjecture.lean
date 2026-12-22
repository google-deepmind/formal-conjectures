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
# The Golomb–Welch conjecture (1970)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Golomb%E2%80%93Welch_conjecture)
* [GoWe70] Golomb, S. W. and Welch, L. R. (1970). "Perfect codes in the Lee metric and the
  packing of polyominoes." *SIAM Journal on Applied Mathematics* 18 (2), pp. 302--317.
* [Ho09] Horak, P. (2009). "Tilings in Lee metric." *European Journal of Combinatorics* 30 (2),
  pp. 480--489.
-/

@[expose] public section

namespace GolombWelchConjecture

/-- The Lee (or $\ell_1$ / Manhattan) distance between two lattice points in $\mathbb{Z}^n$. -/
def leeDist {n : ℕ} (x y : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (x i - y i).natAbs

/-- The Lee ball (or Lee sphere) of radius $r$ centered at $c \in \mathbb{Z}^n$. -/
def leeBall {n : ℕ} (c : Fin n → ℤ) (r : ℕ) : Set (Fin n → ℤ) :=
  {x | leeDist x c ≤ r}

/-- A subset $C \subseteq \mathbb{Z}^n$ is a tiling of $\mathbb{Z}^n$ by Lee balls of radius $r$
(equivalently, a perfect $r$-error-correcting Lee code in $\mathbb{Z}^n$) if every lattice point
belongs to a unique Lee ball $B_L(c, r)$ with $c \in C$. -/
def IsLeeTiling {n : ℕ} (r : ℕ) (C : Set (Fin n → ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, ∃! c, c ∈ C ∧ x ∈ leeBall c r

/-- There exists a tiling of $\mathbb{Z}^n$ by Lee balls of radius $r$. -/
def ExistsLeeTiling (n r : ℕ) : Prop :=
  ∃ C : Set (Fin n → ℤ), IsLeeTiling r C

/--
**The Golomb–Welch conjecture (1970).**

For every dimension $n \ge 3$ and radius $r \ge 2$, there is no tiling of $\mathbb{Z}^n$ by
Lee balls of radius $r$ (equivalently, no perfect $r$-error-correcting Lee code in $\mathbb{Z}^n$).
-/
@[category research open, AMS 5 52 94]
theorem golomb_welch_conjecture (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) :
    ¬ ExistsLeeTiling n r := by
  sorry

/-- The Lee distance from a point to itself is $0$. -/
@[category test, AMS 5 52 94]
theorem leeDist_self {n : ℕ} (x : Fin n → ℤ) : leeDist x x = 0 := by
  simp [leeDist]

/-- The Lee distance is symmetric. -/
@[category test, AMS 5 52 94]
theorem leeDist_comm {n : ℕ} (x y : Fin n → ℤ) : leeDist x y = leeDist y x := by
  unfold leeDist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- The Lee distance satisfies the triangle inequality. -/
@[category test, AMS 5 52 94]
theorem leeDist_triangle {n : ℕ} (x y z : Fin n → ℤ) :
    leeDist x z ≤ leeDist x y + leeDist y z := by
  unfold leeDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

/-- For radius $r = 0$, $\mathbb{Z}^n$ is trivially tiled by singleton Lee balls in every
dimension $n$. -/
@[category test, AMS 5 52 94]
theorem exists_leeTiling_radius_zero (n : ℕ) : ExistsLeeTiling n 0 := by
  refine ⟨Set.univ, fun x => ⟨x, ⟨trivial, by simp [leeBall, leeDist]⟩, ?_⟩⟩
  rintro c ⟨_, hc⟩
  ext i
  have h0 : leeDist x c = 0 := Nat.le_zero.mp hc
  have hi : (x i - c i).natAbs = 0 :=
    (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  omega

/-- In dimension $n = 1$, $\mathbb{Z}$ is tiled by Lee balls of any radius $r$ using centers
$(2r + 1)\mathbb{Z}$. -/
@[category test, AMS 5 52 94]
theorem exists_leeTiling_dim_one (r : ℕ) : ExistsLeeTiling 1 r := by
  let m : ℤ := 2 * (r : ℤ) + 1
  have hm : 0 < m := by omega
  refine ⟨{c | m ∣ c 0}, fun x => ?_⟩
  let q : ℤ := (x 0 + (r : ℤ)) / m
  let c : Fin 1 → ℤ := fun _ => m * q
  refine ⟨c, ⟨⟨q, by simp [c]⟩, ?_⟩, ?_⟩
  · have hmod_lo : 0 ≤ (x 0 + (r : ℤ)) % m := Int.emod_nonneg _ (by omega)
    have hmod_hi : (x 0 + (r : ℤ)) % m < m := Int.emod_lt_of_pos _ hm
    have hdiv : m * q + (x 0 + (r : ℤ)) % m = x 0 + (r : ℤ) := Int.mul_ediv_add_emod _ _
    simp only [leeBall, Set.mem_ofPred_eq, leeDist, Fin.sum_univ_one, c]
    omega
  · rintro c' ⟨⟨k, hk⟩, hc'⟩
    simp only [leeBall, Set.mem_ofPred_eq, leeDist, Fin.sum_univ_one] at hc'
    have hmod_lo : 0 ≤ (x 0 + (r : ℤ)) % m := Int.emod_nonneg _ (by omega)
    have hmod_hi : (x 0 + (r : ℤ)) % m < m := Int.emod_lt_of_pos _ hm
    have hdiv : m * q + (x 0 + (r : ℤ)) % m = x 0 + (r : ℤ) := Int.mul_ediv_add_emod _ _
    have hdiff : |(c' 0 - c 0)| ≤ 2 * (r : ℤ) := by
      simp only [c]
      rw [abs_le]
      omega
    have hk_eq : k = q := by
      have hmul : |m * (k - q)| ≤ 2 * (r : ℤ) := by
        have : c' 0 - c 0 = m * (k - q) := by simp [c, hk]; ring
        rwa [← this]
      rw [abs_mul, abs_of_pos hm] at hmul
      by_contra hne
      have hge : 1 ≤ |k - q| := Int.one_le_abs (sub_ne_zero.mpr hne)
      nlinarith
    ext i
    fin_cases i
    simp [c, hk, hk_eq]

/-- For radius $r = 1$, $\mathbb{Z}^n$ is tiled by unit Lee balls in every dimension $n$, using
the Golomb–Welch linear code $\{c \in \mathbb{Z}^n : \sum_{i=0}^{n-1} (i+1) c_i \equiv 0 \pmod{2n+1}\}$. -/
@[category test, AMS 5 52 94]
theorem exists_leeTiling_radius_one (n : ℕ) : ExistsLeeTiling n 1 := by
  let m : ℤ := 2 * (n : ℤ) + 1
  have hm : 0 < m := by omega
  let weight : (Fin n → ℤ) → ℤ := fun x => ∑ i : Fin n, ((i.1 : ℤ) + 1) * x i
  refine ⟨{c | m ∣ weight c}, fun x => ?_⟩
  have hex : ∃ c, m ∣ weight c ∧ x ∈ leeBall c 1 := by
    let s : ℤ := weight x % m
    have hs_lo : 0 ≤ s := Int.emod_nonneg _ (by omega)
    have hs_hi : s < m := Int.emod_lt_of_pos _ hm
    have hs_dvd : m ∣ weight x - s := by
      refine ⟨weight x / m, ?_⟩
      have := Int.mul_ediv_add_emod (weight x) m
      omega
    by_cases hs0 : s = 0
    · refine ⟨x, ?_, by simp [leeBall, leeDist]⟩
      simpa [hs0] using hs_dvd
    · by_cases hsn : s ≤ (n : ℤ)
      · let j : Fin n := ⟨(s - 1).toNat, by omega⟩
        let c : Fin n → ℤ := Function.update x j (x j - 1)
        refine ⟨c, ?_, ?_⟩
        · have hw : weight c = weight x - s := by
            have hsum : weight c - weight x =
                ∑ i : Fin n, (((i.1 : ℤ) + 1) * c i - ((i.1 : ℤ) + 1) * x i) := by
              simp [weight, Finset.sum_sub_distrib]
            have hsingle : (∑ i : Fin n, (((i.1 : ℤ) + 1) * c i - ((i.1 : ℤ) + 1) * x i)) =
                ((j.1 : ℤ) + 1) * c j - ((j.1 : ℤ) + 1) * x j := by
              refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim)
              simp [c, Function.update_of_ne hij]
            have hcj : c j = x j - 1 := Function.update_self j (x j - 1) x
            have hjval : ((j.1 : ℤ) + 1) = s := by simp [j]; omega
            rw [hsingle, hcj] at hsum
            nlinarith
          rw [hw]
          exact hs_dvd
        · simp only [leeBall, Set.mem_ofPred_eq, leeDist]
          have hsingle : (∑ i : Fin n, (x i - c i).natAbs) = (x j - c j).natAbs := by
            refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim)
            simp [c, Function.update_of_ne hij]
          rw [hsingle, show c j = x j - 1 from Function.update_self j (x j - 1) x]
          simp
      · let j : Fin n := ⟨(2 * (n : ℤ) - s).toNat, by omega⟩
        let c : Fin n → ℤ := Function.update x j (x j + 1)
        refine ⟨c, ?_, ?_⟩
        · have hw : weight c = (weight x - s) + m := by
            have hsum : weight c - weight x =
                ∑ i : Fin n, (((i.1 : ℤ) + 1) * c i - ((i.1 : ℤ) + 1) * x i) := by
              simp [weight, Finset.sum_sub_distrib]
            have hsingle : (∑ i : Fin n, (((i.1 : ℤ) + 1) * c i - ((i.1 : ℤ) + 1) * x i)) =
                ((j.1 : ℤ) + 1) * c j - ((j.1 : ℤ) + 1) * x j := by
              refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim)
              simp [c, Function.update_of_ne hij]
            have hcj : c j = x j + 1 := Function.update_self j (x j + 1) x
            have hjval : ((j.1 : ℤ) + 1) = m - s := by simp [j, m]; omega
            rw [hsingle, hcj] at hsum
            nlinarith
          rw [hw]
          exact dvd_add hs_dvd (dvd_refl m)
        · simp only [leeBall, Set.mem_ofPred_eq, leeDist]
          have hsingle : (∑ i : Fin n, (x i - c i).natAbs) = (x j - c j).natAbs := by
            refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim)
            simp [c, Function.update_of_ne hij]
          rw [hsingle, show c j = x j + 1 from Function.update_self j (x j + 1) x]
          simp
  rcases hex with ⟨c, hc_mem, hc_ball⟩
  refine ⟨c, ⟨hc_mem, hc_ball⟩, ?_⟩
  rintro c' ⟨hc'_mem, hc'_ball⟩
  by_contra hne
  change leeDist x c ≤ 1 at hc_ball
  change leeDist x c' ≤ 1 at hc'_ball
  have hdist : leeDist c' c ≤ 2 := by
    have h1 := leeDist_triangle c' x c
    rw [leeDist_comm c' x] at h1
    omega
  let d : Fin n → ℤ := fun i => c' i - c i
  have hd_sum : ∑ i : Fin n, (d i).natAbs ≤ 2 := hdist
  have hd_dvd : m ∣ ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i := by
    have hsub : (∑ i : Fin n, ((i.1 : ℤ) + 1) * d i) = weight c' - weight c := by
      simp [weight, d, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    exact dvd_sub hc'_mem hc_mem
  have hd_abs_lt : |∑ i : Fin n, ((i.1 : ℤ) + 1) * d i| < m := by
    calc |∑ i : Fin n, ((i.1 : ℤ) + 1) * d i|
        ≤ ∑ i : Fin n, |((i.1 : ℤ) + 1) * d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (n : ℤ) * ((d i).natAbs : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (i.1 : ℤ) + 1), ← Int.natCast_natAbs]
          exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (n : ℤ) * ∑ i : Fin n, ((d i).natAbs : ℤ) := by rw [Finset.mul_sum]
      _ ≤ (n : ℤ) * 2 := by
          have : (∑ i : Fin n, ((d i).natAbs : ℤ)) ≤ 2 := by exact_mod_cast hd_sum
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ < m := by omega
  have hd_zero : (∑ i : Fin n, ((i.1 : ℤ) + 1) * d i) = 0 := by
    rcases hd_dvd with ⟨k, hk⟩
    rw [hk, abs_mul, abs_of_pos hm] at hd_abs_lt
    have hk0 : k = 0 := by
      by_contra hk_ne
      have : 1 ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    simp [hk, hk0]
  have hne_coord : ∃ j : Fin n, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    have := hall i
    simp [d] at this
    omega
  rcases hne_coord with ⟨j, hj⟩
  by_cases hother : ∃ k : Fin n, k ≠ j ∧ d k ≠ 0
  · rcases hother with ⟨k, hkj, hk⟩
    have hpair : (d j).natAbs + (d k).natAbs ≤ ∑ i : Fin n, (d i).natAbs := by
      have hsub : ({j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i => (d i).natAbs) hsub
      simpa [Finset.sum_pair hkj.symm] using this
    have hdj1 : (d j).natAbs = 1 := by omega
    have hdk1 : (d k).natAbs = 1 := by omega
    have hrest : ∀ i : Fin n, i ≠ j → i ≠ k → d i = 0 := by
      intro i hij hik
      by_contra hdi
      have htriple : (d i).natAbs + ((d j).natAbs + (d k).natAbs) ≤ ∑ l : Fin n, (d l).natAbs := by
        have hsub : ({i, j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have h1 := Finset.sum_le_sum_of_subset (f := fun i => (d i).natAbs) hsub
        have hi_not : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
        rw [Finset.sum_insert hi_not, Finset.sum_pair hkj.symm] at h1
        exact h1
      omega
    have hsum_two : (∑ i : Fin n, ((i.1 : ℤ) + 1) * d i) =
        ((j.1 : ℤ) + 1) * d j + ((k.1 : ℤ) + 1) * d k := by
      have hsub : (∑ i ∈ ({j, k} : Finset (Fin n)), ((i.1 : ℤ) + 1) * d i) =
          ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hij : i ≠ j := fun h => hi (by simp [h])
        have hik : i ≠ k := fun h => hi (by simp [h])
        simp [hrest i hij hik]
      rw [← hsub, Finset.sum_pair hkj.symm]
    rw [hsum_two] at hd_zero
    have hjk_val : (j.1 : ℤ) ≠ (k.1 : ℤ) := by
      intro h
      exact hkj (Fin.ext (by omega)).symm
    have hdj_pm : d j = 1 ∨ d j = -1 := by omega
    have hdk_pm : d k = 1 ∨ d k = -1 := by omega
    rcases hdj_pm with hdj | hdj <;> rcases hdk_pm with hdk | hdk <;> rw [hdj, hdk] at hd_zero <;> omega
  · push Not at hother
    have hsum_one : (∑ i : Fin n, ((i.1 : ℤ) + 1) * d i) = ((j.1 : ℤ) + 1) * d j := by
      refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => (h (Finset.mem_univ j)).elim)
      simp [hother i hij]
    rw [hsum_one] at hd_zero
    have : ((j.1 : ℤ) + 1) ≠ 0 := by omega
    rcases mul_eq_zero.mp hd_zero with h1 | h2
    · exact this h1
    · exact hj h2

end GolombWelchConjecture
