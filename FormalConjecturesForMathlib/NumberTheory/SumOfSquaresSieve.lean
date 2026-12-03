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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Elementary Selberg sieve disproof for `a(n) ≥ π(n)/5` (OEIS A069004)

Let `a(n)` count the number of integers `s ∈ {1, ..., n - 1}` such that `n^2 + s^2` is prime.
This file proves unconditionally that there exists `n > 1` with `5 * a n < Nat.primeCounting n`
(indeed, `a(n) / π(n)` can be made arbitrarily small along integers `n` divisible by many primes
`p ≡ 3 (mod 4)`).

The proof is completely elementary and self-contained:
1. Chebyshev's lower bound gives `π(n) ≥ n / (4 log n)` for `n ≥ 18`.
2. An elementary Selberg sieve for odd `n > D ≥ 1` gives `a(n) ≤ n / G(D) + 2 D^4`.
3. A finite-sum Euler-product comparison shows `∏_{p ≤ X, p ≡ 3 (4)} p / (p - 1)` is unbounded.
4. A lattice-point count on coprime sums of two squares gives `F_2(Y) ≫ log Y`, yielding
   `G(D) ≫ (∏_{p ∣ M_3} p / (p - 1)) * log n`, which forces `5 * a(n) < π(n)` for large `n`.
-/

@[expose] public section

namespace SumOfSquaresSieve

open Finset

/-! ## Part 1: Chebyshev lower bound on `Nat.primeCounting n` -/

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

lemma log_add_one_le_quarter (n : ℕ) (hn : 18 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.log (((n : ℝ) + 1) / 8) ≤ ((n : ℝ) + 1) / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    linarith
  have hdiv : Real.log (((n : ℝ) + 1) / 8) = Real.log ((n : ℝ) + 1) - Real.log 8 :=
    Real.log_div (ne_of_gt hn_pos) (by norm_num)
  have hnR : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma primeCounting_ge_div_four_log (n : ℕ) (hn : 18 ≤ n) :
    (n : ℝ) / (4 * Real.log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have : (18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h1 := Chebyshev.psi_ge n
  have h2 := Chebyshev.psi_le_primeCounting_mul_log n
  have h3 := half_le_log_two
  have h4 := log_add_one_le_quarter n hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h5 : (n : ℝ) / 4 ≤ (Nat.primeCounting n : ℝ) * Real.log (n : ℝ) := by
    have hmul : (n : ℝ) * ((1 : ℝ) / 2) ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h3 hn_nonneg
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## Part 2: Elementary squarefree helpers & Selberg sieve -/

lemma prod_primes_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero

lemma primeFactors_prod_primes :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).primeFactors = S := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p s hp ih =>
    intro hS
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero (prod_primes_ne_zero hs_prime),
      hp_prime.primeFactors, ih hs_prime]
    ext x
    simp

lemma squarefree_prod_primes :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p s hp ih =>
    intro hS
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hp ((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp hdvd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

lemma prod_primes_dvd_of_forall_dvd :
    ∀ (S : Finset ℕ) (m : ℕ), (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ m) → (∏ p ∈ S, p) ∣ m := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro m _ _
    simp
  | @insert p s hp ih =>
    intro m hS hdvd
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (hp_prime.coprime_iff_not_dvd).mpr fun h =>
        hp ((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih m hs_prime fun q hq => hdvd q (mem_insert_of_mem hq))

lemma prod_primeFactors_dvd_of_squarefree {d : ℕ} (hd : Squarefree d) {S : Finset ℕ}
    (hS : S ⊆ d.primeFactors) : (∏ p ∈ S, p) ∣ d := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.prod_dvd_prod_of_subset S d.primeFactors id hS

lemma divisors_eq_powerset_image_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors = d.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
  classical
  ext u
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hu_dvd, hd_ne⟩
    have hu_sqf : Squarefree u := hd.squarefree_of_dvd hu_dvd
    refine ⟨u.primeFactors, Nat.primeFactors_mono hu_dvd hd_ne, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hu_sqf
  · rintro ⟨S, hS, rfl⟩
    exact ⟨prod_primeFactors_dvd_of_squarefree hd hS, hd.ne_zero⟩

lemma injOn_prod_powerset_primeFactors (d : ℕ) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have h1 : ∀ p ∈ S₁, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS₁ hp)
  have h2 : ∀ p ∈ S₂, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS₂ hp)
  have := congrArg Nat.primeFactors hEq
  rwa [primeFactors_prod_primes S₁ h1, primeFactors_prod_primes S₂ h2] at this

lemma sum_divisors_of_squarefree {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : Squarefree d)
    (F : ℕ → α) :
    ∑ u ∈ d.divisors, F u = ∑ S ∈ d.primeFactors.powerset, F (∏ p ∈ S, p) := by
  classical
  rw [divisors_eq_powerset_image_of_squarefree hd,
    Finset.sum_image (injOn_prod_powerset_primeFactors d)]

lemma lcm_eq_prod_union_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Nat.lcm a b = ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
  classical
  have hprimes : ∀ p ∈ a.primeFactors ∪ b.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.lcm_dvd ?_ ?_
    · conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ha]
      exact Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_left
    · conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hb]
      exact Finset.prod_dvd_prod_of_subset _ _ id Finset.subset_union_right
  · refine prod_primes_dvd_of_forall_dvd (a.primeFactors ∪ b.primeFactors) (Nat.lcm a b) hprimes ?_
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_left a b)
    · exact dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_right a b)

lemma gcd_eq_prod_inter_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Nat.gcd a b = ∏ p ∈ a.primeFactors ∩ b.primeFactors, p := by
  classical
  have hgcd_sqf : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  rw [← Nat.prod_primeFactors_of_squarefree hgcd_sqf]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hp, ⟨hda, hdb⟩, _⟩
    exact ⟨⟨hp, hda, ha.ne_zero⟩, ⟨hp, hdb, hb.ne_zero⟩⟩
  · rintro ⟨⟨hp, hda, _⟩, ⟨_, hdb, _⟩⟩
    exact ⟨hp, ⟨hda, hdb⟩, Nat.gcd_ne_zero_left ha.ne_zero⟩

lemma squarefree_lcm_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  classical
  rw [lcm_eq_prod_union_of_squarefree ha hb]
  exact squarefree_prod_primes _ fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp

lemma primeFactors_lcm_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  classical
  rw [lcm_eq_prod_union_of_squarefree ha hb]
  exact primeFactors_prod_primes _ fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp

lemma primeFactors_gcd_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  classical
  rw [gcd_eq_prod_inter_of_squarefree ha hb]
  exact primeFactors_prod_primes _ fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1

lemma gcd_mul_eq_left_of_dvd_of_coprime {u v d : ℕ} (hu : u ∣ d) (hcop : Nat.Coprime d v) :
    Nat.gcd (u * v) d = u := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right u v) hu)
  have h1 : Nat.gcd (u * v) d ∣ u * v := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (u * v) d ∣ d := Nat.gcd_dvd_right _ _
  have hcop' : Nat.Coprime (Nat.gcd (u * v) d) v := hcop.coprime_dvd_left h2
  exact hcop'.dvd_of_dvd_mul_right h1

/-- Local root count of `n^2 + s^2 ≡ 0 (mod p)` for odd `n` and prime `p`. -/
def omega (n p : ℕ) : ℕ :=
  if p = 2 ∨ p ∣ n then 1 else if p % 4 = 1 then 2 else 0

def omegaD (n d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, omega n p

noncomputable def fVal (n d : ℕ) : ℝ :=
  (omegaD n d : ℝ) / (d : ℝ)

noncomputable def gVal (n d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (omega n p : ℝ) / ((p : ℝ) - (omega n p : ℝ))

def muSqf (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

def sieveSet (n D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, 0 < omega n p)

lemma omega_lt_prime {n p : ℕ} (hp : p.Prime) : omega n p < p := by
  unfold omega
  split_ifs with h1 h2
  · exact hp.one_lt
  · have hp2 : p ≠ 2 := fun h => h1 (Or.inl h)
    have h5 : 5 ≤ p := by
      have := hp.two_le
      omega
    omega
  · exact hp.pos

lemma omega_le_prime {n p : ℕ} (hp : p.Prime) : omega n p ≤ p :=
  le_of_lt (omega_lt_prime hp)

lemma omegaD_le_self {n d : ℕ} (hd : Squarefree d) : omegaD n d ≤ d := by
  unfold omegaD
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.prod_le_prod' fun p hp => omega_le_prime (Nat.prime_of_mem_primeFactors hp)

lemma sub_omega_pos {n p : ℕ} (hp : p.Prime) : (0 : ℝ) < (p : ℝ) - (omega n p : ℝ) := by
  have : (omega n p : ℝ) < (p : ℝ) := by exact_mod_cast omega_lt_prime hp
  linarith

lemma omegaD_pos_of_mem {n D d : ℕ} (hd : d ∈ sieveSet n D) : 0 < omegaD n d := by
  simp only [sieveSet, Finset.mem_filter] at hd
  exact Finset.prod_pos fun p hp => hd.2.2 p hp

lemma fVal_pos_of_mem {n D d : ℕ} (hd : d ∈ sieveSet n D) : 0 < fVal n d := by
  unfold fVal
  have h1 : (0 : ℝ) < (omegaD n d : ℝ) := by exact_mod_cast omegaD_pos_of_mem hd
  have h2 : (0 : ℝ) < (d : ℝ) := by
    simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd
    exact_mod_cast (show 0 < d by omega)
  exact div_pos h1 h2

lemma gVal_pos_of_mem {n D d : ℕ} (hd : d ∈ sieveSet n D) : 0 < gVal n d := by
  simp only [sieveSet, Finset.mem_filter] at hd
  unfold gVal
  refine Finset.prod_pos fun p hp => div_pos ?_ (sub_omega_pos (Nat.prime_of_mem_primeFactors hp))
  exact_mod_cast hd.2.2 p hp

lemma fVal_eq_prod_of_squarefree {n d : ℕ} (hd : Squarefree d) :
    fVal n d = ∏ p ∈ d.primeFactors, (omega n p : ℝ) / (p : ℝ) := by
  unfold fVal omegaD
  conv_lhs =>
    rhs
    rw [← Nat.prod_primeFactors_of_squarefree hd]
  push_cast
  rw [Finset.prod_div_distrib]

lemma gVal_mul_of_coprime {n a b : ℕ} (hcop : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    gVal n (a * b) = gVal n a * gVal n b := by
  unfold gVal
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma muSqf_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    muSqf (a * b) = muSqf a * muSqf b := by
  unfold muSqf
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

lemma fVal_mul_eq_gcd_mul_lcm {n a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    fVal n a * fVal n b = fVal n (Nat.gcd a b) * fVal n (Nat.lcm a b) := by
  have hgcd : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  have hlcm : Squarefree (Nat.lcm a b) := squarefree_lcm_of_squarefree ha hb
  rw [fVal_eq_prod_of_squarefree ha, fVal_eq_prod_of_squarefree hb,
    fVal_eq_prod_of_squarefree hgcd, fVal_eq_prod_of_squarefree hlcm,
    primeFactors_gcd_of_squarefree ha hb, primeFactors_lcm_of_squarefree ha hb,
    mul_comm (∏ p ∈ a.primeFactors ∩ b.primeFactors, _)]
  exact (Finset.prod_union_inter).symm

lemma inv_fVal_eq_sum_inv_gVal {n d : ℕ} (hd : Squarefree d)
    (hpos : ∀ p ∈ d.primeFactors, 0 < omega n p) :
    (fVal n d)⁻¹ = ∑ u ∈ d.divisors, (gVal n u)⁻¹ := by
  classical
  rw [sum_divisors_of_squarefree hd, fVal_eq_prod_of_squarefree hd, ← Finset.prod_inv_distrib]
  have hterm :
      ∏ p ∈ d.primeFactors, ((omega n p : ℝ) / (p : ℝ))⁻¹ =
      ∏ p ∈ d.primeFactors, (((omega n p : ℝ) / ((p : ℝ) - (omega n p : ℝ)))⁻¹ + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hω : (0 : ℝ) < (omega n p : ℝ) := by exact_mod_cast hpos p hp
    have hsub : (0 : ℝ) < (p : ℝ) - (omega n p : ℝ) :=
      sub_omega_pos (Nat.prime_of_mem_primeFactors hp)
    field_simp
    ring
  rw [hterm, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSsub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
  simp only [Finset.prod_const_one, mul_one, gVal, primeFactors_prod_primes S hSprime,
    Finset.prod_inv_distrib]

lemma gVal_div_fVal_eq_sum_gVal {n d : ℕ} (hd : Squarefree d)
    (hpos : ∀ p ∈ d.primeFactors, 0 < omega n p) :
    gVal n d / fVal n d = ∑ u ∈ d.divisors, gVal n u := by
  classical
  rw [sum_divisors_of_squarefree hd, fVal_eq_prod_of_squarefree hd, gVal, ← Finset.prod_div_distrib]
  have hterm :
      ∏ p ∈ d.primeFactors,
        ((omega n p : ℝ) / ((p : ℝ) - (omega n p : ℝ)) / ((omega n p : ℝ) / (p : ℝ))) =
      ∏ p ∈ d.primeFactors, ((omega n p : ℝ) / ((p : ℝ) - (omega n p : ℝ)) + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hω : (0 : ℝ) < (omega n p : ℝ) := by exact_mod_cast hpos p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hsub : (0 : ℝ) < (p : ℝ) - (omega n p : ℝ) :=
      sub_omega_pos (Nat.prime_of_mem_primeFactors hp)
    field_simp
    ring
  rw [hterm, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSsub : S ⊆ d.primeFactors := Finset.mem_powerset.mp hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
  simp only [Finset.prod_const_one, mul_one, gVal, primeFactors_prod_primes S hSprime]

lemma sum_muSqf_divisors {m : ℕ} (hm : Squarefree m) :
    ∑ u ∈ m.divisors, muSqf u = if m = 1 then 1 else 0 := by
  classical
  rw [sum_divisors_of_squarefree hm]
  have h1 :
      ∑ S ∈ m.primeFactors.powerset, muSqf (∏ p ∈ S, p) =
      ∑ S ∈ m.primeFactors.powerset, ((-1 : ℝ) ^ S.card * ∏ _p ∈ m.primeFactors \ S, (1 : ℝ)) *
        ∏ _p ∈ S, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSsub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
    have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
    simp only [muSqf, primeFactors_prod_primes S hSprime, Finset.prod_const_one, mul_one]
  rw [h1, ← Finset.prod_sub]
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]
      have hm0 : m ≠ 0 := hm.ne_zero
      omega
    rcases hne with ⟨p, hp⟩
    exact Finset.prod_eq_zero hp (sub_self 1)

/-- Number of solutions `s ∈ {0, ..., m - 1}` to `m ∣ n^2 + s^2`. -/
def solCount (n m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card

lemma solCount_eq_zmod_card {n m : ℕ} [NeZero m] :
    solCount n m =
      ((Finset.univ : Finset (ZMod m)).filter (fun s => (n : ZMod m) ^ 2 + s ^ 2 = 0)).card := by
  classical
  unfold solCount
  refine Finset.card_bij (fun s _ => (s : ZMod m)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have h0 : ((n ^ 2 + s ^ 2 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ m).mpr hs.2
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    have h1 := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs₁.1, Nat.mod_eq_of_lt hs₂.1] at h1
    exact h1
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using hz

lemma solCount_prime {n p : ℕ} (hn : Odd n) (hp : p.Prime) :
    solCount n p = omega n p := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  unfold omega
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos (Or.inl rfl)]
    unfold solCount
    have hfilt : (Finset.range 2).filter (fun s => 2 ∣ n ^ 2 + s ^ 2) = {1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      rcases hn with ⟨k, rfl⟩
      constructor
      · rintro ⟨hs, hdvd⟩
        have hsq : (2 * k + 1) ^ 2 + s ^ 2 = 4 * k ^ 2 + 4 * k + 1 + s ^ 2 := by ring
        rw [hsq] at hdvd
        interval_cases s
        · omega
        · rfl
      · rintro rfl
        exact ⟨by decide, ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩⟩
    rw [hfilt, Finset.card_singleton]
  · rw [solCount_eq_zmod_card]
    by_cases hpn : p ∣ n
    · rw [if_pos (Or.inr hpn)]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      have hfilt :
          ((Finset.univ : Finset (ZMod p)).filter (fun s => (n : ZMod p) ^ 2 + s ^ 2 = 0)) =
          {(0 : ZMod p)} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hn0,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_eq_zero_iff]
      rw [hfilt, Finset.card_singleton]
    · rw [if_neg (by tauto)]
      have hn0 : (n : ZMod p) ≠ 0 := by
        intro h
        exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have hodd : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with rfl | h
          · exact absurd rfl hp2
          · exact h
        omega
      rcases hp_mod with hp1 | hp3
      · rw [if_pos hp1]
        have hsq : IsSquare (-1 : ZMod p) :=
          (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
        rcases hsq with ⟨r, hr⟩
        have hr2 : r ^ 2 = -1 := by rw [sq, ← hr]
        have hfilt :
            ((Finset.univ : Finset (ZMod p)).filter (fun s => (n : ZMod p) ^ 2 + s ^ 2 = 0)) =
            {r * (n : ZMod p), -(r * (n : ZMod p))} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hs
            have hfac : (s - r * (n : ZMod p)) * (s + r * (n : ZMod p)) = 0 := by
              calc
                (s - r * (n : ZMod p)) * (s + r * (n : ZMod p))
                    = s ^ 2 - r ^ 2 * (n : ZMod p) ^ 2 := by ring
                _ = s ^ 2 - (-1) * (n : ZMod p) ^ 2 := by rw [hr2]
                _ = (n : ZMod p) ^ 2 + s ^ 2 := by ring
                _ = 0 := hs
            rcases mul_eq_zero.mp hfac with h | h
            · left; exact sub_eq_zero.mp h
            · right; exact eq_neg_of_add_eq_zero_left h
          · rintro (rfl | rfl)
            · calc
                (n : ZMod p) ^ 2 + (r * (n : ZMod p)) ^ 2
                    = (n : ZMod p) ^ 2 * (1 + r ^ 2) := by ring
                _ = (n : ZMod p) ^ 2 * (1 + -1) := by rw [hr2]
                _ = 0 := by ring
            · calc
                (n : ZMod p) ^ 2 + (-(r * (n : ZMod p))) ^ 2
                    = (n : ZMod p) ^ 2 * (1 + r ^ 2) := by ring
                _ = (n : ZMod p) ^ 2 * (1 + -1) := by rw [hr2]
                _ = 0 := by ring
        have hne : r * (n : ZMod p) ≠ -(r * (n : ZMod p)) := by
          intro hEq
          have h2 : (2 : ZMod p) * (r * (n : ZMod p)) = 0 := by
            calc
              (2 : ZMod p) * (r * (n : ZMod p)) = r * (n : ZMod p) + r * (n : ZMod p) := by ring
              _ = r * (n : ZMod p) + -(r * (n : ZMod p)) := by nth_rw 2 [hEq]
              _ = 0 := add_neg_cancel _
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
          have hrne : r ≠ 0 := by
            intro h
            rw [h, zero_pow (by decide)] at hr2
            have : (1 : ZMod p) = 0 := by
              calc (1 : ZMod p) = -(-1) := by ring
              _ = -0 := by rw [← hr2]
              _ = 0 := neg_zero
            exact one_ne_zero this
          rcases mul_eq_zero.mp h2 with h | h
          · exact h2ne h
          · rcases mul_eq_zero.mp h with h | h
            · exact hrne h
            · exact hn0 h
        rw [hfilt, Finset.card_pair hne]
      · rw [if_neg (by omega)]
        have hnsq : ¬ IsSquare (-1 : ZMod p) := by
          rw [ZMod.exists_sq_eq_neg_one_iff (p := p)]
          omega
        have hfilt :
            ((Finset.univ : Finset (ZMod p)).filter (fun s => (n : ZMod p) ^ 2 + s ^ 2 = 0)) =
            ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hs
          apply hnsq
          refine ⟨s * (n : ZMod p)⁻¹, ?_⟩
          have hs2 : s ^ 2 = -((n : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hs
          calc
            (-1 : ZMod p) = -((n : ZMod p) ^ 2) * ((n : ZMod p)⁻¹) ^ 2 := by
              field_simp
            _ = s ^ 2 * ((n : ZMod p)⁻¹) ^ 2 := by rw [hs2]
            _ = (s * (n : ZMod p)⁻¹) * (s * (n : ZMod p)⁻¹) := by ring
        rw [hfilt, Finset.card_empty]

lemma solCount_mul_of_coprime {n a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    solCount n (a * b) = solCount n a * solCount n b := by
  classical
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [solCount_eq_zmod_card, solCount_eq_zmod_card, solCount_eq_zmod_card]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hs ⊢
    have hmap : e ((n : ZMod (a * b)) ^ 2 + s ^ 2) = 0 := by rw [hs, map_zero]
    rw [map_add, map_pow, map_pow, map_natCast] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro s₁ _ s₂ _ h
    exact e.injective h
  · rintro ⟨s₁, s₂⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨e.symm (s₁, s₂), ?_, e.apply_symm_apply _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_zero, map_add, map_pow, map_pow, map_natCast, e.apply_symm_apply]
    exact Prod.ext h.1 h.2

lemma solCount_eq_omegaD_of_squarefree {n m : ℕ} (hn : Odd n) (hm : Squarefree m) :
    solCount n m = omegaD n m := by
  classical
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      solCount n (∏ p ∈ S, p) = ∏ p ∈ S, omega n p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [solCount]
    | @insert p s hp ih =>
      intro hS
      have hp_prime : p.Prime := hS p (mem_insert_self p s)
      have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
          hp ((Nat.prime_dvd_prime_iff_eq hp_prime (hs_prime q hq)).mp hdvd ▸ hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        solCount_mul_of_coprime hp_prime.ne_zero (prod_primes_ne_zero hs_prime) hcop,
        solCount_prime hn hp_prime, ih hs_prime]
  unfold omegaD
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  exact hprod m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

lemma card_filter_Ico_block {n m j : ℕ} :
    ((Finset.Ico (j * m) ((j + 1) * m)).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card =
      solCount n m := by
  classical
  unfold solCount
  refine Finset.card_bij (fun s _ => s - j * m) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hs ⊢
    have hmul : (j + 1) * m = j * m + m := by ring
    refine ⟨by omega, ?_⟩
    have hs_eq : s = j * m + (s - j * m) := by omega
    have hexp : n ^ 2 + s ^ 2 = n ^ 2 + (s - j * m) ^ 2 + m * (j * j * m + 2 * j * (s - j * m)) := by
      conv_lhs => rw [hs_eq]
      ring
    rw [hexp] at hs
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp hs.2
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs₁ hs₂
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨j * m + r, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hmul : (j + 1) * m = j * m + m := by ring
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hexp : n ^ 2 + (j * m + r) ^ 2 = n ^ 2 + r ^ 2 + m * (j * j * m + 2 * j * r) := by ring
    rw [hexp]
    exact dvd_add hr.2 (dvd_mul_right m _)

lemma card_filter_Ico_zero_mul {n m q : ℕ} :
    ((Finset.Ico 0 (q * m)).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card = q * solCount n m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * m = q * m + m := by ring
    have hsplit : Finset.Ico 0 ((q + 1) * m) = Finset.Ico 0 (q * m) ∪ Finset.Ico (q * m) ((q + 1) * m) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico 0 (q * m)) (Finset.Ico (q * m) ((q + 1) * m)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_Ico] at hs1 hs2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_filter_Ico_block]
    ring

lemma card_Ico_one_abs_sub_le {n m : ℕ} (hn : Odd n) (hn1 : 1 ≤ n) (hm : Squarefree m) :
    |(((Finset.Ico 1 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) -
        fVal n m * (n : ℝ)| ≤ (omegaD n m : ℝ) + 1 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  let q := n / m
  have hqm_le : q * m ≤ n := by
    have := Nat.div_mul_le_self n m
    simpa [q] using this
  have hn_lt : n < (q + 1) * m := by
    have h1 := Nat.div_add_mod n m
    have h2 := Nat.mod_lt n hm_pos
    dsimp [q]
    nlinarith only [h1, h2]
  have hsub1 : Finset.Ico 0 (q * m) ⊆ Finset.Ico 0 n :=
    Finset.Ico_subset_Ico_right hqm_le
  have hsub2 : Finset.Ico 0 n ⊆ Finset.Ico 0 ((q + 1) * m) :=
    Finset.Ico_subset_Ico_right (le_of_lt hn_lt)
  have hlo : q * omegaD n m ≤ ((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card := by
    rw [← solCount_eq_omegaD_of_squarefree hn hm, ← card_filter_Ico_zero_mul]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub1)
  have hhi : ((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card ≤ (q + 1) * omegaD n m := by
    rw [← solCount_eq_omegaD_of_squarefree hn hm, ← card_filter_Ico_zero_mul]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub2)
  have hIco : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
    ext s
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  have hdiff_le : ((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card ≤
      ((Finset.Ico 1 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card + 1 := by
    rw [hIco, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h => h0_not (Finset.mem_filter.mp h).1)]
    · omega
  have hle_zero : ((Finset.Ico 1 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card ≤
      ((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left (by omega)))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hqR_lo : (q : ℝ) * (omegaD n m : ℝ) ≤ fVal n m * (n : ℝ) := by
    unfold fVal
    rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
    have : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqm_le
    have hω : (0 : ℝ) ≤ (omegaD n m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hqR_hi : fVal n m * (n : ℝ) ≤ ((q : ℝ) + 1) * (omegaD n m : ℝ) := by
    unfold fVal
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    have : (n : ℝ) ≤ ((q : ℝ) + 1) * (m : ℝ) := by exact_mod_cast le_of_lt hn_lt
    have hω : (0 : ℝ) ≤ (omegaD n m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hloR : (q : ℝ) * (omegaD n m : ℝ) ≤
      (((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) ≤
      ((q : ℝ) + 1) * (omegaD n m : ℝ) := by
    exact_mod_cast hhi
  have hdiffR : (((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) ≤
      (((Finset.Ico 1 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) + 1 := by
    exact_mod_cast hdiff_le
  have hleR : (((Finset.Ico 1 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) ≤
      (((Finset.Ico 0 n).filter (fun s => m ∣ n ^ 2 + s ^ 2)).card : ℝ) := by
    exact_mod_cast hle_zero
  rw [abs_le]
  constructor <;> linarith

/-- Selberg denominator `G(D) = ∑_{r ∈ 𝒟(D)} g(r)`. -/
noncomputable def selbergG (n D : ℕ) : ℝ :=
  ∑ r ∈ sieveSet n D, gVal n r

/-- Optimal Selberg sieve weights `λ(d)`. -/
noncomputable def selbergLam (n D d : ℕ) : ℝ :=
  (muSqf d / (selbergG n D * fVal n d)) *
    ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), gVal n t

lemma one_mem_sieveSet {n D : ℕ} (hD : 1 ≤ D) : 1 ∈ sieveSet n D := by
  simp [sieveSet, hD]

lemma selbergG_pos {n D : ℕ} (hD : 1 ≤ D) : 0 < selbergG n D := by
  unfold selbergG
  have h1 : 1 ∈ sieveSet n D := one_mem_sieveSet hD
  have hg1 : gVal n 1 = 1 := by simp [gVal]
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = gVal n 1 := hg1.symm
    _ ≤ ∑ r ∈ sieveSet n D, gVal n r :=
      Finset.single_le_sum (fun r hr => le_of_lt (gVal_pos_of_mem hr)) h1

lemma selbergLam_one {n D : ℕ} (hD : 1 ≤ D) : selbergLam n D 1 = 1 := by
  unfold selbergLam
  have hG : selbergG n D ≠ 0 := ne_of_gt (selbergG_pos hD)
  have hmu : muSqf 1 = 1 := by simp [muSqf]
  have hf : fVal n 1 = 1 := by simp [fVal, omegaD]
  have hfilt : (sieveSet n D).filter (fun t => 1 ∣ t) = sieveSet n D := by
    ext t
    simp
  rw [hmu, hf, hfilt, mul_one]
  change 1 / selbergG n D * selbergG n D = 1
  exact one_div_mul_cancel hG

lemma abs_selbergLam_le_one {n D d : ℕ} (hD : 1 ≤ D) (hd : d ∈ sieveSet n D) :
    |selbergLam n D d| ≤ 1 := by
  classical
  have hG_pos : 0 < selbergG n D := selbergG_pos hD
  have hf_pos : 0 < fVal n d := fVal_pos_of_mem hd
  have hd_mem := hd
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd_mem
  have hd_sqf : Squarefree d := hd_mem.2.1
  have hd_pos : ∀ p ∈ d.primeFactors, 0 < omega n p := hd_mem.2.2
  have hsum_nonneg : 0 ≤ ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), gVal n t :=
    Finset.sum_nonneg fun t ht => le_of_lt (gVal_pos_of_mem (Finset.mem_filter.mp ht).1)
  have habs :
      |selbergLam n D d| =
      (1 / (selbergG n D * fVal n d)) *
        ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), gVal n t := by
    unfold selbergLam
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hG_pos hf_pos), abs_of_nonneg hsum_nonneg]
    have hmu : |muSqf d| = 1 := by simp [muSqf]
    rw [hmu]
  rw [habs]
  let Vd : Finset ℕ := (sieveSet n D).filter (fun v => Nat.Coprime d v ∧ d * v ≤ D)
  have hsum_Vd :
      ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), gVal n t =
      gVal n d * ∑ v ∈ Vd, gVal n v := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t / d) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Vd, Finset.mem_filter, sieveSet, Finset.mem_Icc] at ht ⊢
      rcases ht with ⟨⟨⟨ht1, htD⟩, ht_sqf, ht_pos⟩, hdvd⟩
      have hv_eq : d * (t / d) = t := Nat.mul_div_cancel' hdvd
      have hdv_pos : 1 ≤ t / d := by
        have hne : t / d ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hv_eq
          omega
        exact Nat.pos_of_ne_zero hne
      have hv_le : t / d ≤ D := le_trans (Nat.div_le_self t d) htD
      have hv_sqf : Squarefree (t / d) := ht_sqf.squarefree_of_dvd ⟨d, by rw [mul_comm, hv_eq]⟩
      have hcop : Nat.Coprime d (t / d) := by
        rw [← hv_eq] at ht_sqf
        exact (Nat.squarefree_mul_iff.mp ht_sqf).1
      have hv_pos : ∀ p ∈ (t / d).primeFactors, 0 < omega n p := fun p hp =>
        ht_pos p (Nat.primeFactors_mono ⟨d, by rw [mul_comm, hv_eq]⟩ ht_sqf.ne_zero hp)
      exact ⟨⟨⟨hdv_pos, hv_le⟩, hv_sqf, hv_pos⟩, hcop, by rw [hv_eq]; exact htD⟩
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : d * (t₁ / d) = t₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp ht₁).2
      have h2 : d * (t₂ / d) = t₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp ht₂).2
      rw [← h1, ← h2, hEq]
    · intro v hv
      simp only [Vd, Finset.mem_filter, sieveSet, Finset.mem_Icc] at hv
      rcases hv with ⟨⟨⟨hv1, _⟩, hv_sqf, hv_pos⟩, hcop, hdvD⟩
      refine ⟨d * v, ?_, Nat.mul_div_cancel_left v (by omega)⟩
      simp only [Finset.mem_filter, sieveSet, Finset.mem_Icc]
      refine ⟨⟨⟨by nlinarith, hdvD⟩, (Nat.squarefree_mul hcop).mpr ⟨hd_sqf, hv_sqf⟩, ?_⟩,
        dvd_mul_right d v⟩
      intro p hp
      rw [Nat.primeFactors_mul hd_sqf.ne_zero hv_sqf.ne_zero, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact hd_pos p hp
      · exact hv_pos p hp
    · intro t ht
      simp only [Finset.mem_filter, sieveSet] at ht
      have hv_eq : d * (t / d) = t := Nat.mul_div_cancel' ht.2
      have ht_sqf : Squarefree t := ht.1.2.1
      have hcop : Nat.Coprime d (t / d) := by
        rw [← hv_eq] at ht_sqf
        exact (Nat.squarefree_mul_iff.mp ht_sqf).1
      have hv_ne : t / d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hv_eq; exact ht_sqf.ne_zero hv_eq.symm
      rw [← gVal_mul_of_coprime hcop hd_sqf.ne_zero hv_ne, hv_eq]
  have hprod_le : (gVal n d / fVal n d) * ∑ v ∈ Vd, gVal n v ≤ selbergG n D := by
    rw [gVal_div_fVal_eq_sum_gVal hd_sqf hd_pos, Finset.sum_mul_sum, ← Finset.sum_product']
    unfold selbergG
    have hmul_eq :
        ∑ uv ∈ d.divisors ×ˢ Vd, gVal n uv.1 * gVal n uv.2 =
        ∑ uv ∈ d.divisors ×ˢ Vd, gVal n (uv.1 * uv.2) := by
      refine Finset.sum_congr rfl fun uv huv => ?_
      simp only [Finset.mem_product, Nat.mem_divisors, Vd, Finset.mem_filter, sieveSet] at huv
      have hu_ne : uv.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd_sqf.ne_zero huv.1.1
      have hv_ne : uv.2 ≠ 0 := huv.2.1.2.1.ne_zero
      have hcop_uv : Nat.Coprime uv.1 uv.2 := huv.2.2.1.coprime_dvd_left huv.1.1
      exact (gVal_mul_of_coprime hcop_uv hu_ne hv_ne).symm
    rw [hmul_eq]
    have hinj :
        Set.InjOn (fun uv : ℕ × ℕ => uv.1 * uv.2)
          ((d.divisors ×ˢ Vd : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have hv1 : Nat.Coprime d v₁ := (Finset.mem_filter.mp h₁.2).2.1
      have hv2 : Nat.Coprime d v₂ := (Finset.mem_filter.mp h₂.2).2.1
      have hu1_eq : Nat.gcd (u₁ * v₁) d = u₁ := gcd_mul_eq_left_of_dvd_of_coprime h₁.1.1 hv1
      have hu2_eq : Nat.gcd (u₂ * v₂) d = u₂ := gcd_mul_eq_left_of_dvd_of_coprime h₂.1.1 hv2
      have hu : u₁ = u₂ := by rw [← hu1_eq, ← hu2_eq, hEq]
      have hu1_pos : 0 < u₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sqf.ne_zero h₁.1.1)
      have hv : v₁ = v₂ := Nat.eq_of_mul_eq_mul_left hu1_pos (by simpa [hu] using hEq)
      exact Prod.ext hu hv
    rw [← Finset.sum_image (f := fun r => gVal n r) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r hr _ => le_of_lt (gVal_pos_of_mem hr)
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨u, v⟩, huv, rfl⟩
    simp only [Finset.mem_product, Nat.mem_divisors, Vd, Finset.mem_filter, sieveSet,
      Finset.mem_Icc] at huv ⊢
    rcases huv with ⟨⟨hu_dvd, _⟩, ⟨⟨hv1, _⟩, hv_sqf, hv_pos⟩, hcop_dv, hdvD⟩
    have hu_pos_nat : 1 ≤ u := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sqf.ne_zero hu_dvd)
    have hu_le_d : u ≤ d := Nat.le_of_dvd (by omega) hu_dvd
    have hcop_uv : Nat.Coprime u v := hcop_dv.coprime_dvd_left hu_dvd
    have hu_sqf : Squarefree u := hd_sqf.squarefree_of_dvd hu_dvd
    refine ⟨⟨by nlinarith, by nlinarith⟩, (Nat.squarefree_mul hcop_uv).mpr ⟨hu_sqf, hv_sqf⟩, ?_⟩
    intro p hp
    rw [Nat.primeFactors_mul hu_sqf.ne_zero hv_sqf.ne_zero, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hd_pos p (Nat.primeFactors_mono hu_dvd hd_sqf.ne_zero hp)
    · exact hv_pos p hp
  calc
    (1 / (selbergG n D * fVal n d)) * ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), gVal n t
        = (gVal n d / fVal n d * ∑ v ∈ Vd, gVal n v) / selbergG n D := by
            rw [hsum_Vd]; ring
    _ ≤ selbergG n D / selbergG n D := div_le_div_of_nonneg_right hprod_le (le_of_lt hG_pos)
    _ = 1 := div_self (ne_of_gt hG_pos)

lemma selberg_y_eval {n D r : ℕ} (hD : 1 ≤ D) (hr : r ∈ sieveSet n D) :
    ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d), selbergLam n D d * fVal n d =
      (muSqf r * gVal n r) / selbergG n D := by
  classical
  have hG_ne : selbergG n D ≠ 0 := ne_of_gt (selbergG_pos hD)
  have hterm :
      ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d), selbergLam n D d * fVal n d =
      (1 / selbergG n D) *
        ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d),
          ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), muSqf d * gVal n t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem : d ∈ sieveSet n D := (Finset.mem_filter.mp hd).1
    have hf_ne : fVal n d ≠ 0 := ne_of_gt (fVal_pos_of_mem hd_mem)
    unfold selbergLam
    rw [← Finset.mul_sum]
    field_simp [hG_ne, hf_ne]
  rw [hterm]
  have hswap :
      ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d),
        ∑ t ∈ (sieveSet n D).filter (fun t => d ∣ t), muSqf d * gVal n t =
      ∑ t ∈ (sieveSet n D).filter (fun t => r ∣ t),
        gVal n t * ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d ∧ d ∣ t), muSqf d := by
    trans ∑ d ∈ sieveSet n D, ∑ t ∈ sieveSet n D,
        if r ∣ d ∧ d ∣ t then muSqf d * gVal n t else 0
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hrd : r ∣ d
      · simp [hrd, Finset.sum_filter]
      · simp [hrd]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hrt : r ∣ t
      · rw [if_pos hrt, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      · rw [if_neg hrt]
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with h
        · exact absurd (dvd_trans h.1 h.2) hrt
        · rfl
  rw [hswap]
  have hinner : ∀ t ∈ (sieveSet n D).filter (fun t => r ∣ t),
      ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d ∧ d ∣ t), muSqf d =
        if t = r then muSqf r else 0 := by
    intro t ht
    simp only [Finset.mem_filter, sieveSet, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨⟨ht1, htD⟩, ht_sqf, ht_pos⟩, hrt⟩
    let q := t / r
    have hrq : r * q = t := Nat.mul_div_cancel' hrt
    have hq_sqf : Squarefree q := ht_sqf.squarefree_of_dvd ⟨r, by rw [mul_comm, hrq]⟩
    have hr_ne : r ≠ 0 := ne_zero_of_dvd_ne_zero ht_sqf.ne_zero hrt
    have hbij :
        ∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d ∧ d ∣ t), muSqf d =
        ∑ u ∈ q.divisors, muSqf r * muSqf u := by
      refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, hq_sqf.ne_zero⟩
        have hdr : r * (d / r) = d := Nat.mul_div_cancel' hd.2.1
        rcases hd.2.2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmul_eq : r * q = r * (d / r * k) := by
          calc
            r * q = t := hrq
            _ = d * k := hk
            _ = r * (d / r) * k := by rw [hdr]
            _ = r * (d / r * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr_ne) hmul_eq
      · intro d₁ hd₁ d₂ hd₂ hEq
        have h1 : r * (d₁ / r) = d₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.1
        have h2 : r * (d₂ / r) = d₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.1
        rw [← h1, ← h2, hEq]
      · intro u hu
        rw [Nat.mem_divisors] at hu
        refine ⟨r * u, ?_, Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hr_ne)⟩
        have hru_dvd_t : r * u ∣ t := by
          rw [← hrq]
          exact Nat.mul_dvd_mul_left r hu.1
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq_sqf.ne_zero hu.1)
        have hru_le : r * u ≤ t := Nat.le_of_dvd (by omega) hru_dvd_t
        have hru_sqf : Squarefree (r * u) := ht_sqf.squarefree_of_dvd hru_dvd_t
        have hru_pos : ∀ p ∈ (r * u).primeFactors, 0 < omega n p := fun p hp =>
          ht_pos p (Nat.primeFactors_mono hru_dvd_t ht_sqf.ne_zero hp)
        simp only [Finset.mem_filter, sieveSet, Finset.mem_Icc]
        exact ⟨⟨⟨by have := Nat.pos_of_ne_zero hr_ne; nlinarith, by omega⟩, hru_sqf, hru_pos⟩,
          dvd_mul_right r u, hru_dvd_t⟩
      · intro d hd
        have hdr : r * (d / r) = d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2.1
        have hd_sqf : Squarefree d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1
        have hcop_du : Nat.Coprime r (d / r) := by
          rw [← hdr] at hd_sqf
          exact (Nat.squarefree_mul_iff.mp hd_sqf).1
        have hu_ne : d / r ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hdr; exact hd_sqf.ne_zero hdr.symm
        rw [← hdr, muSqf_mul_of_coprime hcop_du hr_ne hu_ne,
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr_ne)]
    rw [hbij, ← Finset.mul_sum, sum_muSqf_divisors hq_sqf]
    by_cases htr : t = r
    · subst htr
      have hq1 : q = 1 := Nat.div_self (Nat.pos_of_ne_zero hr_ne)
      simp [hq1]
    · have hq1 : q ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hrq
        exact htr hrq.symm
      simp [htr, hq1]
  rw [Finset.sum_congr rfl fun t ht => by rw [hinner t ht]]
  have hsingle :
      ∑ t ∈ (sieveSet n D).filter (fun t => r ∣ t),
        gVal n t * (if t = r then muSqf r else 0) = gVal n r * muSqf r := by
    have hr_in : r ∈ (sieveSet n D).filter (fun t => r ∣ t) :=
      Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
    rw [Finset.sum_eq_single r]
    · simp
    · intro t _ htr; simp [htr]
    · intro h; exact absurd hr_in h
  rw [hsingle]
  ring

lemma selberg_quadratic_eval {n D : ℕ} (hD : 1 ≤ D) :
    ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
      selbergLam n D d₁ * selbergLam n D d₂ * fVal n (Nat.lcm d₁ d₂) =
      1 / selbergG n D := by
  classical
  have hG_ne : selbergG n D ≠ 0 := ne_of_gt (selbergG_pos hD)
  have hstep1 :
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        selbergLam n D d₁ * selbergLam n D d₂ * fVal n (Nat.lcm d₁ d₂) =
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂) *
          ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (gVal n r)⁻¹ := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd1_m := hd₁
    have hd2_m := hd₂
    simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd1_m hd2_m
    have hgcd_sqf : Squarefree (Nat.gcd d₁ d₂) :=
      hd1_m.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hgcd_pos : ∀ p ∈ (Nat.gcd d₁ d₂).primeFactors, 0 < omega n p := fun p hp =>
      hd1_m.2.2 p (Nat.primeFactors_mono (Nat.gcd_dvd_left d₁ d₂) hd1_m.2.1.ne_zero hp)
    have hgcd_mem : Nat.gcd d₁ d₂ ∈ sieveSet n D := by
      simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero hgcd_sqf.ne_zero, ?_⟩, hgcd_sqf, hgcd_pos⟩
      have : Nat.gcd d₁ d₂ ≤ d₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)
      omega
    have hfgcd_ne : fVal n (Nat.gcd d₁ d₂) ≠ 0 := ne_of_gt (fVal_pos_of_mem hgcd_mem)
    rw [← inv_fVal_eq_sum_inv_gVal hgcd_sqf hgcd_pos]
    have hmul := fVal_mul_eq_gcd_mul_lcm (n := n) hd1_m.2.1 hd2_m.2.1
    have hlcm_eq : fVal n (Nat.lcm d₁ d₂) = fVal n d₁ * fVal n d₂ * (fVal n (Nat.gcd d₁ d₂))⁻¹ := by
      field_simp [hfgcd_ne]
      linarith
    rw [hlcm_eq]
    ring
  rw [hstep1]
  have hdiv_eq : ∀ d₁ ∈ sieveSet n D, ∀ d₂ ∈ sieveSet n D,
      (Nat.gcd d₁ d₂).divisors = (sieveSet n D).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    ext r
    simp only [Nat.mem_divisors, Finset.mem_filter, sieveSet, Finset.mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hr1, hr2⟩, _⟩
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd₁.2.1.ne_zero hr1)
      have hr_le : r ≤ D := le_trans (Nat.le_of_dvd (by omega) hr1) hd₁.1.2
      have hr_sqf : Squarefree r := hd₁.2.1.squarefree_of_dvd hr1
      have hr_om : ∀ p ∈ r.primeFactors, 0 < omega n p := fun p hp =>
        hd₁.2.2 p (Nat.primeFactors_mono hr1 hd₁.2.1.ne_zero hp)
      exact ⟨⟨⟨hr_pos, hr_le⟩, hr_sqf, hr_om⟩, hr1, hr2⟩
    · rintro ⟨_, hr1, hr2⟩
      exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left hd₁.2.1.ne_zero⟩
  have hstep2 :
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂) *
          ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (gVal n r)⁻¹ =
      ∑ r ∈ sieveSet n D, (gVal n r)⁻¹ *
        (∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d), selbergLam n D d * fVal n d) ^ 2 := by
    calc
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
          (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂) *
            ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (gVal n r)⁻¹
          = ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D, ∑ r ∈ sieveSet n D,
              if r ∣ d₁ ∧ r ∣ d₂ then
                (gVal n r)⁻¹ * (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂)
              else 0 := by
            refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
            rw [hdiv_eq d₁ hd₁ d₂ hd₂, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
      _ = ∑ d₁ ∈ sieveSet n D, ∑ r ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
              if r ∣ d₁ ∧ r ∣ d₂ then
                (gVal n r)⁻¹ * (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂)
              else 0 := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ r ∈ sieveSet n D, ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
              if r ∣ d₁ ∧ r ∣ d₂ then
                (gVal n r)⁻¹ * (selbergLam n D d₁ * fVal n d₁) * (selbergLam n D d₂ * fVal n d₂)
              else 0 := Finset.sum_comm
      _ = ∑ r ∈ sieveSet n D, (gVal n r)⁻¹ *
            (∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d), selbergLam n D d * fVal n d) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases hrd1 : r ∣ d₁
            · rw [if_pos hrd1, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases hrd2 : r ∣ d₂
              · simp only [hrd1, hrd2, and_self, ite_true]; ring
              · simp [hrd2]
            · rw [if_neg hrd1]
              exact Finset.sum_eq_zero fun d₂ _ => by simp [hrd1]
  rw [hstep2]
  have hstep3 :
      ∑ r ∈ sieveSet n D, (gVal n r)⁻¹ *
        (∑ d ∈ (sieveSet n D).filter (fun d => r ∣ d), selbergLam n D d * fVal n d) ^ 2 =
      ∑ r ∈ sieveSet n D, gVal n r / (selbergG n D) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [selberg_y_eval hD hr]
    have hg_ne : gVal n r ≠ 0 := ne_of_gt (gVal_pos_of_mem hr)
    have hmu2 : (muSqf r) ^ 2 = 1 := by
      unfold muSqf
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      (gVal n r)⁻¹ * (muSqf r * gVal n r / selbergG n D) ^ 2
          = (muSqf r) ^ 2 * ((gVal n r)⁻¹ * (gVal n r) ^ 2 / (selbergG n D) ^ 2) := by ring
      _ = 1 * ((gVal n r)⁻¹ * (gVal n r) ^ 2 / (selbergG n D) ^ 2) := by rw [hmu2]
      _ = gVal n r / (selbergG n D) ^ 2 := by field_simp [hg_ne, hG_ne]
  rw [hstep3, ← Finset.sum_div]
  change selbergG n D / (selbergG n D) ^ 2 = 1 / selbergG n D
  field_simp [hG_ne]

/-- The main Selberg sieve upper bound for OEIS A069004. -/
lemma sumOfSquaresPrimeCount_le_selberg {n D : ℕ} (hn : Odd n) (hD : 1 ≤ D) (hDn : D < n) :
    ((∑ s ∈ Finset.Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0 : ℕ) : ℝ) ≤
      (n : ℝ) / selbergG n D + 2 * (D : ℝ) ^ 4 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hpt :
      ((∑ s ∈ Finset.Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0 : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Ico 1 n,
        (∑ d ∈ (sieveSet n D).filter (fun d => d ∣ n ^ 2 + s ^ 2), selbergLam n D d) ^ 2 := by
    push_cast
    refine Finset.sum_le_sum fun s hs => ?_
    by_cases hp : (n ^ 2 + s ^ 2).Prime
    · rw [if_pos hp]
      have hgt : D < n ^ 2 + s ^ 2 := by
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        nlinarith
      have hfilt : (sieveSet n D).filter (fun d => d ∣ n ^ 2 + s ^ 2) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdvd⟩
          rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
          · rfl
          · have hdD : n ^ 2 + s ^ 2 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
            omega
        · rintro rfl
          exact ⟨one_mem_sieveSet hD, one_dvd _⟩
      rw [hfilt, Finset.sum_singleton, selbergLam_one hD]
      norm_num
    · rw [if_neg hp]
      exact sq_nonneg _
  have hexpand :
      ∑ s ∈ Finset.Ico 1 n,
        (∑ d ∈ (sieveSet n D).filter (fun d => d ∣ n ^ 2 + s ^ 2), selbergLam n D d) ^ 2 =
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        selbergLam n D d₁ * selbergLam n D d₂ *
          (((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) := by
    trans ∑ s ∈ Finset.Ico 1 n, ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        if Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2 then selbergLam n D d₁ * selbergLam n D d₂ else 0
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n ^ 2 + s ^ 2
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n ^ 2 + s ^ 2
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) hl))]
      · rw [if_neg h1]
        refine (Finset.sum_eq_zero fun d₂ _ => ?_).symm
        rw [if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) hl))]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit :
      ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
        selbergLam n D d₁ * selbergLam n D d₂ *
          (((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) ≤
      (n : ℝ) / selbergG n D + 2 * (D : ℝ) ^ 4 := by
    have hrewrite :
        ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
          selbergLam n D d₁ * selbergLam n D d₂ *
            (((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) =
        (n : ℝ) * (∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
          selbergLam n D d₁ * selbergLam n D d₂ * fVal n (Nat.lcm d₁ d₂)) +
        ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
          selbergLam n D d₁ * selbergLam n D d₂ *
            ((((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
              fVal n (Nat.lcm d₁ d₂) * (n : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hrewrite, selberg_quadratic_eval hD, mul_one_div]
    have hcard_le : ((sieveSet n D).card : ℝ) ≤ (D : ℝ) := by
      have h1 : (sieveSet n D).card ≤ (Finset.Icc 1 D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 1 D).card = D := by simp
      exact_mod_cast (h1.trans_eq h2)
    have herr_term : ∀ d₁ ∈ sieveSet n D, ∀ d₂ ∈ sieveSet n D,
        selbergLam n D d₁ * selbergLam n D d₂ *
          ((((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
            fVal n (Nat.lcm d₁ d₂) * (n : ℝ)) ≤ 2 * (D : ℝ) ^ 2 := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_m := hd₁
      have hd2_m := hd₂
      simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd1_m hd2_m
      have hlcm_sqf : Squarefree (Nat.lcm d₁ d₂) :=
        squarefree_lcm_of_squarefree hd1_m.2.1 hd2_m.2.1
      have hlam1 : |selbergLam n D d₁| ≤ 1 := abs_selbergLam_le_one hD hd₁
      have hlam2 : |selbergLam n D d₂| ≤ 1 := abs_selbergLam_le_one hD hd₂
      have hrem := card_Ico_one_abs_sub_le hn hn1 hlcm_sqf
      have hlcm_le : Nat.lcm d₁ d₂ ≤ D ^ 2 := by
        have h1 : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := by
          have hpos : 0 < Nat.gcd d₁ d₂ :=
            Nat.gcd_pos_of_pos_left d₂ (by omega)
          have hmul := Nat.gcd_mul_lcm d₁ d₂
          nlinarith only [hpos, hmul]
        have h2 : d₁ * d₂ ≤ D * D := Nat.mul_le_mul hd1_m.1.2 hd2_m.1.2
        simpa [sq] using le_trans h1 h2
      have hω_le : (omegaD n (Nat.lcm d₁ d₂) : ℝ) + 1 ≤ 2 * (D : ℝ) ^ 2 := by
        have h1 : omegaD n (Nat.lcm d₁ d₂) ≤ D ^ 2 :=
          le_trans (omegaD_le_self hlcm_sqf) hlcm_le
        have h1R : (omegaD n (Nat.lcm d₁ d₂) : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast h1
        have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by
          have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
          nlinarith only [hDR]
        linarith
      calc
        selbergLam n D d₁ * selbergLam n D d₂ * _
            ≤ |selbergLam n D d₁ * selbergLam n D d₂ *
                ((((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
                  fVal n (Nat.lcm d₁ d₂) * (n : ℝ))| := le_abs_self _
        _ = |selbergLam n D d₁| * |selbergLam n D d₂| *
              |(((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
                fVal n (Nat.lcm d₁ d₂) * (n : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * ((omegaD n (Nat.lcm d₁ d₂) : ℝ) + 1) := by
              have hprod : |selbergLam n D d₁| * |selbergLam n D d₂| ≤ 1 * 1 :=
                mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one
              exact mul_le_mul hprod hrem (abs_nonneg _) (by positivity)
        _ = (omegaD n (Nat.lcm d₁ d₂) : ℝ) + 1 := by ring
        _ ≤ 2 * (D : ℝ) ^ 2 := hω_le
    have herr_sum :
        ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
          selbergLam n D d₁ * selbergLam n D d₂ *
            ((((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
              fVal n (Nat.lcm d₁ d₂) * (n : ℝ)) ≤ 2 * (D : ℝ) ^ 4 := by
      calc
        ∑ d₁ ∈ sieveSet n D, ∑ d₂ ∈ sieveSet n D,
            selbergLam n D d₁ * selbergLam n D d₂ *
              ((((Finset.Ico 1 n).filter (fun s => Nat.lcm d₁ d₂ ∣ n ^ 2 + s ^ 2)).card : ℝ) -
                fVal n (Nat.lcm d₁ d₂) * (n : ℝ))
            ≤ ∑ _d₁ ∈ sieveSet n D, ∑ _d₂ ∈ sieveSet n D, (2 * (D : ℝ) ^ 2) :=
              Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ =>
                herr_term d₁ hd₁ d₂ hd₂
        _ = ((sieveSet n D).card : ℝ) * ((sieveSet n D).card : ℝ) * (2 * (D : ℝ) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (D : ℝ) * (D : ℝ) * (2 * (D : ℝ) ^ 2) := by
              have h0 : (0 : ℝ) ≤ ((sieveSet n D).card : ℝ) := Nat.cast_nonneg _
              have hsq : ((sieveSet n D).card : ℝ) * ((sieveSet n D).card : ℝ) ≤ (D : ℝ) * (D : ℝ) :=
                mul_le_mul hcard_le hcard_le h0 (Nat.cast_nonneg D)
              exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 2 * (D : ℝ) ^ 4 := by ring
    linarith
  exact hpt.trans (hexpand.trans_le hsplit)

/-! ## Part 3: Unboundedness of `∏_{p ≤ X, p ≡ 3 (4)} p / (p - 1)` via finite Euler products -/

/-- Integers `m ≥ 1` whose prime factors lie in `S` with every prime exponent `≤ E`. -/
def smoothSet (S : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((∏ p ∈ S, p) ^ E)).filter
    (fun m => m.primeFactors ⊆ S ∧ ∀ p ∈ S, m.factorization p ≤ E)

lemma le_prod_primes_pow {S : Finset ℕ} {E m : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hm : m ≠ 0) (hsub : m.primeFactors ⊆ S)
    (hexp : ∀ p ∈ S, m.factorization p ≤ E) :
    m ≤ (∏ p ∈ S, p) ^ E := by
  have hfac : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  rw [hfac, ← Finset.prod_pow]
  calc
    ∏ p ∈ m.primeFactors, p ^ (m.factorization p)
        ≤ ∏ p ∈ m.primeFactors, p ^ E := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hexp p (hsub hp))
    _ ≤ ∏ p ∈ S, p ^ E :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            Nat.one_le_pow E p (hS p hp).pos

/-- Finite Euler product expansion for any multiplicative function `Φ : ℕ → ℝ` over `smoothSet S E`. -/
lemma prod_geom_eq_sum_smoothSet (Φ : ℕ → ℝ) (hΦ1 : Φ 1 = 1)
    (hΦmul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Φ (a * b) = Φ a * Φ b)
    (E : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (∑ e ∈ Finset.range (E + 1), Φ (p ^ e)) = ∑ m ∈ smoothSet S E, Φ m := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have hsm : smoothSet ∅ E = {1} := by
      ext m
      simp only [smoothSet, Finset.prod_empty, one_pow, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; omega
      · rintro rfl; simp
    rw [Finset.prod_empty, hsm, Finset.sum_singleton, hΦ1]
  | @insert p s hp ih =>
    intro hS
    have hp_prime : p.Prime := hS p (mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, ih hs_prime, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun em _ => p ^ em.1 * em.2) ?_ ?_ ?_ ?_
    · rintro ⟨e, m'⟩ h
      simp only [Finset.mem_product, Finset.mem_range, smoothSet, Finset.mem_filter,
        Finset.mem_Icc] at h ⊢
      rcases h with ⟨he, ⟨hm'1, hm'le⟩, hm'sub, hm'exp⟩
      have hm'ne : m' ≠ 0 := by omega
      have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp_prime.ne_zero
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_prime.pos
      have hsub : (p ^ e * m').primeFactors ⊆ insert p s := by
        intro q hq
        rw [Nat.primeFactors_mul hpe_ne hm'ne, Finset.mem_union] at hq
        rcases hq with hq | hq
        · have hqp : q = p := by
            have hdvd : q ∣ p ^ e := Nat.dvd_of_mem_primeFactors hq
            have := (Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow hdvd
            exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp_prime).mp this
          rw [hqp]
          exact mem_insert_self p s
        · exact mem_insert_of_mem (hm'sub hq)
      have hfac_p_m' : m'.factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ m'.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hne
        exact hp (hm'sub hp_mem)
      have hexp : ∀ q ∈ insert p s, (p ^ e * m').factorization q ≤ E := by
        intro q hq
        rw [Nat.factorization_mul hpe_ne hm'ne, Finsupp.coe_add, Pi.add_apply,
          hp_prime.factorization_pow]
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · simp [hfac_p_m']; omega
        · have hqp : q ≠ p := fun h => hp (h ▸ hqs)
          simp [Finsupp.single_eq_of_ne hqp]
          exact hm'exp q hqs
      have hbound : p ^ e * m' ≤ (∏ q ∈ insert p s, q) ^ E :=
        le_prod_primes_pow hS (mul_ne_zero hpe_ne hm'ne) hsub hexp
      exact ⟨⟨by nlinarith, hbound⟩, hsub, hexp⟩
    · rintro ⟨e₁, m₁⟩ h₁ ⟨e₂, m₂⟩ h₂ hEq
      simp only [Finset.mem_product, smoothSet, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      have hm1_ne : m₁ ≠ 0 := by omega
      have hm2_ne : m₂ ≠ 0 := by omega
      have hfac1 : m₁.factorization p = 0 := by
        by_contra hne
        exact hp (h₁.2.2.1 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne))
      have hfac2 : m₂.factorization p = 0 := by
        by_contra hne
        exact hp (h₂.2.2.1 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne))
      have he : e₁ = e₂ := by
        have h := congrArg (fun x => x.factorization p) hEq
        simp only [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) hm1_ne,
          Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) hm2_ne,
          Finsupp.coe_add, Pi.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same,
          hfac1, hfac2, add_zero] at h
        exact h
      subst he
      have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_prime.pos) hEq
      exact Prod.ext rfl hm
    · intro m hm
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, _⟩, hmsub, hmexp⟩
      have hm_ne : m ≠ 0 := by omega
      let e := m.factorization p
      have he_le : e ≤ E := hmexp p (mem_insert_self p s)
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ e
      have hmul_eq : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'_ne : m' ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul_eq; omega
      have hfac_m'_p : m'.factorization p = 0 := by
        have h := congrArg (fun x => x.factorization p) hmul_eq
        rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hm'_ne, Finsupp.coe_add,
          Pi.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same] at h
        omega
      have hm'_sub : m'.primeFactors ⊆ s := by
        intro q hq
        have hqm : q ∈ m.primeFactors :=
          Nat.primeFactors_mono ⟨p ^ e, by rw [mul_comm, hmul_eq]⟩ hm_ne hq
        rcases Finset.mem_insert.mp (hmsub hqm) with rfl | hqs
        · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
          exact absurd hfac_m'_p hq
        · exact hqs
      have hm'_exp : ∀ q ∈ s, m'.factorization q ≤ E := by
        intro q hqs
        have hle : m'.factorization q ≤ m.factorization q := by
          have h := congrArg (fun x => x.factorization q) hmul_eq
          rw [Nat.factorization_mul (pow_ne_zero e hp_prime.ne_zero) hm'_ne, Finsupp.coe_add,
            Pi.add_apply] at h
          omega
        exact le_trans hle (hmexp q (mem_insert_of_mem hqs))
      refine ⟨(e, m'), ?_, hmul_eq⟩
      simp only [Finset.mem_product, Finset.mem_range, smoothSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, ⟨Nat.pos_of_ne_zero hm'_ne, le_prod_primes_pow hs_prime hm'_ne hm'_sub hm'_exp⟩,
        hm'_sub, hm'_exp⟩
    · rintro ⟨e, m'⟩ h
      simp only [Finset.mem_product, smoothSet, Finset.mem_filter, Finset.mem_Icc] at h
      have hcop : Nat.Coprime (p ^ e) m' := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd
        have hp_mem : p ∈ m'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
        exact hp (h.2.2.1 hp_mem)
      exact (hΦmul (p ^ e) m' (Nat.pow_pos hp_prime.pos) (by omega) hcop).symm

/-- Non-principal character mod 4 on integers. -/
def chi4 (m : ℕ) : ℝ :=
  if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have hmod : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  rw [hmod]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

lemma chi4_one : chi4 1 = 1 := by simp [chi4]

lemma rpow_sub_rpow_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    (m : ℝ) ^ (-t) - ((m + 1 : ℕ) : ℝ) ^ (-t) ≤ t * (m : ℝ) ^ (-(1 + t)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hy_pos : (0 : ℝ) < (1 + 1 / (m : ℝ)) ^ (-t) := Real.rpow_pos_of_pos hx_pos (-t)
  have h1 : Real.log ((1 + 1 / (m : ℝ)) ^ (-t)) ≤ (1 + 1 / (m : ℝ)) ^ (-t) - 1 :=
    Real.log_le_sub_one_of_pos hy_pos
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos hx_pos
    linarith
  have h3 : 1 - (1 + 1 / (m : ℝ)) ^ (-t) ≤ t * (1 / (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
    linarith
  have hmp : (0 : ℝ) < (m : ℝ) ^ (-t) := Real.rpow_pos_of_pos hm_pos (-t)
  have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hmp)
  have hbase : (m : ℝ) * (1 + 1 / (m : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  have hpow1 : (m : ℝ) ^ (-t) * (1 + 1 / (m : ℝ)) ^ (-t) = ((m + 1 : ℕ) : ℝ) ^ (-t) := by
    rw [← Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hx_pos), hbase]
  have hpow2 : (m : ℝ) ^ (-t) * (1 / (m : ℝ)) = (m : ℝ) ^ (-(1 + t)) := by
    have hinv : (1 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1 : ℝ) := by
      rw [one_div, Real.rpow_neg_one]
    rw [hinv, ← Real.rpow_add hm_pos]
    ring_nf
  calc
    (m : ℝ) ^ (-t) - ((m + 1 : ℕ) : ℝ) ^ (-t)
        = (m : ℝ) ^ (-t) * (1 - (1 + 1 / (m : ℝ)) ^ (-t)) := by rw [mul_sub, mul_one, hpow1]
    _ ≤ (m : ℝ) ^ (-t) * (t * (1 / (m : ℝ))) := hmul
    _ = t * ((m : ℝ) ^ (-t) * (1 / (m : ℝ))) := by ring
    _ = t * (m : ℝ) ^ (-(1 + t)) := by rw [hpow2]

lemma sum_Icc_rpow_ge (M : ℕ) {t : ℝ} (ht : 0 < t) :
    1 - ((M + 1 : ℕ) : ℝ) ^ (-t) ≤ t * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(1 + t)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add]
    have hstep := rpow_sub_rpow_le (m := M + 1) (by omega) ht
    linarith

lemma rpow_le_sub_rpow {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    t * (m : ℝ) ^ (-(1 + t)) ≤ ((m - 1 : ℕ) : ℝ) ^ (-t) - (m : ℝ) ^ (-t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hx_eq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]; field_simp
  have hx_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by rw [← hx_eq]; exact div_pos hm1_pos hm_pos
  have h1 : Real.log (1 - 1 / (m : ℝ)) ≤ -(1 / (m : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hx_pos
    linarith
  have h2 : t * (1 / (m : ℝ)) ≤ -t * Real.log (1 - 1 / (m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
    linarith
  have h3 : -t * Real.log (1 - 1 / (m : ℝ)) ≤ Real.exp (-t * Real.log (1 - 1 / (m : ℝ))) - 1 := by
    have := Real.add_one_le_exp (-t * Real.log (1 - 1 / (m : ℝ)))
    linarith
  have hexp_eq : Real.exp (-t * Real.log (1 - 1 / (m : ℝ))) = (1 - 1 / (m : ℝ)) ^ (-t) := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have h4 : t * (1 / (m : ℝ)) ≤ (1 - 1 / (m : ℝ)) ^ (-t) - 1 := by linarith
  have hmp : (0 : ℝ) < (m : ℝ) ^ (-t) := Real.rpow_pos_of_pos hm_pos (-t)
  have hmul := mul_le_mul_of_nonneg_left h4 (le_of_lt hmp)
  have hbase : (m : ℝ) * (1 - 1 / (m : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
    rw [← hx_eq]; field_simp
  have hpow1 : (m : ℝ) ^ (-t) * (1 - 1 / (m : ℝ)) ^ (-t) = ((m - 1 : ℕ) : ℝ) ^ (-t) := by
    rw [← Real.mul_rpow (le_of_lt hm_pos) (le_of_lt hx_pos), hbase]
  have hpow2 : (m : ℝ) ^ (-t) * (1 / (m : ℝ)) = (m : ℝ) ^ (-(1 + t)) := by
    have hinv : (1 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1 : ℝ) := by
      rw [one_div, Real.rpow_neg_one]
    rw [hinv, ← Real.rpow_add hm_pos]
    ring_nf
  calc
    t * (m : ℝ) ^ (-(1 + t)) = (m : ℝ) ^ (-t) * (t * (1 / (m : ℝ))) := by rw [← hpow2]; ring
    _ ≤ (m : ℝ) ^ (-t) * ((1 - 1 / (m : ℝ)) ^ (-t) - 1) := hmul
    _ = ((m - 1 : ℕ) : ℝ) ^ (-t) - (m : ℝ) ^ (-t) := by rw [mul_sub, mul_one, hpow1]

lemma sum_Icc_rpow_tail_le {N : ℕ} (hN : 1 ≤ N) (L : ℕ) {t : ℝ} (ht : 0 < t) :
    t * ∑ m ∈ Finset.Icc (N + 1) (N + L), (m : ℝ) ^ (-(1 + t)) ≤
      (N : ℝ) ^ (-t) - ((N + L : ℕ) : ℝ) ^ (-t) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : Finset.Icc (N + 1) (N + (L + 1)) =
        insert (N + L + 1) (Finset.Icc (N + 1) (N + L)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + L + 1 ∉ Finset.Icc (N + 1) (N + L) := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add]
    have hstep := rpow_le_sub_rpow (m := N + L + 1) (by omega) ht
    have hsub : N + L + 1 - 1 = N + L := by omega
    rw [hsub] at hstep
    have hadd : N + (L + 1) = N + L + 1 := by omega
    rw [hadd]
    linarith

lemma rpow_neg_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (le_of_lt ha), Real.rpow_neg (le_of_lt (lt_of_lt_of_le ha hab))]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow (le_of_lt ha) hab hs)

lemma sum_odd_chi4_rpow_le_one (Q : ℕ) (hQ : 1 ≤ Q) {s : ℝ} (hs : 0 ≤ s) :
    ∑ m ∈ (Finset.Icc 1 (4 * Q)).filter Odd, chi4 m * (m : ℝ) ^ (-s) ≤ 1 := by
  -- Express as `∑ k ∈ range Q, ((4*k + 1)^(-s) - (4*k + 3)^(-s))`
  have hrew :
      ∑ m ∈ (Finset.Icc 1 (4 * Q)).filter Odd, chi4 m * (m : ℝ) ^ (-s) =
      ∑ k ∈ Finset.range Q, (((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s)) := by
    induction Q with
    | zero => omega
    | succ Q ih =>
      by_cases hQ0 : Q = 0
      · subst hQ0
        have hset : (Finset.Icc 1 4).filter Odd = {1, 3} := by decide
        rw [hset, Finset.sum_pair (by decide), Finset.range_one, Finset.sum_singleton]
        simp [chi4]
        ring
      · have hsplit : (Finset.Icc 1 (4 * (Q + 1))).filter Odd =
            (Finset.Icc 1 (4 * Q)).filter Odd ∪ {4 * Q + 1, 4 * Q + 3} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Nat.odd_iff]
          omega
        have hdisj : Disjoint ((Finset.Icc 1 (4 * Q)).filter Odd) {4 * Q + 1, 4 * Q + 3} := by
          rw [Finset.disjoint_right]
          intro m hm hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
          omega
        rw [hsplit, Finset.sum_union hdisj, ih (by omega), Finset.sum_range_succ,
          Finset.sum_pair (by omega)]
        have hc1 : chi4 (4 * Q + 1) = 1 := by unfold chi4; rw [if_pos (by omega)]
        have hc3 : chi4 (4 * Q + 3) = -1 := by
          unfold chi4; rw [if_neg (by omega), if_pos (by omega)]
        rw [hc1, hc3]
        ring
  rw [hrew]
  -- Telescoping pairing: `1 - ∑_{k=0}^{Q-2} ((4k+3)^(-s) - (4k+5)^(-s)) - (4Q-1)^(-s) ≤ 1`
  have hQ_pos : 0 < Q := by omega
  have hbound : ∀ R : ℕ, 1 ≤ R →
      ∑ k ∈ Finset.range R, (((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s)) ≤
        1 - ((4 * R - 1 : ℕ) : ℝ) ^ (-s) := by
    intro R
    induction R with
    | zero => intro h; omega
    | succ R ih =>
      intro _
      by_cases hR0 : R = 0
      · subst hR0
        simp
      · rw [Finset.sum_range_succ]
        have hih := ih (by omega)
        have h4R1 : 4 * R - 1 ≤ 4 * R + 1 := by omega
        have hmono : ((4 * R + 1 : ℕ) : ℝ) ^ (-s) ≤ ((4 * R - 1 : ℕ) : ℝ) ^ (-s) :=
          rpow_neg_antitone (by exact_mod_cast (show 0 < 4 * R - 1 by omega))
            (by exact_mod_cast h4R1) hs
        have heq : 4 * (R + 1) - 1 = 4 * R + 3 := by omega
        rw [heq]
        linarith
  have h1 := hbound Q hQ
  have hnonneg : (0 : ℝ) ≤ ((4 * Q - 1 : ℕ) : ℝ) ^ (-s) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  linarith

lemma sum_odd_rpow_ge_half_sum (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 (2 * M), (m : ℝ) ^ (-s) ≤
      ∑ m ∈ (Finset.Icc 1 (2 * M)).filter Odd, (m : ℝ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit1 : Finset.Icc 1 (2 * (M + 1)) =
        Finset.Icc 1 (2 * M) ∪ {2 * M + 1, 2 * M + 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj1 : Disjoint (Finset.Icc 1 (2 * M)) {2 * M + 1, 2 * M + 2} := by
      rw [Finset.disjoint_right]
      intro k hk hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_Icc] at hm
      omega
    have hsplit2 : (Finset.Icc 1 (2 * (M + 1))).filter Odd =
        insert (2 * M + 1) ((Finset.Icc 1 (2 * M)).filter Odd) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Nat.odd_iff]
      omega
    have hnot2 : 2 * M + 1 ∉ (Finset.Icc 1 (2 * M)).filter Odd := by simp
    rw [hsplit2, Finset.sum_insert hnot2, hsplit1, Finset.sum_union hdisj1,
      Finset.sum_pair (by omega)]
    have hmono : ((2 * M + 2 : ℕ) : ℝ) ^ (-s) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ (-s) :=
      rpow_neg_antitone (by exact_mod_cast (show 0 < 2 * M + 1 by omega))
        (by exact_mod_cast (show 2 * M + 1 ≤ 2 * M + 2 by omega)) hs
    linarith

/-- Primes `p ≤ X` with `p ≡ 3 (mod 4)`. -/
def primes3Mod4 (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 4 = 3)

lemma exists_prod_primes3Mod4_gt (B : ℝ) :
    ∃ X : ℕ, B < ∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  by_contra hcontra
  push Not at hcontra
  let K : ℝ := max B 1
  have hK1 : 1 ≤ K := le_max_right B 1
  have hK_bound : ∀ X : ℕ, ∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1) ≤ K :=
    fun X => le_trans (hcontra X) (le_max_left B 1)
  let t : ℝ := 1 / (10 * K ^ 2)
  have ht_pos : 0 < t := by positivity
  let s : ℝ := 1 + t
  have hs_pos : 0 < s := by positivity
  -- Pick `Q ≥ 1` so `(4 * Q)^t ≥ 10 * K^2 = 1 / t`
  let Q : ℕ := Nat.ceil ((10 * K ^ 2) ^ (1 / t)) + 1
  have hQ1 : 1 ≤ Q := by omega
  let N : ℕ := 4 * Q
  have hN_ge : (10 * K ^ 2) ^ (1 / t) ≤ (N : ℝ) := by
    have h1 : (10 * K ^ 2) ^ (1 / t) ≤ (Nat.ceil ((10 * K ^ 2) ^ (1 / t)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((10 * K ^ 2) ^ (1 / t)) : ℝ) ≤ (N : ℝ) := by
      have : Nat.ceil ((10 * K ^ 2) ^ (1 / t)) ≤ N := by dsimp [N, Q]; omega
      exact_mod_cast this
    exact le_trans h1 h2
  have hNt_ge : 10 * K ^ 2 ≤ (N : ℝ) ^ t := by
    have hbase_pos : (0 : ℝ) < 10 * K ^ 2 := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hbase_pos) _) hN_ge (le_of_lt ht_pos)
    rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt ht_pos),
      Real.rpow_one] at h
    exact h
  have hN_neg_t : (N : ℝ) ^ (-t) ≤ t := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
    rw [Real.rpow_neg (le_of_lt hNpos)]
    change ((N : ℝ) ^ t)⁻¹ ≤ 1 / (10 * K ^ 2)
    rw [one_div]
    exact inv_anti₀ (by positivity) hNt_ge
  let E : ℕ := 2 * N + 1
  let P_odd : Finset ℕ := (Finset.Icc 3 N).filter Nat.Prime
  have hP_odd_prime : ∀ p ∈ P_odd, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_odd_ge3 : ∀ p ∈ P_odd, 3 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  -- Compare finite geometric products `∏ A(p)` vs `∏ B(p)`
  let A : ℕ → ℝ := fun p => ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (-s)) ^ e
  let Bfn : ℕ → ℝ := fun p => ∑ e ∈ Finset.range (E + 1), (chi4 p * (p : ℝ) ^ (-s)) ^ e
  have hB_pos : ∀ p ∈ P_odd, 0 < Bfn p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_odd_ge3 p hp
    have hps_lt : (p : ℝ) ^ (-s) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
      rw [Real.rpow_neg (by linarith)]
      have hgt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp1 hs_pos
      exact inv_lt_one_of_one_lt₀ hgt
    have hps_pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
    have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
      have hpr := hP_odd_prime p hp
      have hp2 : p ≠ 2 := by have := hP_odd_ge3 p hp; omega
      rcases hpr.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · omega
    have hchi_sq : (chi4 p) ^ 2 = 1 := by
      rcases hodd with h | h <;> simp [chi4, h]
    have hden_pos : 0 < 1 - chi4 p * (p : ℝ) ^ (-s) := by
      rcases hodd with h | h
      · have : chi4 p = 1 := by simp [chi4, h]
        rw [this, one_mul]; linarith
      · have : chi4 p = -1 := by simp [chi4, h]
        rw [this]; linarith
    have hgeom : Bfn p * (1 - chi4 p * (p : ℝ) ^ (-s)) = 1 - (chi4 p * (p : ℝ) ^ (-s)) ^ (E + 1) := by
      dsimp [Bfn]
      have := geom_sum_mul (chi4 p * (p : ℝ) ^ (-s)) (E + 1)
      linarith
    have heven : (chi4 p) ^ (E + 1) = 1 := by
      have : E + 1 = 2 * (N + 1) := by dsimp [E]; ring
      rw [this, pow_mul, hchi_sq, one_pow]
    have hnum_pos : 0 < 1 - (chi4 p * (p : ℝ) ^ (-s)) ^ (E + 1) := by
      rw [mul_pow, heven, one_mul]
      have hlt : ((p : ℝ) ^ (-s)) ^ (E + 1) < 1 := pow_lt_one₀ (le_of_lt hps_pos) hps_lt (by omega)
      linarith
    exact pos_of_mul_pos_left (hgeom.symm ▸ hnum_pos) (le_of_lt hden_pos)
  have hfactor_le : ∀ p ∈ P_odd,
      A p ≤ Bfn p * (if p % 4 = 3 then ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 else 1) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_odd_ge3 p hp
    have hps_pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
    have hps_le : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
      rw [Real.rpow_neg (by linarith), one_div]
      refine inv_anti₀ (by linarith) ?_
      calc
        (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hodd : p % 4 = 1 ∨ p % 4 = 3 := by
      have hpr := hP_odd_prime p hp
      have hp2 : p ≠ 2 := by have := hP_odd_ge3 p hp; omega
      rcases hpr.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · omega
    rcases hodd with hp1 | hp3_mod
    · rw [if_neg (by omega), mul_one]
      have hc : chi4 p = 1 := by simp [chi4, hp1]
      have hEq : A p = Bfn p := by dsimp [A, Bfn]; simp [hc]
      exact le_of_eq hEq
    · rw [if_pos hp3_mod]
      have hc : chi4 p = -1 := by unfold chi4; rw [if_neg (by omega), if_pos hp3_mod]
      have hgeomA : A p * (1 - (p : ℝ) ^ (-s)) = 1 - ((p : ℝ) ^ (-s)) ^ (E + 1) := by
        dsimp [A]; have := geom_sum_mul ((p : ℝ) ^ (-s)) (E + 1); linarith
      have hgeomB : Bfn p * (1 + (p : ℝ) ^ (-s)) = 1 - ((p : ℝ) ^ (-s)) ^ (E + 1) := by
        dsimp [Bfn]
        have hgs := geom_sum_mul (chi4 p * (p : ℝ) ^ (-s)) (E + 1)
        have heven : (chi4 p * (p : ℝ) ^ (-s)) ^ (E + 1) = ((p : ℝ) ^ (-s)) ^ (E + 1) := by
          rw [mul_pow, hc]
          have hE : E + 1 = 2 * (N + 1) := by dsimp [E]; ring
          rw [hE, pow_mul]; norm_num
        rw [heven, hc] at hgs
        rw [hc]
        linarith
      have hdenA : 0 < 1 - (p : ℝ) ^ (-s) := by
        have : 1 / (p : ℝ) ≤ 1 / 3 := by
          rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hp3
        linarith
      have hratio : A p = Bfn p * ((1 + (p : ℝ) ^ (-s)) / (1 - (p : ℝ) ^ (-s))) := by
        field_simp [ne_of_gt hdenA]
        linarith
      rw [hratio]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hB_pos p hp))
      have hrat_le : (1 + (p : ℝ) ^ (-s)) / (1 - (p : ℝ) ^ (-s)) ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        rw [div_le_div_iff₀ hdenA (by linarith)]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hmul : (p : ℝ) * (p : ℝ) ^ (-s) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left hps_le (le_of_lt hp_pos)
          have h2 : (p : ℝ) * (1 / (p : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
          linarith
        nlinarith only [hmul]
      have hsq_le : ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]
        nlinarith only [hp3]
      exact le_trans hrat_le hsq_le
  have hprod_le : ∏ p ∈ P_odd, A p ≤ (∏ p ∈ P_odd, Bfn p) * K ^ 2 := by
    have h1 : ∏ p ∈ P_odd, A p ≤
        ∏ p ∈ P_odd, (Bfn p * (if p % 4 = 3 then ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 else 1)) := by
      refine Finset.prod_le_prod (fun p _ => ?_) hfactor_le
      exact Finset.sum_nonneg fun e _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) e
    rw [Finset.prod_mul_distrib] at h1
    have hfilt3 : P_odd.filter (fun p => p % 4 = 3) = primes3Mod4 N := by
      ext p
      simp only [P_odd, primes3Mod4, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h3, hN⟩, hp⟩, hmod⟩; exact ⟨⟨by omega, hN⟩, hp, hmod⟩
      · rintro ⟨⟨_, hN⟩, hp, hmod⟩
        have hp2 : p ≠ 2 := by omega
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        exact ⟨⟨⟨hp3, hN⟩, hp⟩, hmod⟩
    have h3prod :
        ∏ p ∈ P_odd, (if p % 4 = 3 then ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 else 1) ≤ K ^ 2 := by
      rw [← Finset.prod_filter, hfilt3, Finset.prod_pow]
      have hnn : 0 ≤ ∏ p ∈ primes3Mod4 N, (p : ℝ) / ((p : ℝ) - 1) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2.1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        exact div_nonneg (by linarith) (by linarith)
      exact pow_le_pow_left₀ hnn (hK_bound N) 2
    have hBprod_nn : 0 ≤ ∏ p ∈ P_odd, Bfn p :=
      Finset.prod_nonneg fun p hp => le_of_lt (hB_pos p hp)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3prod hBprod_nn)
  -- Expand both products over `smoothSet P_odd E`
  have hA_expand : ∏ p ∈ P_odd, A p = ∑ m ∈ smoothSet P_odd E, (m : ℝ) ^ (-s) := by
    have h := prod_geom_eq_sum_smoothSet (fun m => (m : ℝ) ^ (-s))
      (by simp)
      (fun a b _ _ _ => by push_cast; exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b))
      E P_odd hP_odd_prime
    rw [← h]
    refine Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun e _ => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_odd_prime p hp).pos
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (le_of_lt hp_pos),
      ← Real.rpow_natCast ((p : ℝ) ^ (-s)) e, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
  have hB_expand : ∏ p ∈ P_odd, Bfn p = ∑ m ∈ smoothSet P_odd E, chi4 m * (m : ℝ) ^ (-s) := by
    have h := prod_geom_eq_sum_smoothSet (fun m => chi4 m * (m : ℝ) ^ (-s))
      (by simp [chi4_one])
      (fun a b _ _ _ => by
        rw [chi4_mul]
        push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        ring)
      E P_odd hP_odd_prime
    rw [← h]
    refine Finset.prod_congr rfl fun p hp => Finset.sum_congr rfl fun e _ => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_odd_prime p hp).pos
    have hchi_pow : ∀ k : ℕ, chi4 (p ^ k) = (chi4 p) ^ k := by
      intro k
      induction k with
      | zero => simp [chi4_one]
      | succ k ih => rw [pow_succ, chi4_mul, ih, pow_succ]
    rw [hchi_pow e, mul_pow]
    congr 1
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (le_of_lt hp_pos),
      ← Real.rpow_natCast ((p : ℝ) ^ (-s)) e, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
  -- Every odd `m ∈ Icc 1 N` is in `smoothSet P_odd E`, and conversely every `m ∈ smoothSet P_odd E` is odd
  have hsm_odd : ∀ m ∈ smoothSet P_odd E, Odd m := by
    intro m hm
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Nat.odd_iff]
    by_contra hnot
    have h2dvd : 2 ∣ m := by omega
    have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
    have h2in := hm.2.1 h2mem
    have h2ge3 := hP_odd_ge3 2 h2in
    omega
  have hle_eq : (smoothSet P_odd E).filter (· ≤ N) = (Finset.Icc 1 N).filter Odd := by
    ext m
    simp only [Finset.mem_filter, smoothSet, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hm1, _⟩, hsub, hexp⟩, hmN⟩
      refine ⟨⟨hm1, hmN⟩, hsm_odd m ?_⟩
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm1, le_prod_primes_pow hP_odd_prime (by omega) hsub hexp⟩, hsub, hexp⟩
    · rintro ⟨⟨hm1, hmN⟩, hodd⟩
      have hm_ne : m ≠ 0 := by omega
      have hsub : m.primeFactors ⊆ P_odd := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hmN
        have hp2 : p ≠ 2 := by
          rintro rfl
          rcases hodd with ⟨k, rfl⟩
          omega
        have hp3 : 3 ≤ p := by have := hpr.two_le; omega
        simp only [P_odd, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp3, hp_le⟩, hpr⟩
      have hexp : ∀ p ∈ P_odd, m.factorization p ≤ E := by
        intro p hp
        have hpr := hP_odd_prime p hp
        have hpow : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
        have h2pow : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
        have h2le : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
          Nat.pow_le_pow_left hpr.two_le _
        have : m.factorization p < N := by omega
        dsimp [E]
        omega
      exact ⟨⟨⟨hm1, le_prod_primes_pow hP_odd_prime hm_ne hsub hexp⟩, hsub, hexp⟩, hmN⟩
  -- Lower bound on `∏ A(p)`
  have hA_lo : 4.5 * K ^ 2 ≤ ∏ p ∈ P_odd, A p := by
    rw [hA_expand]
    have hsub_sum :
        ∑ m ∈ (Finset.Icc 1 N).filter Odd, (m : ℝ) ^ (-s) ≤
          ∑ m ∈ smoothSet P_odd E, (m : ℝ) ^ (-s) := by
      rw [← hle_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hodd_lo : (1 : ℝ) / 2 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) ≤
        ∑ m ∈ (Finset.Icc 1 N).filter Odd, (m : ℝ) ^ (-s) := by
      have hN2 : N = 2 * (2 * Q) := by dsimp [N]; ring
      rw [hN2]
      exact sum_odd_rpow_ge_half_sum (2 * Q) (le_of_lt hs_pos)
    have hsum_lo := sum_Icc_rpow_ge N ht_pos
    have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-t) ≤ 1 / 10 := by
      have h1 : ((N + 1 : ℕ) : ℝ) ^ (-t) ≤ (N : ℝ) ^ (-t) :=
        rpow_neg_antitone (by exact_mod_cast (show 0 < N by dsimp [N]; omega))
          (by exact_mod_cast (show N ≤ N + 1 by omega)) (le_of_lt ht_pos)
      have ht_le : t ≤ 1 / 10 := by
        dsimp [t]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hK1]
      exact le_trans h1 (le_trans hN_neg_t ht_le)
    have hsum_ge : 9 * K ^ 2 ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by
      have h9 : (9 : ℝ) / 10 ≤ t * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by
        change (9 : ℝ) / 10 ≤ t * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 + t))
        linarith
      have hmul := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 10 * K ^ 2 by positivity)
      have hcancel : 10 * K ^ 2 * t = 1 := by dsimp [t]; field_simp
      have hrhs : 10 * K ^ 2 * (t * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s)) =
          ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by
        calc
          10 * K ^ 2 * (t * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s))
              = (10 * K ^ 2 * t) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by ring
          _ = 1 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := by rw [hcancel]
          _ = ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-s) := one_mul _
      linarith
    linarith
  -- Upper bound on `∏ B(p)`
  have hB_hi : ∏ p ∈ P_odd, Bfn p ≤ 2 := by
    rw [hB_expand]
    have hsplit_sum :
        ∑ m ∈ smoothSet P_odd E, chi4 m * (m : ℝ) ^ (-s) =
        ∑ m ∈ (smoothSet P_odd E).filter (· ≤ N), chi4 m * (m : ℝ) ^ (-s) +
        ∑ m ∈ (smoothSet P_odd E).filter (fun m => ¬ m ≤ N), chi4 m * (m : ℝ) ^ (-s) :=
      (Finset.sum_filter_add_sum_filter_not (smoothSet P_odd E) (· ≤ N) _).symm
    rw [hsplit_sum, hle_eq]
    have hhead : ∑ m ∈ (Finset.Icc 1 N).filter Odd, chi4 m * (m : ℝ) ^ (-s) ≤ 1 :=
      sum_odd_chi4_rpow_le_one Q hQ1 (le_of_lt hs_pos)
    let R := (∏ p ∈ P_odd, p) ^ E
    have htail :
        ∑ m ∈ (smoothSet P_odd E).filter (fun m => ¬ m ≤ N), chi4 m * (m : ℝ) ^ (-s) ≤ 1 := by
      have h1 :
          ∑ m ∈ (smoothSet P_odd E).filter (fun m => ¬ m ≤ N), chi4 m * (m : ℝ) ^ (-s) ≤
          ∑ m ∈ (smoothSet P_odd E).filter (fun m => ¬ m ≤ N), (m : ℝ) ^ (-s) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hchi_le : chi4 m ≤ 1 := by unfold chi4; split_ifs <;> norm_num
        have hrpow_nn : 0 ≤ (m : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        simpa using mul_le_mul_of_nonneg_right hchi_le hrpow_nn
      have hsub_R : (smoothSet P_odd E).filter (fun m => ¬ m ≤ N) ⊆ Finset.Icc (N + 1) (N + R) := by
        intro m hm
        simp only [Finset.mem_filter, smoothSet, Finset.mem_Icc] at hm ⊢
        omega
      have h2 :
          ∑ m ∈ (smoothSet P_odd E).filter (fun m => ¬ m ≤ N), (m : ℝ) ^ (-s) ≤
          ∑ m ∈ Finset.Icc (N + 1) (N + R), (m : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_R fun m _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg m) _
      have h3 := sum_Icc_rpow_tail_le (N := N) (by dsimp [N]; omega) R ht_pos
      have hnn : (0 : ℝ) ≤ ((N + R : ℕ) : ℝ) ^ (-t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h4 : t * ∑ m ∈ Finset.Icc (N + 1) (N + R), (m : ℝ) ^ (-s) ≤ t * 1 := by
        change t * ∑ m ∈ Finset.Icc (N + 1) (N + R), (m : ℝ) ^ (-(1 + t)) ≤ t * 1
        linarith
      have h5 : ∑ m ∈ Finset.Icc (N + 1) (N + R), (m : ℝ) ^ (-s) ≤ 1 :=
        le_of_mul_le_mul_left h4 ht_pos
      exact le_trans h1 (le_trans h2 h5)
    linarith
  -- Contradiction: `4.5 * K^2 ≤ 2 * K^2`
  have hfinal : 4.5 * K ^ 2 ≤ 2 * K ^ 2 := by
    have hK2_nn : 0 ≤ K ^ 2 := sq_nonneg K
    calc
      4.5 * K ^ 2 ≤ ∏ p ∈ P_odd, A p := hA_lo
      _ ≤ (∏ p ∈ P_odd, Bfn p) * K ^ 2 := hprod_le
      _ ≤ 2 * K ^ 2 := mul_le_mul_of_nonneg_right hB_hi hK2_nn
  have hK2_pos : 0 < K ^ 2 := by positivity
  linarith

/-! ## Part 4: Lattice-point lower bound on `F_2(Y)` and main theorem -/

/-- Squarefree numbers `1 ≤ b ≤ Y` all of whose prime factors are `≡ 1 (mod 4)`. -/
def q1Set (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun b => Squarefree b ∧ ∀ p ∈ b.primeFactors, p % 4 = 1)

noncomputable def f2Sum (Y : ℕ) : ℝ :=
  ∑ b ∈ q1Set Y, ∏ p ∈ b.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

/-- Number of solutions `x ∈ {0, ..., m - 1}` to `m ∣ x^2 + 1`. -/
def negOneSqCount (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun x => m ∣ x ^ 2 + 1)).card

lemma negOneSqCount_eq_zmod_card {m : ℕ} [NeZero m] :
    negOneSqCount m =
      ((Finset.univ : Finset (ZMod m)).filter (fun x => x ^ 2 = -1)).card := by
  classical
  unfold negOneSqCount
  refine Finset.card_bij (fun x _ => (x : ZMod m)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h0 : ((x ^ 2 + 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ m).mpr hx.2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h1
    exact h1
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hz]
    ring

lemma negOneSqCount_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    negOneSqCount (p ^ k) ≤ 2 := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [negOneSqCount_eq_zmod_card]
  let S := (Finset.univ : Finset (ZMod (p ^ k))).filter (fun x => x ^ 2 = -1)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x, hx⟩
    have hx2 : x ^ 2 = -1 := (Finset.mem_filter.mp hx).2
    have hsub : S ⊆ ({x, -x} : Finset (ZMod (p ^ k))) := by
      intro y hy
      have hy2 : y ^ 2 = -1 := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hdiff0 : (y - x) * (y + x) = 0 := by
        calc
          (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
          _ = -1 - -1 := by rw [hy2, hx2]
          _ = 0 := sub_self (-1)
      let a : ℤ := x.val
      let b : ℤ := y.val
      have hcast_x : (a : ZMod (p ^ k)) = x := by simp [a]
      have hcast_y : (b : ZMod (p ^ k)) = y := by simp [b]
      have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣ (b - a) * (b + a) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hcast_x, hcast_y]
        exact hdiff0
      have hp_dvd_a2 : (p : ℤ) ∣ a ^ 2 + 1 := by
        have h1 : ((p ^ k : ℕ) : ℤ) ∣ a ^ 2 + 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hcast_x, hx2]
          ring
        have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
          exact_mod_cast (dvd_pow_self p (by omega : k ≠ 0))
        exact dvd_trans hp_dvd_pk h1
      have hnot_both : ¬ ((p : ℤ) ∣ b - a ∧ (p : ℤ) ∣ b + a) := by
        rintro ⟨h1, h2⟩
        have h2a : (p : ℤ) ∣ 2 * a := by
          have : (b + a) - (b - a) = 2 * a := by ring
          rw [← this]
          exact dvd_sub h2 h1
        have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hpa : (p : ℤ) ∣ a := by
          rcases hp_prime_int.dvd_or_dvd h2a with h2p | ha
          · have h2nat : p ∣ 2 := by exact_mod_cast h2p
            exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2nat) hp2
          · exact ha
        have hpa2 : (p : ℤ) ∣ a ^ 2 := dvd_pow hpa (by decide)
        have hp1 : (p : ℤ) ∣ 1 := by
          have : (a ^ 2 + 1) - a ^ 2 = 1 := by ring
          rw [← this]
          exact dvd_sub hp_dvd_a2 hpa2
        have hp1_nat : p ∣ 1 := by exact_mod_cast hp1
        exact hp.not_dvd_one hp1_nat
      have hcop_or : IsCoprime ((p ^ k : ℕ) : ℤ) (b - a) ∨ IsCoprime ((p ^ k : ℕ) : ℤ) (b + a) := by
        by_cases h1 : (p : ℤ) ∣ b - a
        · right
          have h2 : ¬ (p : ℤ) ∣ b + a := fun h => hnot_both ⟨h1, h⟩
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hcop_p : IsCoprime (p : ℤ) (b + a) :=
            (hp_int.irreducible.coprime_iff_not_dvd).mpr h2
          simpa using hcop_p.pow_left (m := k)
        · left
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hcop_p : IsCoprime (p : ℤ) (b - a) :=
            (hp_int.irreducible.coprime_iff_not_dvd).mpr h1
          simpa using hcop_p.pow_left (m := k)
      rcases hcop_or with hcop1 | hcop2
      · right
        have hdvd : ((p ^ k : ℕ) : ℤ) ∣ b + a := hcop1.dvd_of_dvd_mul_left hdvd_prod
        have h0 : ((b + a : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        rw [hcast_x, hcast_y] at h0
        exact eq_neg_of_add_eq_zero_left h0
      · left
        have hdvd : ((p ^ k : ℕ) : ℤ) ∣ b - a := hcop2.dvd_of_dvd_mul_right hdvd_prod
        have h0 : ((b - a : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        rw [hcast_x, hcast_y] at h0
        exact sub_eq_zero.mp h0
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma negOneSqCount_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    negOneSqCount (a * b) = negOneSqCount a * negOneSqCount b := by
  classical
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [negOneSqCount_eq_zmod_card, negOneSqCount_eq_zmod_card, negOneSqCount_eq_zmod_card]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    have hmap : e (x ^ 2) = e (-1) := congrArg e hx
    rw [map_pow, map_neg, map_one] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · rintro ⟨x₁, x₂⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨e.symm (x₁, x₂), ?_, e.apply_symm_apply _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, map_neg, map_one, e.apply_symm_apply]
    exact Prod.ext h.1 h.2

lemma negOneSqCount_le_two_pow_of_odd {m : ℕ} (hm : Odd m) :
    negOneSqCount m ≤ 2 ^ m.primeFactors.card := by
  classical
  have hm_ne : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      ∀ f : ℕ → ℕ, (∀ p ∈ S, 1 ≤ f p) →
      negOneSqCount (∏ p ∈ S, p ^ f p) ≤ 2 ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ f _
      simp [negOneSqCount]
    | @insert p s hp ih =>
      intro hS f hf
      have hp_pr : p.Prime := (hS p (mem_insert_self p s)).1
      have hp2 : p ≠ 2 := (hS p (mem_insert_self p s)).2
      have hs_pr : ∀ q ∈ s, q.Prime ∧ q ≠ 2 := fun q hq => hS q (mem_insert_of_mem hq)
      have hfp : 1 ≤ f p := hf p (mem_insert_self p s)
      have hfs : ∀ q ∈ s, 1 ≤ f q := fun q hq => hf q (mem_insert_of_mem hq)
      have hne_pk : p ^ f p ≠ 0 := pow_ne_zero _ hp_pr.ne_zero
      have hne_s : (∏ q ∈ s, q ^ f q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs_pr q hq).1.ne_zero
      have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq => ?_)
        refine Nat.Coprime.pow_right _ ?_
        exact (hp_pr.coprime_iff_not_dvd).mpr fun hdvd =>
          hp ((Nat.prime_dvd_prime_iff_eq hp_pr (hs_pr q hq).1).mp hdvd ▸ hq)
      rw [Finset.prod_insert hp, negOneSqCount_mul_of_coprime hne_pk hne_s hcop,
        Finset.card_insert_of_notMem hp, pow_succ']
      exact Nat.mul_le_mul (negOneSqCount_prime_pow hp_pr hp2 hfp) (ih hs_pr f hfs)
  have hS : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    rintro rfl
    have h2dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hm with ⟨k, rfl⟩
    omega
  have hf : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm_ne
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  conv_lhs => rw [hfac]
  exact hprod m.primeFactors hS m.factorization hf

/-- Coprime positive pairs `(u, v)` with `u^2 + v^2 = m`. -/
def copReps (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m)).filter
    (fun uv => Nat.Coprime uv.1 uv.2 ∧ uv.1 ^ 2 + uv.2 ^ 2 = m)

lemma card_copReps_le_two_pow {m : ℕ} (hm : Odd m) :
    (copReps m).card ≤ 2 ^ m.primeFactors.card := by
  classical
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hle_neg : (copReps m).card ≤ negOneSqCount m := by
    rw [negOneSqCount_eq_zmod_card]
    refine Finset.card_le_card_of_injOn (fun uv => (uv.1 : ZMod m) * (uv.2 : ZMod m)⁻¹) ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_coe, copReps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_univ, true_and] at huv ⊢
      rcases huv with ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hcop, hsq⟩
      have hcop_vm : Nat.Coprime v m := by
        rw [← hsq, sq v]
        exact (Nat.coprime_add_mul_right_right v (u ^ 2) v).mpr (hcop.symm.pow_right 2)
      have hv_unit : IsUnit (v : ZMod m) := (ZMod.isUnit_iff_coprime v m).mpr hcop_vm
      have hv_inv : (v : ZMod m) * (v : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hv_unit
      have hsum0 : (u : ZMod m) ^ 2 + (v : ZMod m) ^ 2 = 0 := by
        have h : ((u ^ 2 + v ^ 2 : ℕ) : ZMod m) = 0 := by rw [hsq]; exact ZMod.natCast_self m
        simpa [Nat.cast_add, Nat.cast_pow] using h
      have hu2 : (u : ZMod m) ^ 2 = -((v : ZMod m) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
      calc
        ((u : ZMod m) * (v : ZMod m)⁻¹) ^ 2
            = (u : ZMod m) ^ 2 * ((v : ZMod m)⁻¹) ^ 2 := by ring
        _ = -((v : ZMod m) ^ 2) * ((v : ZMod m)⁻¹) ^ 2 := by rw [hu2]
        _ = -(((v : ZMod m) * (v : ZMod m)⁻¹) ^ 2) := by ring
        _ = -(1 ^ 2) := by rw [hv_inv]
        _ = -1 := by ring
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, copReps, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at h₁ h₂
      rcases h₁ with ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hcop1, hsq1⟩
      rcases h₂ with ⟨⟨⟨hu2, _⟩, ⟨hv2, _⟩⟩, hcop2, hsq2⟩
      have hv1_unit : IsUnit (v₁ : ZMod m) :=
        (ZMod.isUnit_iff_coprime v₁ m).mpr (by
          rw [← hsq1, sq v₁]
          exact (Nat.coprime_add_mul_right_right v₁ (u₁ ^ 2) v₁).mpr (hcop1.symm.pow_right 2))
      have hv2_unit : IsUnit (v₂ : ZMod m) :=
        (ZMod.isUnit_iff_coprime v₂ m).mpr (by
          rw [← hsq2, sq v₂]
          exact (Nat.coprime_add_mul_right_right v₂ (u₂ ^ 2) v₂).mpr (hcop2.symm.pow_right 2))
      have hv1_inv : (v₁ : ZMod m)⁻¹ * (v₁ : ZMod m) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hv1_unit
      have hv2_inv : (v₂ : ZMod m)⁻¹ * (v₂ : ZMod m) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hv2_unit
      have hmul_eq : (u₁ : ZMod m) * (v₂ : ZMod m) = (u₂ : ZMod m) * (v₁ : ZMod m) := by
        have h := congrArg (fun x => x * (v₁ : ZMod m) * (v₂ : ZMod m)) hEq
        calc
          (u₁ : ZMod m) * (v₂ : ZMod m)
              = (u₁ : ZMod m) * ((v₁ : ZMod m)⁻¹ * (v₁ : ZMod m)) * (v₂ : ZMod m) := by
                  rw [hv1_inv, mul_one]
          _ = (u₁ : ZMod m) * (v₁ : ZMod m)⁻¹ * (v₁ : ZMod m) * (v₂ : ZMod m) := by ring
          _ = (u₂ : ZMod m) * (v₂ : ZMod m)⁻¹ * (v₁ : ZMod m) * (v₂ : ZMod m) := h
          _ = (u₂ : ZMod m) * ((v₂ : ZMod m)⁻¹ * (v₂ : ZMod m)) * (v₁ : ZMod m) := by ring
          _ = (u₂ : ZMod m) * (v₁ : ZMod m) := by rw [hv2_inv, mul_one]
      have hdvd : (m : ℤ) ∣ (u₁ * v₂ : ℤ) - (u₂ * v₁ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hmul_eq
      have hlt1 : u₁ * v₂ < m := by
        have hsq_lt : (u₁ * v₂) ^ 2 < m ^ 2 := by
          have hexp : m ^ 2 = (u₁ * v₂) ^ 2 + (u₁ * u₂) ^ 2 + (v₁ * v₂) ^ 2 + (v₁ * u₂) ^ 2 := by
            rw [sq, congrArg₂ (· * ·) hsq1.symm hsq2.symm]; ring
          have hpos : 0 < (u₁ * u₂) ^ 2 := by positivity
          omega
        by_contra hge
        push Not at hge
        have : m ^ 2 ≤ (u₁ * v₂) ^ 2 := Nat.pow_le_pow_left hge 2
        omega
      have hlt2 : u₂ * v₁ < m := by
        have hsq_lt : (u₂ * v₁) ^ 2 < m ^ 2 := by
          have hexp : m ^ 2 = (u₂ * v₁) ^ 2 + (u₁ * u₂) ^ 2 + (v₁ * v₂) ^ 2 + (u₁ * v₂) ^ 2 := by
            rw [sq, congrArg₂ (· * ·) hsq1.symm hsq2.symm]; ring
          have hpos : 0 < (u₁ * u₂) ^ 2 := by positivity
          omega
        by_contra hge
        push Not at hge
        have : m ^ 2 ≤ (u₂ * v₁) ^ 2 := Nat.pow_le_pow_left hge 2
        omega
      have heq_cross : u₁ * v₂ = u₂ * v₁ := by
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (m : ℤ) ≤ |(m : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hm_pos)]
            have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
            have hmZ : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
            nlinarith only [hk1, hmZ]
          have h2 : |(u₁ * v₂ : ℤ) - (u₂ * v₁ : ℤ)| < (m : ℤ) := by
            rw [abs_lt]
            have hlt1' : (u₁ * v₂ : ℤ) < (m : ℤ) := by exact_mod_cast hlt1
            have hlt2' : (u₂ * v₁ : ℤ) < (m : ℤ) := by exact_mod_cast hlt2
            have hp1 : (0 : ℤ) < (u₁ * v₂ : ℤ) := by positivity
            have hp2 : (0 : ℤ) < (u₂ * v₁ : ℤ) := by positivity
            constructor <;> linarith
          rw [← hk] at h1
          linarith
        rw [hk0, mul_zero] at hk
        exact_mod_cast (sub_eq_zero.mp hk)
      have hu1_dvd : u₁ ∣ u₂ := hcop1.dvd_of_dvd_mul_right ⟨v₂, heq_cross.symm⟩
      have hu2_dvd : u₂ ∣ u₁ := hcop2.dvd_of_dvd_mul_right ⟨v₁, heq_cross⟩
      have hu : u₁ = u₂ := Nat.dvd_antisymm hu1_dvd hu2_dvd
      have hv : v₁ = v₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u₁) (by simpa [hu] using heq_cross.symm)
      exact Prod.ext hu hv
  exact le_trans hle_neg (negOneSqCount_le_two_pow_of_odd hm)

lemma prime_mod_four_of_coprime_sum_sq {u v p : ℕ} (hcop : Nat.Coprime u v)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ u ^ 2 + v ^ 2) :
    p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpv : ¬ p ∣ v := by
    intro h
    have hpu2 : p ∣ u ^ 2 := by
      have hv2 : p ∣ v ^ 2 := dvd_pow h (by decide)
      exact (Nat.dvd_add_left hv2).mp hdvd
    have hpu : p ∣ u := hp.dvd_of_dvd_pow hpu2
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu h)
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  have hsum0 : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    have h : ((u ^ 2 + v ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(u : ZMod p) * (v : ZMod p)⁻¹, ?_⟩
    have hu2 : (u : ZMod p) ^ 2 = -((v : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
    calc
      (-1 : ZMod p) = -((v : ZMod p) ^ 2) * ((v : ZMod p)⁻¹) ^ 2 := by field_simp [hv0]
      _ = (u : ZMod p) ^ 2 * ((v : ZMod p)⁻¹) ^ 2 := by rw [hu2]
      _ = (u : ZMod p) * (v : ZMod p)⁻¹ * ((u : ZMod p) * (v : ZMod p)⁻¹) := by ring
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  · omega

/-- Coprime opposite-parity pairs `(u, v)` with `u^2 + v^2 ≤ Y`. -/
def copOppPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter
    (fun uv => Nat.Coprime uv.1 uv.2 ∧ uv.1 % 2 ≠ uv.2 % 2 ∧ uv.1 ^ 2 + uv.2 ^ 2 ≤ Y)

/-- All opposite-parity positive pairs `(a, b)` with `a^2 + b^2 ≤ Y`. -/
def allOppPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter
    (fun ab => ab.1 % 2 ≠ ab.2 % 2 ∧ ab.1 ^ 2 + ab.2 ^ 2 ≤ Y)

/-- Odd integers `1 ≤ m ≤ Y` all of whose prime factors are `≡ 1 (mod 4)`. -/
def m1Set (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun m => Odd m ∧ ∀ p ∈ m.primeFactors, p % 4 = 1)

lemma sum_copOppPairs_le_f2Sum (Y : ℕ) :
    ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) ≤ f2Sum Y := by
  classical
  -- Step 1: group `copOppPairs Y` by `m = u^2 + v^2 ∈ m1Set Y`
  have hstep1 :
      ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) ≤
      ∑ m ∈ m1Set Y, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) := by
    have hmap_in : ∀ uv ∈ copOppPairs Y, uv.1 ^ 2 + uv.2 ^ 2 ∈ m1Set Y := by
      rintro ⟨u, v⟩ huv
      simp only [copOppPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        m1Set] at huv ⊢
      rcases huv with ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hcop, hpar, hle⟩
      have hodd : Odd (u ^ 2 + v ^ 2) := by
        rw [Nat.odd_iff]
        have hu2 : u ^ 2 % 2 = u % 2 := by
          rw [sq, Nat.mul_mod]
          have := Nat.mod_lt u (by decide : 0 < 2)
          interval_cases (u % 2) <;> rfl
        have hv2 : v ^ 2 % 2 = v % 2 := by
          rw [sq, Nat.mul_mod]
          have := Nat.mod_lt v (by decide : 0 < 2)
          interval_cases (v % 2) <;> rfl
        omega
      refine ⟨⟨by nlinarith only [hu1], hle⟩, hodd, fun p hp => ?_⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by rintro rfl; rcases hodd with ⟨k, hk⟩; omega
      exact prime_mod_four_of_coprime_sum_sq hcop hpr hp2 hdvd
    have hfiber :
        ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) =
        ∑ m ∈ m1Set Y,
          ∑ uv ∈ (copOppPairs Y).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = m),
            (1 : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_in]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun uv huv => ?_
      rw [(Finset.mem_filter.mp huv).2]
    rw [hfiber]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hm_odd : Odd m := (Finset.mem_filter.mp hm).2.1
    have hsub_reps : (copOppPairs Y).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = m) ⊆ copReps m := by
      rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, copOppPairs, copReps, Finset.mem_product, Finset.mem_Icc] at huv ⊢
      rcases huv with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hcop, _, _⟩, hsq⟩
      exact ⟨⟨⟨hu1, by nlinarith only [hu1, hsq]⟩, ⟨hv1, by nlinarith only [hv1, hsq]⟩⟩, hcop, hsq⟩
    have hcard : (((copOppPairs Y).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = m)).card : ℝ) ≤
        (2 : ℝ) ^ m.primeFactors.card := by
      have h1 : ((copOppPairs Y).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = m)).card ≤
          2 ^ m.primeFactors.card :=
        le_trans (Finset.card_le_card hsub_reps) (card_copReps_le_two_pow hm_odd)
      exact_mod_cast h1
    exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg m)
  -- Step 2: group `m ∈ m1Set Y` by radical `r = ∏ p ∈ m.primeFactors, p ∈ q1Set Y`
  have hstep2 :
      ∑ m ∈ m1Set Y, (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) ≤ f2Sum Y := by
    let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    have hrad_in : ∀ m ∈ m1Set Y, rad m ∈ q1Set Y := by
      intro m hm
      simp only [m1Set, q1Set, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm with ⟨⟨hm1, hmY⟩, _, hmod⟩
      have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
      have hrad_dvd : rad m ∣ m :=
        prod_primes_dvd_of_forall_dvd m.primeFactors m hpr fun p hp => Nat.dvd_of_mem_primeFactors hp
      have hrad_ne : rad m ≠ 0 := prod_primes_ne_zero hpr
      refine ⟨⟨Nat.pos_of_ne_zero hrad_ne, le_trans (Nat.le_of_dvd (by omega) hrad_dvd) hmY⟩,
        squarefree_prod_primes _ hpr, ?_⟩
      intro p hp
      rw [primeFactors_prod_primes _ hpr] at hp
      exact hmod p hp
    rw [← Finset.sum_fiberwise_of_maps_to hrad_in]
    unfold f2Sum
    refine Finset.sum_le_sum fun r hr => ?_
    simp only [q1Set, Finset.mem_filter, Finset.mem_Icc] at hr
    rcases hr with ⟨⟨hr1, _⟩, hr_sqf, hr_mod⟩
    have hr_pr : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    -- Every `m` with `rad m = r` factors as `m = r * k` with `k ∈ smoothSet r.primeFactors Y`
    have hfiber_le :
        ∑ m ∈ (m1Set Y).filter (fun m => rad m = r), (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) ≤
        ((2 : ℝ) ^ r.primeFactors.card / (r : ℝ)) *
          ∑ k ∈ smoothSet r.primeFactors Y, (k : ℝ)⁻¹ := by
      have hrew :
          ∑ m ∈ (m1Set Y).filter (fun m => rad m = r), (2 : ℝ) ^ m.primeFactors.card / (m : ℝ) =
          ((2 : ℝ) ^ r.primeFactors.card / (r : ℝ)) *
            ∑ m ∈ (m1Set Y).filter (fun m => rad m = r), ((m / r : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, m1Set, Finset.mem_Icc] at hm
        have hpf_eq : m.primeFactors = r.primeFactors := by
          have h1 := congrArg Nat.primeFactors hm.2
          rw [primeFactors_prod_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h1
          exact h1
        have hr_dvd : r ∣ m := by
          rw [← hm.2]
          exact prod_primes_dvd_of_forall_dvd m.primeFactors m
            (fun p hp => Nat.prime_of_mem_primeFactors hp)
            (fun p hp => Nat.dvd_of_mem_primeFactors hp)
        have hmr : r * (m / r) = m := Nat.mul_div_cancel' hr_dvd
        rw [hpf_eq]
        conv_lhs => rw [← hmr]
        push_cast
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj :
          Set.InjOn (fun m => m / r)
            (((m1Set Y).filter (fun m => rad m = r) : Finset ℕ) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have hd1 : r ∣ m₁ := by
          rw [← hm₁.2]
          exact prod_primes_dvd_of_forall_dvd m₁.primeFactors m₁
            (fun p hp => Nat.prime_of_mem_primeFactors hp)
            (fun p hp => Nat.dvd_of_mem_primeFactors hp)
        have hd2 : r ∣ m₂ := by
          rw [← hm₂.2]
          exact prod_primes_dvd_of_forall_dvd m₂.primeFactors m₂
            (fun p hp => Nat.prime_of_mem_primeFactors hp)
            (fun p hp => Nat.dvd_of_mem_primeFactors hp)
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hEq]
      rw [← Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => by positivity
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      simp only [Finset.mem_filter, m1Set, Finset.mem_Icc] at hm
      have hpf_eq : m.primeFactors = r.primeFactors := by
        have h1 := congrArg Nat.primeFactors hm.2
        rw [primeFactors_prod_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h1
        exact h1
      have hr_dvd : r ∣ m := by
        rw [← hm.2]
        exact prod_primes_dvd_of_forall_dvd m.primeFactors m
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => Nat.dvd_of_mem_primeFactors hp)
      have hmr : r * (m / r) = m := Nat.mul_div_cancel' hr_dvd
      have hk_ne : m / r ≠ 0 := by intro h0; rw [h0, mul_zero] at hmr; omega
      have hk_sub : (m / r).primeFactors ⊆ r.primeFactors := by
        rw [← hpf_eq]
        exact Nat.primeFactors_mono ⟨r, by rw [mul_comm, hmr]⟩ (by omega)
      have hk_exp : ∀ p ∈ r.primeFactors, (m / r).factorization p ≤ Y := by
        intro p hp
        have hle1 : (m / r).factorization p ≤ m.factorization p := by
          have h := congrArg (fun x => x.factorization p) hmr
          rw [Nat.factorization_mul (by omega) hk_ne, Finsupp.coe_add, Pi.add_apply] at h
          omega
        have hpow : p ^ (m.factorization p) ≤ m :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
        have h2pow : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
        have h2le : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
          Nat.pow_le_pow_left (hr_pr p hp).two_le _
        omega
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.pos_of_ne_zero hk_ne, le_prod_primes_pow hr_pr hk_ne hk_sub hk_exp⟩,
        hk_sub, hk_exp⟩
    -- Evaluate `∑ k ∈ smoothSet r.primeFactors Y, k⁻¹` via `prod_geom_eq_sum_smoothSet`
    have hsm_le :
        ∑ k ∈ smoothSet r.primeFactors Y, (k : ℝ)⁻¹ ≤
        ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      have hexp := prod_geom_eq_sum_smoothSet (fun k => (k : ℝ)⁻¹)
        (by simp)
        (fun a b _ _ _ => by push_cast; rw [mul_inv])
        Y r.primeFactors hr_pr
      rw [← hexp]
      refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun e _ => by positivity) ?_
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hr_pr p hp).two_le
      have hgeom :
          ∑ e ∈ Finset.range (Y + 1), ((p ^ e : ℕ) : ℝ)⁻¹ =
          (1 - ((p : ℝ)⁻¹) ^ (Y + 1)) / (1 - (p : ℝ)⁻¹) := by
        have hrew :
            ∑ e ∈ Finset.range (Y + 1), ((p ^ e : ℕ) : ℝ)⁻¹ =
            ∑ e ∈ Finset.range (Y + 1), ((p : ℝ)⁻¹) ^ e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          push_cast; rw [inv_pow]
        have hden : 1 - (p : ℝ)⁻¹ ≠ 0 := by
          have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        rw [hrew, eq_div_iff hden]
        have hgs := geom_sum_mul ((p : ℝ)⁻¹) (Y + 1)
        linarith
      rw [hgeom]
      have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hnum_le : 1 - ((p : ℝ)⁻¹) ^ (Y + 1) ≤ 1 := by
        have : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (Y + 1) := by positivity
        linarith
      calc
        (1 - ((p : ℝ)⁻¹) ^ (Y + 1)) / (1 - (p : ℝ)⁻¹)
            ≤ 1 / (1 - (p : ℝ)⁻¹) := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
              have hp_ne : (p : ℝ) ≠ 0 := by linarith
              have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp [hp_ne, hp1_ne]
    -- Combine into `∏ p ∈ r.primeFactors, 2 / (p - 2)`
    have hprod_comb :
        ((2 : ℝ) ^ r.primeFactors.card / (r : ℝ)) *
          ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ p ∈ r.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
      have hr_prod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr_sqf]
        push_cast; rfl
      have h2_prod : (2 : ℝ) ^ r.primeFactors.card = ∏ _p ∈ r.primeFactors, (2 : ℝ) := by
        simp [Finset.prod_const]
      rw [hr_prod, h2_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hr_pr p hp).two_le
        exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by linarith) (by linarith))
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have hpr := hr_pr p hp
          have hmod := hr_mod p hp
          have hge5 : 5 ≤ p := by have := hpr.two_le; omega
          exact_mod_cast hge5
        have hsimpl : (2 : ℝ) / (p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) = (2 : ℝ) / ((p : ℝ) - 1) := by
          field_simp
        rw [hsimpl]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    exact le_trans hfiber_le (le_trans (mul_le_mul_of_nonneg_left hsm_le (by positivity)) hprod_comb)
  exact le_trans hstep1 hstep2

lemma sum_inv_sq_le_two (Y : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  by_cases hY0 : Y = 0
  · subst hY0; simp
  · have hstrong : ∀ N : ℕ, 1 ≤ N →
        ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
      intro N
      induction N with
      | zero => intro h; omega
      | succ N ih =>
        intro _
        by_cases hN0 : N = 0
        · subst hN0; norm_num
        · have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hih := ih (by omega)
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          have hstep : (1 : ℝ) / (((N + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ (ne_of_gt hN_pos) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
    have h1 := hstrong Y (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
    linarith

lemma sum_allOppPairs_le_two_mul_f2Sum (Y : ℕ) :
    ∑ ab ∈ allOppPairs Y, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) ≤ 2 * f2Sum Y := by
  classical
  have h1 :
      ∑ ab ∈ allOppPairs Y, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / ((d : ℝ) ^ 2)) *
        ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    -- Map `(a, b) ↦ (gcd a b, (a / gcd a b, b / gcd a b))` injectively into `Icc 1 Y ×ˢ copOppPairs Y`
    let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun ab => (Nat.gcd ab.1 ab.2, (ab.1 / Nat.gcd ab.1 ab.2, ab.2 / Nat.gcd ab.1 ab.2))
    have hterm : ∀ ab ∈ allOppPairs Y,
        (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) =
        ((1 : ℝ) / (((φ ab).1 : ℝ) ^ 2)) *
          ((1 : ℝ) / ((((φ ab).2.1) ^ 2 + ((φ ab).2.2) ^ 2 : ℕ) : ℝ)) := by
      rintro ⟨a, b⟩ hab
      dsimp [φ]
      let d := Nat.gcd a b
      have hd1 : d ∣ a := Nat.gcd_dvd_left a b
      have hd2 : d ∣ b := Nat.gcd_dvd_right a b
      have ha : d * (a / d) = a := Nat.mul_div_cancel' hd1
      have hb : d * (b / d) = b := Nat.mul_div_cancel' hd2
      have hsq : a ^ 2 + b ^ 2 = d ^ 2 * ((a / d) ^ 2 + (b / d) ^ 2) := by
        calc
          a ^ 2 + b ^ 2 = (d * (a / d)) ^ 2 + (d * (b / d)) ^ 2 := by rw [ha, hb]
          _ = d ^ 2 * ((a / d) ^ 2 + (b / d) ^ 2) := by ring
      change (1 : ℝ) / ((a ^ 2 + b ^ 2 : ℕ) : ℝ) =
        ((1 : ℝ) / ((d : ℝ) ^ 2)) * ((1 : ℝ) / (((a / d) ^ 2 + (b / d) ^ 2 : ℕ) : ℝ))
      rw [hsq]
      push_cast
      rw [one_div, one_div, one_div, mul_inv]
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn φ ((allOppPairs Y : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
      dsimp [φ] at hEq
      have hd : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := congrArg Prod.fst hEq
      have hu : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := congrArg (fun x => x.2.1) hEq
      have hv : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := congrArg (fun x => x.2.2) hEq
      have ha : a₁ = a₂ := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂), hu, hd]
      have hb : b₁ = b₂ := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂), hv, hd]
      exact Prod.ext ha hb
    rw [← Finset.sum_image (f := fun x : ℕ × (ℕ × ℕ) =>
      ((1 : ℝ) / ((x.1 : ℝ) ^ 2)) * ((1 : ℝ) / ((x.2.1 ^ 2 + x.2.2 ^ 2 : ℕ) : ℝ))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [allOppPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, haY⟩, ⟨hb1, hbY⟩⟩, hpar, hleY⟩
    let d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
    have hd_le : d ≤ Y := le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) haY
    have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb_eq : d * (b / d) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hu_pos : 1 ≤ a / d := by
      have : a / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha_eq; omega
      exact Nat.pos_of_ne_zero this
    have hv_pos : 1 ≤ b / d := by
      have : b / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hb_eq; omega
      exact Nat.pos_of_ne_zero this
    have hd_odd : d % 2 = 1 := by
      by_contra h
      have hd2 : 2 ∣ d := by omega
      have ha2 : 2 ∣ a := dvd_trans hd2 (Nat.gcd_dvd_left a b)
      have hb2 : 2 ∣ b := dvd_trans hd2 (Nat.gcd_dvd_right a b)
      omega
    have hpar_uv : (a / d) % 2 ≠ (b / d) % 2 := by
      have h1 : a % 2 = (d % 2 * ((a / d) % 2)) % 2 := by rw [← Nat.mul_mod, ha_eq]
      have h2 : b % 2 = (d % 2 * ((b / d) % 2)) % 2 := by rw [← Nat.mul_mod, hb_eq]
      rw [hd_odd] at h1 h2
      omega
    have hsq_le : (a / d) ^ 2 + (b / d) ^ 2 ≤ Y := by
      have h1 : d ^ 2 * ((a / d) ^ 2 + (b / d) ^ 2) = a ^ 2 + b ^ 2 := by
        calc
          d ^ 2 * ((a / d) ^ 2 + (b / d) ^ 2) = (d * (a / d)) ^ 2 + (d * (b / d)) ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 := by rw [ha_eq, hb_eq]
      have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd_pos
      nlinarith only [h1, hd1, hleY]
    simp only [Finset.mem_product, Finset.mem_Icc, copOppPairs, Finset.mem_filter, φ]
    exact ⟨⟨hd_pos, hd_le⟩, ⟨⟨⟨hu_pos, le_trans (Nat.div_le_self a d) haY⟩,
      ⟨hv_pos, le_trans (Nat.div_le_self b d) hbY⟩⟩,
      Nat.coprime_div_gcd_div_gcd hd_pos, hpar_uv, hsq_le⟩⟩
  have h2 := sum_inv_sq_le_two Y
  have h3 := sum_copOppPairs_le_f2Sum Y
  have hnn : 0 ≤ ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc
    ∑ ab ∈ allOppPairs Y, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ)
        ≤ (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / ((d : ℝ) ^ 2)) *
            ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) := h1
    _ ≤ 2 * ∑ uv ∈ copOppPairs Y, (1 : ℝ) / ((uv.1 ^ 2 + uv.2 ^ 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hnn
    _ ≤ 2 * f2Sum Y := mul_le_mul_of_nonneg_left h3 (by norm_num)

lemma dyadic_shell_lower_bound {Y K : ℕ} (_hK : 1 ≤ K) (hY : 8 * 4 ^ K ≤ Y) :
    ((K - 1 : ℕ) : ℝ) / 32 ≤ ∑ ab ∈ allOppPairs Y, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) := by
  classical
  let shell : ℕ → Finset (ℕ × ℕ) := fun k =>
    ((Finset.range (2 ^ (k - 1))).image (fun j => 2 ^ k + 2 * j + 1)) ×ˢ
    ((Finset.range (2 ^ (k - 1))).image (fun j => 2 ^ k + 2 * j))
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 K : Set ℕ) shell := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (shell k₁) (shell k₂)
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [shell, Finset.mem_product, Finset.mem_image, Finset.mem_range] at h₁ h₂
    rcases h₁.1 with ⟨j₁, hj₁, rfl⟩
    rcases h₂.1 with ⟨j₂, hj₂, hEq⟩
    have hpow1 : 2 * 2 ^ (k₁ - 1) = 2 ^ k₁ := by
      have hk1 : 1 ≤ k₁ := (Finset.mem_Ico.mp hk₁).1
      conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hpow2 : 2 * 2 ^ (k₂ - 1) = 2 ^ k₂ := by
      have hk2 : 1 ≤ k₂ := (Finset.mem_Ico.mp hk₂).1
      conv_rhs => rw [← Nat.sub_add_cancel hk2, pow_succ']
    have hlt1 : 2 ^ k₁ + 2 * j₁ + 1 < 2 ^ (k₁ + 1) := by rw [pow_succ']; omega
    have hlt2 : 2 ^ k₂ + 2 * j₂ + 1 < 2 ^ (k₂ + 1) := by rw [pow_succ']; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hle : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hsub : (Finset.Ico 1 K).biUnion shell ⊆ allOppPairs Y := by
    intro ab hab
    rcases Finset.mem_biUnion.mp hab with ⟨k, hk, hmem⟩
    simp only [Finset.mem_Ico] at hk
    simp only [shell, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨j₁, hj₁, ha⟩, ⟨j₂, hj₂, hb⟩⟩
    have hpowk : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk.1, pow_succ']
    have h2even : 2 ^ k % 2 = 0 := by rw [← hpowk]; omega
    have ha_lt : ab.1 < 2 ^ (k + 1) := by rw [← ha, pow_succ']; omega
    have hb_lt : ab.2 < 2 ^ (k + 1) := by rw [← hb, pow_succ']; omega
    have hsq_le : ab.1 ^ 2 + ab.2 ^ 2 ≤ 8 * 4 ^ k := by
      have h4k : (2 ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
        rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul]
        norm_num; ring
      nlinarith only [ha_lt, hb_lt, h4k]
    have h4k_le : 8 * 4 ^ k ≤ Y :=
      le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) (le_of_lt hk.2))) hY
    have ha_ge : 1 ≤ ab.1 := by rw [← ha]; omega
    have hb_ge : 1 ≤ ab.2 := by
      rw [← hb]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    have hpar : ab.1 % 2 ≠ ab.2 % 2 := by rw [← ha, ← hb]; omega
    have hsum_le_Y : ab.1 ^ 2 + ab.2 ^ 2 ≤ Y := le_trans hsq_le h4k_le
    simp only [allOppPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha_ge, by nlinarith only [ha_ge, hsum_le_Y]⟩, ⟨hb_ge, by nlinarith only [hb_ge, hsum_le_Y]⟩⟩, hpar, hsum_le_Y⟩
  have hshell_ge : ∀ k ∈ Finset.Ico 1 K,
      (1 : ℝ) / 32 ≤ ∑ ab ∈ shell k, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hpowk : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk.1, pow_succ']
    have hterm_ge : ∀ ab ∈ shell k, (1 : ℝ) / (8 * (4 : ℝ) ^ k) ≤
        (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) := by
      intro ab hab
      simp only [shell, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hab
      rcases hab with ⟨⟨j₁, hj₁, ha⟩, ⟨j₂, hj₂, hb⟩⟩
      have ha_lt : ab.1 < 2 ^ (k + 1) := by rw [← ha, pow_succ']; omega
      have hb_lt : ab.2 < 2 ^ (k + 1) := by rw [← hb, pow_succ']; omega
      have hsq_le : ab.1 ^ 2 + ab.2 ^ 2 ≤ 8 * 4 ^ k := by
        have h4k : (2 ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
          rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul]
          norm_num; ring
        nlinarith only [ha_lt, hb_lt, h4k]
      have hpos : (0 : ℝ) < ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) := by
        have ha1 : 1 ≤ ab.1 := by rw [← ha]; omega
        exact_mod_cast (show 0 < ab.1 ^ 2 + ab.2 ^ 2 by nlinarith only [ha1])
      have hleR : ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) ≤ 8 * (4 : ℝ) ^ k := by exact_mod_cast hsq_le
      exact div_le_div_of_nonneg_left zero_le_one hpos hleR
    have hcard : (shell k).card = 4 ^ (k - 1) := by
      dsimp [shell]
      rw [Finset.card_product]
      have hinj1 : Function.Injective (fun j : ℕ => 2 ^ k + 2 * j + 1) := fun _ _ h => by
        dsimp only at h; omega
      have hinj2 : Function.Injective (fun j : ℕ => 2 ^ k + 2 * j) := fun _ _ h => by
        dsimp only at h; omega
      rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_range, ← sq, ← pow_mul, mul_comm (k - 1) 2, pow_mul]
      norm_num
    have h4k : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_succ']
    calc
      (1 : ℝ) / 32 = ((4 : ℝ) ^ (k - 1)) * ((1 : ℝ) / (8 * (4 : ℝ) ^ k)) := by
            rw [h4k]; field_simp; ring
      _ = ((shell k).card : ℝ) * ((1 : ℝ) / (8 * (4 : ℝ) ^ k)) := by rw [hcard]; push_cast; rfl
      _ = ∑ _ab ∈ shell k, (1 : ℝ) / (8 * (4 : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ab ∈ shell k, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm_ge
  calc
    ((K - 1 : ℕ) : ℝ) / 32
        = ∑ _k ∈ Finset.Ico 1 K, (1 : ℝ) / 32 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ k ∈ Finset.Ico 1 K, ∑ ab ∈ shell k, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) :=
          Finset.sum_le_sum hshell_ge
    _ = ∑ ab ∈ (Finset.Ico 1 K).biUnion shell, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ ab ∈ allOppPairs Y, (1 : ℝ) / ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma f2Sum_ge_of_pow {Y K : ℕ} (hK : 1 ≤ K) (hY : 8 * 4 ^ K ≤ Y) :
    ((K - 1 : ℕ) : ℝ) / 64 ≤ f2Sum Y := by
  have h1 := dyadic_shell_lower_bound hK hY
  have h2 := sum_allOppPairs_le_two_mul_f2Sum Y
  linarith

lemma eight_mul_two_pow_le_three_pow {m : ℕ} (hm : 6 ≤ m) :
    8 * 2 ^ m ≤ 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm6 : m < 6
    · have : m = 5 := by omega
      subst this; decide
    · have h := ih (by omega)
      rw [pow_succ', pow_succ']
      omega

lemma hundred_mul_le_three_pow {m : ℕ} (hm : 10 ≤ m) :
    100 * m ≤ 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm10 : m < 10
    · have : m = 9 := by omega
      subst this; decide
    · have h := ih (by omega)
      rw [pow_succ']
      omega

/-- Main theorem: there exists `n > 1` such that `5 * a(n) < π(n)` where
`a(n) = #{s ∈ {1, ..., n-1} | (n^2 + s^2).Prime}`. -/
theorem exists_five_mul_sumOfSquaresPrimeCount_lt_primeCounting :
    ∃ n : ℕ, 1 < n ∧
      5 * (∑ s ∈ Finset.Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0) <
        Nat.primeCounting n := by
  classical
  -- Step 1: Pick `X ≥ 3` with `∏_{p ∈ primes3Mod4 X} p / (p - 1) > 1000000`
  obtain ⟨X₀, hX₀⟩ := exists_prod_primes3Mod4_gt 1000000
  let X : ℕ := max X₀ 3
  have hX_prod : (1000000 : ℝ) < ∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1) := by
    have hsub : primes3Mod4 X₀ ⊆ primes3Mod4 X := by
      intro p hp
      simp only [primes3Mod4, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 (le_max_left X₀ 3)⟩, hp.2⟩
    have hge1 : (1 : ℝ) ≤ ∏ p ∈ primes3Mod4 X \ primes3Mod4 X₀, (p : ℝ) / ((p : ℝ) - 1) := by
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1)) →
          (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih h => ?_
        rw [Finset.prod_insert ha]
        have ha1 : (1 : ℝ) ≤ (a : ℝ) / ((a : ℝ) - 1) := h a (Finset.mem_insert_self a s)
        have hs1 : (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) :=
          ih fun p hp => h p (Finset.mem_insert_of_mem hp)
        nlinarith only [ha1, hs1]
      refine hgen _ fun p hp => ?_
      have hp_mem : p ∈ primes3Mod4 X := (Finset.mem_sdiff.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.1.two_le
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hprod_pos : (0 : ℝ) ≤ ∏ p ∈ primes3Mod4 X₀, (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      exact div_nonneg (by linarith) (by linarith)
    rw [← Finset.prod_sdiff hsub]
    exact lt_of_lt_of_le hX₀ (le_mul_of_one_le_left hprod_pos hge1)
  have h3_mem : 3 ∈ primes3Mod4 X := by
    simp only [primes3Mod4, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_max_right X₀ 3⟩, by decide, by decide⟩
  have hP3_pr : ∀ p ∈ primes3Mod4 X, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  -- Step 2: Set `M3 = ∏ p ∈ primes3Mod4 X, p`, `m = max M3 1000`, `D = 3^(2*m)`, `n = 3^(10*m) * M3`
  let M3 : ℕ := ∏ p ∈ primes3Mod4 X, p
  have hM3_sqf : Squarefree M3 := squarefree_prod_primes _ hP3_pr
  have hM3_pf : M3.primeFactors = primes3Mod4 X := primeFactors_prod_primes _ hP3_pr
  have h3_dvd_M3 : 3 ∣ M3 := Finset.dvd_prod_of_mem _ h3_mem
  have hM3_ge3 : 3 ≤ M3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hM3_sqf.ne_zero) h3_dvd_M3
  have hM3_odd : Odd M3 := by
    rw [Nat.odd_iff]
    by_contra h
    have h2dvd : 2 ∣ M3 := by omega
    have h2mem : 2 ∈ M3.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hM3_sqf.ne_zero⟩
    rw [hM3_pf] at h2mem
    have h2mod := (Finset.mem_filter.mp h2mem).2.2
    omega
  let m : ℕ := max M3 1000
  have hm_ge_M3 : M3 ≤ m := le_max_left M3 1000
  have hm_ge_1000 : 1000 ≤ m := le_max_right M3 1000
  let D : ℕ := 3 ^ (2 * m)
  let n : ℕ := 3 ^ (10 * m) * M3
  have hD_pos : 1 ≤ D := Nat.one_le_pow _ 3 (by decide)
  have h3_pow_ge_m : m ≤ 3 ^ m := le_trans (by omega : m ≤ 100 * m) (hundred_mul_le_three_pow (by omega))
  have hM3_le_3m : M3 ≤ 3 ^ m := le_trans hm_ge_M3 h3_pow_ge_m
  have hDn : D < n := by
    have h1 : D ≤ 3 ^ (10 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [n]
    nlinarith only [hD_pos, h1, hM3_ge3]
  have hn_odd : Odd n := by
    have h3odd : Odd (3 ^ (10 * m)) := Odd.pow (by decide)
    exact h3odd.mul hM3_odd
  have hn_ge18 : 18 ≤ n := by
    have h9 : 9 ≤ 3 ^ (10 * m) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ 10 * m by omega)
    dsimp [n]
    nlinarith only [h9, hM3_ge3]
  -- Step 3: Characterize `n.primeFactors = primes3Mod4 X`
  have hn_pf : n.primeFactors = primes3Mod4 X := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hM3_sqf.ne_zero,
      Nat.primeFactors_pow 3 (by omega), (show (3 : ℕ).Prime by decide).primeFactors, hM3_pf]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun heq => heq ▸ h3_mem) id, Or.inr⟩
  -- Step 4: Lower-bound `selbergG n D` via `M3.divisors ×ˢ q1Set Y`
  let Y : ℕ := D / M3
  have hY_ge_3m : 3 ^ m ≤ Y := by
    have hmul : M3 * 3 ^ m ≤ D := by
      calc
        M3 * 3 ^ m ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul_right _ hM3_le_3m
        _ = 3 ^ (2 * m) := by rw [← pow_add]; ring_nf
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hmul)
  have hG_lower :
      (∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1)) * f2Sum Y ≤ selbergG n D := by
    -- Show `∏_{p ∈ primes3Mod4 X} p/(p-1) = ∑_{a ∈ M3.divisors} gVal n a`
    have hM3_gsum : ∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1) = ∑ a ∈ M3.divisors, gVal n a := by
      rw [sum_divisors_of_squarefree hM3_sqf, ← hM3_pf]
      have hterm :
          ∏ p ∈ M3.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
          ∏ p ∈ M3.primeFactors, ((1 : ℝ) / ((p : ℝ) - 1) + 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp1]; ring
      rw [hterm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSsub : S ⊆ M3.primeFactors := Finset.mem_powerset.mp hS
      have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSsub hp)
      simp only [Finset.prod_const_one, mul_one, gVal, primeFactors_prod_primes S hS_pr]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_dvd_n : p ∣ n := by
        have hpM3 : p ∈ primes3Mod4 X := hM3_pf ▸ hSsub hp
        rw [← hn_pf] at hpM3
        exact Nat.dvd_of_mem_primeFactors hpM3
      have hω : omega n p = 1 := by unfold omega; rw [if_pos (Or.inr hp_dvd_n)]
      rw [hω]; norm_num
    rw [hM3_gsum]
    unfold f2Sum selbergG
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm_eq :
        ∑ ab ∈ M3.divisors ×ˢ q1Set Y,
          gVal n ab.1 * ∏ p ∈ ab.2.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) =
        ∑ ab ∈ M3.divisors ×ˢ q1Set Y, gVal n (ab.1 * ab.2) := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      simp only [Finset.mem_product, Nat.mem_divisors, q1Set, Finset.mem_filter, Finset.mem_Icc] at hab
      rcases hab with ⟨⟨ha_dvd, _⟩, ⟨hb1, _⟩, hb_sqf, hb_mod⟩
      have ha_ne : ab.1 ≠ 0 := ne_zero_of_dvd_ne_zero hM3_sqf.ne_zero ha_dvd
      have hcop : Nat.Coprime ab.1 ab.2 := by
        refine Nat.coprime_of_dvd' fun p hp hpa hpb => ?_
        have hpM3 : p ∈ primes3Mod4 X := by
          rw [← hM3_pf]
          exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpa ha_dvd, hM3_sqf.ne_zero⟩
        have hmod3 : p % 4 = 3 := (Finset.mem_filter.mp hpM3).2.2
        have hmod1 : p % 4 = 1 := hb_mod p (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb_sqf.ne_zero⟩)
        omega
      rw [gVal_mul_of_coprime hcop ha_ne hb_sqf.ne_zero]
      congr 1
      unfold gVal
      refine Finset.prod_congr rfl fun p hp => ?_
      have hmod1 : p % 4 = 1 := hb_mod p hp
      have hp2 : p ≠ 2 := by omega
      have hndvd : ¬ p ∣ n := by
        intro hdvd
        have hpin : p ∈ primes3Mod4 X := by
          rw [← hn_pf]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, by omega⟩
        have hmod3 : p % 4 = 3 := (Finset.mem_filter.mp hpin).2.2
        omega
      have hω : omega n p = 2 := by unfold omega; rw [if_neg (by tauto), if_pos hmod1]
      rw [hω]; norm_num
    rw [hterm_eq]
    have hinj :
        Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2)
          ((M3.divisors ×ˢ q1Set Y : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, q1Set, Finset.mem_filter,
        Finset.mem_Icc] at h₁ h₂
      have hcop1 : Nat.Coprime M3 b₁ := by
        refine Nat.coprime_of_dvd' fun p hp hpM hpb => ?_
        have h3 := (Finset.mem_filter.mp (hM3_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpM, hM3_sqf.ne_zero⟩)).2.2
        have h1' := h₁.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, h₁.2.2.1.ne_zero⟩)
        omega
      have hcop2 : Nat.Coprime M3 b₂ := by
        refine Nat.coprime_of_dvd' fun p hp hpM hpb => ?_
        have h3 := (Finset.mem_filter.mp (hM3_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpM, hM3_sqf.ne_zero⟩)).2.2
        have h2' := h₂.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, h₂.2.2.1.ne_zero⟩)
        omega
      have ha : a₁ = a₂ := by
        rw [← gcd_mul_eq_left_of_dvd_of_coprime h₁.1.1 hcop1,
          ← gcd_mul_eq_left_of_dvd_of_coprime h₂.1.1 hcop2, hEq]
      have ha1_pos : 0 < a₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hM3_sqf.ne_zero h₁.1.1)
      have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (by simpa [ha] using hEq)
      exact Prod.ext ha hb
    rw [← Finset.sum_image (f := fun r => gVal n r) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r hr _ => le_of_lt (gVal_pos_of_mem hr)
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_product, Nat.mem_divisors, q1Set, Finset.mem_filter, Finset.mem_Icc,
      sieveSet] at hab ⊢
    rcases hab with ⟨⟨ha_dvd, _⟩, ⟨hb1, hbY⟩, hb_sqf, hb_mod⟩
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hM3_sqf.ne_zero ha_dvd)
    have ha_le : a ≤ M3 := Nat.le_of_dvd (by omega) ha_dvd
    have ha_sqf : Squarefree a := hM3_sqf.squarefree_of_dvd ha_dvd
    have hcop : Nat.Coprime a b := by
      refine Nat.coprime_of_dvd' fun p hp hpa hpb => ?_
      have h3 := (Finset.mem_filter.mp (hM3_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpa ha_dvd, hM3_sqf.ne_zero⟩)).2.2
      have h1' := hb_mod p (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb_sqf.ne_zero⟩)
      omega
    have hMY_le_D : M3 * Y ≤ D := Nat.mul_div_le D M3
    refine ⟨⟨Nat.mul_pos ha_pos hb1, le_trans (Nat.mul_le_mul ha_le hbY) hMY_le_D⟩,
      (Nat.squarefree_mul hcop).mpr ⟨ha_sqf, hb_sqf⟩, ?_⟩
    intro p hp
    rw [Nat.primeFactors_mul ha_sqf.ne_zero hb_sqf.ne_zero, Finset.mem_union] at hp
    rcases hp with hp | hp
    · have hp_dvd_n : p ∣ n := by
        have hpM : p ∈ primes3Mod4 X := hM3_pf ▸ Nat.primeFactors_mono ha_dvd hM3_sqf.ne_zero hp
        rw [← hn_pf] at hpM
        exact Nat.dvd_of_mem_primeFactors hpM
      unfold omega; rw [if_pos (Or.inr hp_dvd_n)]; omega
    · have hmod1 := hb_mod p hp
      unfold omega
      split_ifs <;> omega
  -- Step 5: Lower bound on `f2Sum Y` and `selbergG n D`
  let K : ℕ := m / 2
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have h8_4K_le_Y : 8 * 4 ^ K ≤ Y := by
    have h4K : 4 ^ K ≤ 2 ^ m := by
      have h1 : 4 ^ K = 2 ^ (2 * K) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
    have h2 : 8 * 2 ^ m ≤ 3 ^ m := eight_mul_two_pow_le_three_pow (by omega)
    exact le_trans (Nat.mul_le_mul_left 8 h4K) (le_trans h2 hY_ge_3m)
  have hf2_ge : (m : ℝ) / 256 ≤ f2Sum Y := by
    have h1 := f2Sum_ge_of_pow hK1 h8_4K_le_Y
    have hKm : (m : ℝ) / 4 ≤ ((K - 1 : ℕ) : ℝ) := by
      have : m ≤ 4 * (K - 1) := by dsimp [K]; omega
      have hR : (m : ℝ) ≤ 4 * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hG_ge : (3900 : ℝ) * (m : ℝ) < selbergG n D := by
    have hf2_pos : 0 < f2Sum Y := by
      have : (0 : ℝ) < (m : ℝ) / 256 := by positivity
      linarith
    have h1 : (1000000 : ℝ) * ((m : ℝ) / 256) < (∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1)) * f2Sum Y := by
      calc
        (1000000 : ℝ) * ((m : ℝ) / 256)
            ≤ (1000000 : ℝ) * f2Sum Y := mul_le_mul_of_nonneg_left hf2_ge (by norm_num)
        _ < (∏ p ∈ primes3Mod4 X, (p : ℝ) / ((p : ℝ) - 1)) * f2Sum Y :=
              mul_lt_mul_of_pos_right hX_prod hf2_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    linarith
  -- Step 6: Lower bound on `π(n)` via Chebyshev
  have hlogn_le : Real.log (n : ℝ) ≤ 22 * (m : ℝ) := by
    have hn_le : n ≤ 3 ^ (11 * m) := by
      calc
        n = 3 ^ (10 * m) * M3 := rfl
        _ ≤ 3 ^ (10 * m) * 3 ^ m := Nat.mul_le_mul_left _ hM3_le_3m
        _ = 3 ^ (11 * m) := by rw [← pow_add]; ring_nf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_leR : (n : ℝ) ≤ ((3 : ℝ) ^ (11 * m)) := by exact_mod_cast hn_le
    have h1 : Real.log (n : ℝ) ≤ Real.log ((3 : ℝ) ^ (11 * m)) := Real.log_le_log hn_pos hn_leR
    rw [Real.log_pow] at h1
    have hlog3 := log_three_le_two
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at h1
    nlinarith only [h1, hlog3, hm_nn]
  have hpi_ge : (n : ℝ) / (88 * (m : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
    have h1 := primeCounting_ge_div_four_log n hn_ge18
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h2 : (n : ℝ) / (88 * (m : ℝ)) ≤ (n : ℝ) / (4 * Real.log (n : ℝ)) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
      linarith
    exact le_trans h2 h1
  -- Step 7: Upper bound on `5 * a(n)` via Selberg sieve
  have ha_le := sumOfSquaresPrimeCount_le_selberg hn_odd hD_pos hDn
  have hD4_le : 10 * (D : ℝ) ^ 4 ≤ (n : ℝ) / (10000 * (m : ℝ)) := by
    have h3m_100 : 100 * m ≤ 3 ^ m := hundred_mul_le_three_pow (by omega)
    have h3m_1000 : 1000 ≤ 3 ^ m := le_trans hm_ge_1000 h3_pow_ge_m
    have hD_big : 100000 * m ≤ D := by
      have hD_sq : D = 3 ^ m * 3 ^ m := by dsimp [D]; rw [← pow_add]; ring_nf
      rw [hD_sq]
      calc
        100000 * m = (100 * m) * 1000 := by ring
        _ ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul h3m_100 h3m_1000
    have hD5 : D ^ 4 * D ≤ n := by
      have h1 : D ^ 4 * D = 3 ^ (10 * m) := by
        dsimp [D]
        rw [← pow_mul, ← pow_add]
        ring_nf
      rw [h1]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hnat : 10 * (10000 * m) * D ^ 4 ≤ n := by
      calc
        10 * (10000 * m) * D ^ 4 = D ^ 4 * (100000 * m) := by ring
        _ ≤ D ^ 4 * D := Nat.mul_le_mul_left _ hD_big
        _ ≤ n := hD5
    have hreal : (10 * (10000 * (m : ℝ))) * (D : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hnat
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmain_lt : 5 * ((n : ℝ) / selbergG n D) < (n : ℝ) / (780 * (m : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdiv : (n : ℝ) / selbergG n D < (n : ℝ) / (3900 * (m : ℝ)) :=
      div_lt_div_of_pos_left hn_pos (by positivity) hG_ge
    have h5 : 5 * ((n : ℝ) / (3900 * (m : ℝ))) = (n : ℝ) / (780 * (m : ℝ)) := by
      field_simp; ring
    linarith
  have h5a_lt_pi :
      ((5 * (∑ s ∈ Finset.Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0) : ℕ) : ℝ) <
        (Nat.primeCounting n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hgap : (n : ℝ) / (780 * (m : ℝ)) + (n : ℝ) / (10000 * (m : ℝ)) < (n : ℝ) / (88 * (m : ℝ)) := by
      have hcoeff : (1 : ℝ) / 780 + 1 / 10000 < 1 / 88 := by norm_num
      have hfactor : (0 : ℝ) < (n : ℝ) / (m : ℝ) := div_pos hn_pos hm_pos
      have hmul := mul_lt_mul_of_pos_right hcoeff hfactor
      have h1 : (n : ℝ) / (780 * (m : ℝ)) + (n : ℝ) / (10000 * (m : ℝ)) =
          ((1 : ℝ) / 780 + 1 / 10000) * ((n : ℝ) / (m : ℝ)) := by field_simp
      have h2 : (n : ℝ) / (88 * (m : ℝ)) = (1 / 88) * ((n : ℝ) / (m : ℝ)) := by field_simp
      linarith
    linarith
  refine ⟨n, by omega, ?_⟩
  exact_mod_cast h5a_lt_pi

end SumOfSquaresSieve
