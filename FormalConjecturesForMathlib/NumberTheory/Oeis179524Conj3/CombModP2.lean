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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Combinatorial reduction modulo $p^2$ for OEIS A179524

Let $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$.
For every odd prime $p = 2h + 1$, this file proves the exact congruence in $\mathbb{Z}/p^2\mathbb{Z}$:
$$
  \sum_{k=0}^{p-1} a(k)
  \equiv (-4)^h \binom{p-1}{h}^2
    \sum_{m=0}^h
      \frac{\left(\frac{1}{4} - \frac{p}{2}\right)_m \left(\frac{1}{2} - \frac{p}{2}\right)_m
        \left(\frac{3}{4} - \frac{p}{2}\right)_m}
      {m! \left(1 - \frac{p}{2}\right)_m (1 - p)_m}
      \left(-\frac{1}{4}\right)^m
  \pmod{p^2}.
$$
-/

@[expose] public section

namespace Oeis179524Conj3

open Polynomial Finset

/-- The OEIS A179524 sequence $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$. -/
def a179524 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

/-- Rising Pochhammer symbol $(a)_m = \prod_{k=0}^{m-1} (a + k)$ in any commutative ring. -/
def poch {R : Type*} [CommRing R] (a : R) (m : ℕ) : R :=
  ∏ k ∈ Finset.range m, (a + (k : R))

@[simp] lemma poch_zero {R : Type*} [CommRing R] (a : R) : poch a 0 = 1 := by
  simp [poch]

lemma poch_succ {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    poch a (m + 1) = poch a m * (a + (m : R)) := by
  simp [poch, Finset.prod_range_succ]

/-- For an odd prime $p$ and $n < p$, $p \nmid n!$. -/
lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) h h1
    · exact ih (by omega) h2

/-- In `ZMod (p ^ 2)` for an odd prime $p$, $2$ is a unit. -/
lemma isUnit_two_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod (p ^ 2)) := by
  have hcop : Nat.Coprime 2 (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hdvd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd))).symm).pow_right 2
  exact (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr hcop

/-- In `ZMod (p ^ 2)` for an odd prime $p$, $2 \cdot 2^{-1} = 1$. -/
lemma two_mul_inv_zmod_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (2 : ZMod (p ^ 2)) (isUnit_two_zmod_sq hp hp2)

/-- For $n < p$, $n!$ is a unit in `ZMod (p ^ 2)`. -/
lemma isUnit_factorial_zmod_sq {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    IsUnit (n.factorial : ZMod (p ^ 2)) := by
  have hcop : Nat.Coprime n.factorial (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp hn)).symm).pow_right 2
  exact (ZMod.isUnit_iff_coprime n.factorial (p ^ 2)).mpr hcop

/-- For $1 \le n < p$, $n$ is a unit in `ZMod (p ^ 2)`. -/
lemma isUnit_natCast_zmod_sq {p n : ℕ} (hp : p.Prime) (hpos : 0 < n) (hlt : n < p) :
    IsUnit (n : ZMod (p ^ 2)) := by
  have hcop : Nat.Coprime n (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm).pow_right 2
  exact (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr hcop

/-- If $x = a + p \cdot b$ with $a$ a unit in `ZMod (p ^ 2)`, then $x$ is a unit. -/
lemma isUnit_add_p_mul_zmod_sq {p : ℕ} {a b : ZMod (p ^ 2)} (ha : IsUnit a) :
    IsUnit (a + (p : ZMod (p ^ 2)) * b) := by
  obtain ⟨u, hu⟩ := ha
  refine isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (ZMod (p ^ 2))ˣ) - (u⁻¹ : (ZMod (p ^ 2))ˣ) ^ 2 * (p : ZMod (p ^ 2)) * b, ?_⟩
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hau : a * (u⁻¹ : (ZMod (p ^ 2))ˣ) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  calc (a + (p : ZMod (p ^ 2)) * b) *
        ((u⁻¹ : (ZMod (p ^ 2))ˣ) - (u⁻¹ : (ZMod (p ^ 2))ˣ) ^ 2 * (p : ZMod (p ^ 2)) * b)
      = a * (u⁻¹ : (ZMod (p ^ 2))ˣ) +
        (1 - a * (u⁻¹ : (ZMod (p ^ 2))ˣ)) * ((u⁻¹ : (ZMod (p ^ 2))ˣ) * (p : ZMod (p ^ 2)) * b) -
        ((u⁻¹ : (ZMod (p ^ 2))ˣ) ^ 2 * b ^ 2) * (p : ZMod (p ^ 2)) ^ 2 := by ring
    _ = 1 := by rw [hau, hp2_zero]; ring

/-- $(p : \text{ZMod}(p^2))^2 = 0$. -/
lemma p_sq_eq_zero_zmod_sq (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Binomial rearrangement $\binom{k}{j} \binom{k - j}{j} = \binom{k}{2j} \binom{2j}{j}$. -/
private lemma choose_mul_choose_sub_eq (k j : ℕ) :
    k.choose j * (k - j).choose j = k.choose (2 * j) * (2 * j).choose j := by
  have h1 : k.choose (2 * j) * (2 * j).choose j = k.choose j * (k - j).choose (2 * j - j) :=
    Nat.choose_mul (show j ≤ 2 * j by omega)
  have h2 : 2 * j - j = j := by omega
  rw [h2] at h1
  exact h1.symm

/-- Swap the double sum $\sum_{k=0}^{p-1} a(k)$ and reindex by $m = h - j$. -/
lemma sum_a179524_eq_reindex (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    let h := p / 2
    ∑ k ∈ Finset.range p, a179524 k =
      ∑ m ∈ Finset.range (h + 1),
        (-4 : ℤ) ^ (h - m) * ((p - 1 - 2 * m).choose (h - m) : ℤ) ^ 2 *
          ∑ t ∈ Finset.range (2 * m + 1), ((p - 1 - 2 * m + t).choose t : ℤ) ^ 2 := by
  intro h
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have hswap :
      ∑ k ∈ Finset.range p, a179524 k =
      ∑ j ∈ Finset.range (h + 1),
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (k.choose (2 * j) : ℤ) ^ 2 := by
    have hinner : ∀ k ∈ Finset.range p,
        a179524 k =
        ∑ j ∈ Finset.range (h + 1),
          (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
      intro k hk
      have hkp : k < p := Finset.mem_range.mp hk
      unfold a179524
      have hrew : ∀ j : ℕ,
          (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
            (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
        intro j
        have hnat : ((k.choose j * (k - j).choose j : ℕ) : ℤ) =
            ((k.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) := by
          exact_mod_cast choose_mul_choose_sub_eq k j
        push_cast at hnat
        calc (-4 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2
            = (-4 : ℤ) ^ j * ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 := by ring
          _ = (-4 : ℤ) ^ j * ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hnat]
          _ = (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by ring
      rw [Finset.sum_congr rfl (fun j _ => hrew j)]
      set f : ℕ → ℤ := fun j =>
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2
      have hf_zero : ∀ j, k / 2 < j → f j = 0 := by
        intro j hj
        simp only [f, Nat.choose_eq_zero_of_lt (show k < 2 * j by omega), Nat.cast_zero]
        ring
      have eq1 : ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      have eq2 : ∑ j ∈ Finset.range (h + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      exact eq1.trans eq2.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  rw [← Finset.sum_range_reflect (fun j =>
    (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ∑ k ∈ Finset.range p, (k.choose (2 * j) : ℤ) ^ 2) (h + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have href : h + 1 - 1 - m = h - m := by omega
  have h2j : 2 * (h - m) = p - 1 - 2 * m := by omega
  rw [href, h2j]
  congr 1
  have hsplit : p = (p - 1 - 2 * m) + (2 * m + 1) := by omega
  set d := p - 1 - 2 * m
  have hsplit' : p = d + (2 * m + 1) := hsplit
  rw [hsplit', Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range d, (k.choose d : ℤ) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    simp
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsym : (d + t).choose d = (d + t).choose t := by
    have hs := Nat.choose_symm (show d ≤ d + t by omega)
    have hsub : d + t - d = t := by omega
    rw [hsub] at hs
    exact hs.symm
  rw [hsym]

/-! ### Polynomial Chu-Vandermonde identity -/

private lemma descPochhammer_eval_eq_prod {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer R n).eval x = ∏ i ∈ Finset.range n, (x - (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast, ih,
      Finset.prod_range_succ]

private lemma eq_of_eval_nat_eq {P Q : Polynomial ℚ}
    (h : ∀ k : ℕ, P.eval (k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => (k : ℚ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub_roots : Set.range (fun k : ℕ => (k : ℚ)) ⊆ ((P - Q).roots.toFinset : Set ℚ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub]
    rw [h k, sub_self]
  exact hinf (((P - Q).roots.toFinset.finite_toSet).subset hsub_roots)

/-- Polynomial Chu-Vandermonde identity:
$\sum_{t=0}^n \binom{n}{t} (X)^{\underline{t}} (X)^{\underline{n-t}} = (2X)^{\underline{n}}$
in $\mathbb{Z}[X]$. -/
lemma chu_vandermonde_descPochhammer_int (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1),
      C (n.choose t : ℤ) * descPochhammer ℤ t * descPochhammer ℤ (n - t) =
      (descPochhammer ℤ n).comp (2 * X) := by
  have hq :
      (∑ t ∈ Finset.range (n + 1),
        C (n.choose t : ℤ) * descPochhammer ℤ t * descPochhammer ℤ (n - t)).map (Int.castRingHom ℚ) =
      ((descPochhammer ℤ n).comp (2 * X)).map (Int.castRingHom ℚ) := by
    apply eq_of_eval_nat_eq
    intro k
    have hmap_dp : ∀ m : ℕ, (descPochhammer ℤ m).map (Int.castRingHom ℚ) = descPochhammer ℚ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]
    rw [Polynomial.map_sum, Polynomial.map_comp, hmap_dp, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X, eval_finsetSum, eval_comp, eval_mul, eval_ofNat, eval_X,
      show (2 : ℚ) * (k : ℚ) = ((k + k : ℕ) : ℚ) by push_cast; ring,
      descPochhammer_eval_eq_descFactorial]
    have hterm : ∀ t ∈ Finset.range (n + 1),
        ((C (n.choose t : ℤ) * descPochhammer ℤ t * descPochhammer ℤ (n - t)).map
          (Int.castRingHom ℚ)).eval (k : ℚ) =
        ((n.factorial : ℚ) * ((k.choose t : ℚ) * (k.choose (n - t) : ℚ))) := by
      intro t ht
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hmap_dp, hmap_dp,
        eval_mul, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        descPochhammer_eval_eq_descFactorial]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      have h1 : (k.descFactorial t : ℚ) = (k.choose t : ℚ) * (t.factorial : ℚ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k t).trans (mul_comm _ _)
      have h2 : (k.descFactorial (n - t) : ℚ) = (k.choose (n - t) : ℚ) * ((n - t).factorial : ℚ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k (n - t)).trans (mul_comm _ _)
      have h3 : (n.choose t : ℚ) * (t.factorial : ℚ) * ((n - t).factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial htn
      rw [h1, h2]
      calc (n.choose t : ℚ) * ((k.choose t : ℚ) * (t.factorial : ℚ)) *
            ((k.choose (n - t) : ℚ) * ((n - t).factorial : ℚ))
          = ((n.choose t : ℚ) * (t.factorial : ℚ) * ((n - t).factorial : ℚ)) *
            ((k.choose t : ℚ) * (k.choose (n - t) : ℚ)) := by ring
        _ = (n.factorial : ℚ) * ((k.choose t : ℚ) * (k.choose (n - t) : ℚ)) := by rw [h3]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hv : ∑ t ∈ Finset.range (n + 1), k.choose t * k.choose (n - t) = (k + k).choose n := by
      have h := Nat.add_choose_eq k k n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => k.choose i * k.choose j)] at h
      exact h.symm
    have hvq : (∑ t ∈ Finset.range (n + 1), (k.choose t : ℚ) * (k.choose (n - t) : ℚ)) =
        ((k + k).choose n : ℚ) := by
      exact_mod_cast hv
    rw [hvq]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (k + k) n).symm
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hq

/-- Upper negation in `ZMod (p ^ 2)`: for $0 \le t \le 2m < p$,
$\binom{p - 1 - 2m + t}{t} \cdot t! = (-1)^t \prod_{i=0}^{t-1} (2m - p - i)$ in `ZMod (p ^ 2)`. -/
private lemma upper_negation_zmod_sq (p m t : ℕ) (hm : 2 * m < p) (_ht : t ≤ 2 * m) :
    (((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2))) =
      (-1 : ZMod (p ^ 2)) ^ t * ∏ i ∈ Finset.range t, ((2 * m : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) := by
  have hdesc : ((p - 1 - 2 * m + t).choose t) * t.factorial = (p - 1 - 2 * m + t).descFactorial t := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : (((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2))) =
      ((p - 1 - 2 * m + t).descFactorial t : ZMod (p ^ 2)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hdesc
  rw [hcast, ← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod]
  rw [← Finset.prod_range_reflect (fun i => (((p - 1 - 2 * m + t : ℕ) : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) t]
  have hneg : (-1 : ZMod (p ^ 2)) ^ t = ∏ _i ∈ Finset.range t, (-1 : ZMod (p ^ 2)) := by
    simp
  rw [hneg, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hz : ((p - 1 - 2 * m + t : ℕ) : ZMod (p ^ 2)) - ((t - 1 - i : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) - (2 * m : ZMod (p ^ 2)) + (i : ZMod (p ^ 2)) := by
    set A := p - 1 - 2 * m + t
    set B := t - 1 - i
    have h1 : A + 2 * m = p + (B + i) := by omega
    have h2 : ((A + 2 * m : ℕ) : ZMod (p ^ 2)) = ((p + (B + i) : ℕ) : ZMod (p ^ 2)) :=
      congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h1
    push_cast at h2
    linear_combination h2
  rw [hz]
  ring

/-- Inner sum congruence in `ZMod (p ^ 2)`:
for an odd prime $p$ and $2m < p$,
$\sum_{t=0}^{2m} \binom{p - 1 - 2m + t}{t}^2 \cdot (2m)! = \prod_{i=0}^{2m-1} (4m - 2p - i)$
in `ZMod (p ^ 2)`. -/
lemma inner_sum_mul_factorial_zmod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ)
    (hm : 2 * m < p) :
    (∑ t ∈ Finset.range (2 * m + 1), ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) ^ 2) *
        ((2 * m).factorial : ZMod (p ^ 2)) =
      ∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) := by
  set x : ZMod (p ^ 2) := (2 * m : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))
  let b : ℕ → ZMod (p ^ 2) := fun t =>
    (∏ i ∈ Finset.range t, (x - (i : ZMod (p ^ 2)))) * (t.factorial : ZMod (p ^ 2))⁻¹
  have hb_sq : ∀ t ∈ Finset.range (2 * m + 1),
      ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) ^ 2 = (b t) ^ 2 := by
    intro t ht
    have htm : t ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hu := isUnit_factorial_zmod_sq hp (show t < p by omega)
    have hinv : (t.factorial : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu
    have hneg := upper_negation_zmod_sq p m t hm htm
    have h1 : ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) = (-1 : ZMod (p ^ 2)) ^ t * b t := by
      calc ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2))
          = (((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2))) *
              (t.factorial : ZMod (p ^ 2))⁻¹ := by rw [mul_assoc, hinv, mul_one]
        _ = (-1 : ZMod (p ^ 2)) ^ t * b t := by rw [hneg]; simp only [b, x]; ring
    rw [h1, mul_pow]
    have hneg_sq : ((-1 : ZMod (p ^ 2)) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; norm_num
    rw [hneg_sq, one_mul]
  rw [Finset.sum_congr rfl hb_sq]
  -- Show b t - b (2m - t) is a multiple of p in ZMod (p^2), hence its square is 0!
  have hb_diff_sq : ∀ t ∈ Finset.range (2 * m + 1), (b t - b (2 * m - t)) ^ 2 = 0 := by
    intro t ht
    have htm : t ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hmod_p : ∀ u ≤ 2 * m, ∃ c : ZMod (p ^ 2), b u = ((2 * m).choose u : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * c := by
      intro u hu
      -- ∏ (2m - p - i) ≡ ∏ (2m - i) (mod p)
      have hprod_diff : ∃ d : ZMod (p ^ 2),
          (∏ i ∈ Finset.range u, (x - (i : ZMod (p ^ 2)))) =
            ((2 * m).descFactorial u : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * d := by
        have heval : (∏ i ∈ Finset.range u, (x - (i : ZMod (p ^ 2)))) =
            (((descPochhammer ℤ u).eval ((2 * m : ℤ) - (p : ℤ)) : ℤ) : ZMod (p ^ 2)) := by
          have h1 : (descPochhammer ℤ u).eval ((2 * m : ℤ) - (p : ℤ)) =
              ∏ i ∈ Finset.range u, (((2 * m : ℤ) - (p : ℤ)) - (i : ℤ)) :=
            descPochhammer_eval_eq_prod u _
          rw [h1]
          push_cast
          rfl
        have h0 : ((2 * m).descFactorial u : ZMod (p ^ 2)) =
            (((descPochhammer ℤ u).eval ((2 * m : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) := by
          have h1 : ((2 * m).descFactorial u : ℤ) = (descPochhammer ℤ u).eval ((2 * m : ℕ) : ℤ) := by
            rw [descPochhammer_eval_eq_descFactorial]
          simpa using congrArg (Int.cast : ℤ → ZMod (p ^ 2)) h1
        -- p ∣ P(a - p) - P(a) in ℤ
        have hdvd : (p : ℤ) ∣ (descPochhammer ℤ u).eval ((2 * m : ℤ) - (p : ℤ)) -
            (descPochhammer ℤ u).eval ((2 * m : ℕ) : ℤ) := by
          have hsub := Polynomial.sub_dvd_eval_sub ((2 * m : ℤ) - (p : ℤ)) ((2 * m : ℕ) : ℤ) (descPochhammer ℤ u)
          have harg : (2 * m : ℤ) - (p : ℤ) - ((2 * m : ℕ) : ℤ) = -(p : ℤ) := by push_cast; ring
          rw [harg] at hsub
          exact (neg_dvd.mp hsub)
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨(k : ZMod (p ^ 2)), ?_⟩
        rw [heval, h0]
        have hkeq : (descPochhammer ℤ u).eval ((2 * m : ℤ) - (p : ℤ)) =
            (descPochhammer ℤ u).eval ((2 * m : ℕ) : ℤ) + (p : ℤ) * k := by linarith
        rw [hkeq]
        push_cast
        rfl
      obtain ⟨d, hd⟩ := hprod_diff
      have hu_unit := isUnit_factorial_zmod_sq hp (show u < p by omega)
      have hinv : (u.factorial : ZMod (p ^ 2)) * (u.factorial : ZMod (p ^ 2))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hu_unit
      have hch : ((2 * m).descFactorial u : ZMod (p ^ 2)) * (u.factorial : ZMod (p ^ 2))⁻¹ =
          ((2 * m).choose u : ZMod (p ^ 2)) := by
        have hnat : ((2 * m).descFactorial u : ZMod (p ^ 2)) =
            ((2 * m).choose u : ZMod (p ^ 2)) * (u.factorial : ZMod (p ^ 2)) := by
          simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2))
            ((Nat.descFactorial_eq_factorial_mul_choose (2 * m) u).trans (mul_comm _ _))
        rw [hnat, mul_assoc, hinv, mul_one]
      refine ⟨d * (u.factorial : ZMod (p ^ 2))⁻¹, ?_⟩
      simp only [b]
      rw [hd, add_mul, hch]
      ring
    obtain ⟨c1, hc1⟩ := hmod_p t htm
    obtain ⟨c2, hc2⟩ := hmod_p (2 * m - t) (by omega)
    rw [hc1, hc2, Nat.choose_symm htm]
    have hdiff : ((2 * m).choose t : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * c1 -
        (((2 * m).choose t : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * c2) =
        (p : ZMod (p ^ 2)) * (c1 - c2) := by ring
    rw [hdiff, mul_pow, p_sq_eq_zero_zmod_sq, zero_mul]
  have hsum_zero : ∑ t ∈ Finset.range (2 * m + 1), (b t - b (2 * m - t)) ^ 2 = 0 :=
    Finset.sum_eq_zero hb_diff_sq
  have href : ∑ t ∈ Finset.range (2 * m + 1), (b (2 * m - t)) ^ 2 =
      ∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun t => (b t) ^ 2) (2 * m + 1)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub : 2 * m + 1 - 1 - t = 2 * m - t := by omega
    rw [hsub]
  have h2eq : (2 : ZMod (p ^ 2)) * ∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2 =
      (2 : ZMod (p ^ 2)) * ∑ t ∈ Finset.range (2 * m + 1), b t * b (2 * m - t) := by
    have hexp : ∑ t ∈ Finset.range (2 * m + 1), (b t - b (2 * m - t)) ^ 2 =
        (∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2) +
        (∑ t ∈ Finset.range (2 * m + 1), (b (2 * m - t)) ^ 2) -
        (2 : ZMod (p ^ 2)) * ∑ t ∈ Finset.range (2 * m + 1), b t * b (2 * m - t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [href, hsum_zero] at hexp
    linear_combination -hexp
  have hsum_eq : ∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2 =
      ∑ t ∈ Finset.range (2 * m + 1), b t * b (2 * m - t) := by
    have h2inv := two_mul_inv_zmod_sq hp hp2
    calc ∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2
        = (2 : ZMod (p ^ 2))⁻¹ * ((2 : ZMod (p ^ 2)) * ∑ t ∈ Finset.range (2 * m + 1), (b t) ^ 2) := by
            rw [← mul_assoc, mul_comm _ (2 : ZMod (p ^ 2)), h2inv, one_mul]
      _ = (2 : ZMod (p ^ 2))⁻¹ * ((2 : ZMod (p ^ 2)) * ∑ t ∈ Finset.range (2 * m + 1), b t * b (2 * m - t)) := by
            rw [h2eq]
      _ = ∑ t ∈ Finset.range (2 * m + 1), b t * b (2 * m - t) := by
            rw [← mul_assoc, mul_comm _ (2 : ZMod (p ^ 2)), h2inv, one_mul]
  rw [hsum_eq, Finset.sum_mul]
  -- Now apply Chu-Vandermonde evaluated at x!
  have hcv := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod (p ^ 2))) x)
    (chu_vandermonde_descPochhammer_int (2 * m))
  have heval_dp : ∀ (k : ℕ) (y : ZMod (p ^ 2)),
      (descPochhammer ℤ k).eval₂ (Int.castRingHom (ZMod (p ^ 2))) y =
        ∏ i ∈ Finset.range k, (y - (i : ZMod (p ^ 2))) := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, eval₂_mul, eval₂_sub, eval₂_X, eval₂_natCast, ih,
        Finset.prod_range_succ]
  rw [eval₂_finsetSum, eval₂_comp, eval₂_mul, eval₂_ofNat, eval₂_X, heval_dp] at hcv
  have h2x : (2 : ZMod (p ^ 2)) * x = (4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) := by
    simp only [x]; ring
  rw [h2x] at hcv
  rw [← hcv]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htm : t ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [eval₂_mul, eval₂_mul, eval₂_C, heval_dp, heval_dp]
  simp only [Int.coe_castRingHom, Int.cast_natCast, b]
  have hfac : ((2 * m).factorial : ZMod (p ^ 2)) =
      ((2 * m).choose t : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2)) *
        ((2 * m - t).factorial : ZMod (p ^ 2)) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2))
      (Nat.choose_mul_factorial_mul_factorial htm).symm
  have hu1 := ZMod.mul_inv_of_unit (t.factorial : ZMod (p ^ 2))
    (isUnit_factorial_zmod_sq hp (show t < p by omega))
  have hu2 := ZMod.mul_inv_of_unit ((2 * m - t).factorial : ZMod (p ^ 2))
    (isUnit_factorial_zmod_sq hp (show 2 * m - t < p by omega))
  rw [hfac]
  calc (∏ i ∈ Finset.range t, (x - (i : ZMod (p ^ 2)))) * (t.factorial : ZMod (p ^ 2))⁻¹ *
        ((∏ i ∈ Finset.range (2 * m - t), (x - (i : ZMod (p ^ 2)))) *
          ((2 * m - t).factorial : ZMod (p ^ 2))⁻¹) *
        (((2 * m).choose t : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2)) *
          ((2 * m - t).factorial : ZMod (p ^ 2)))
      = ((2 * m).choose t : ZMod (p ^ 2)) *
        (∏ i ∈ Finset.range t, (x - (i : ZMod (p ^ 2)))) *
        (∏ i ∈ Finset.range (2 * m - t), (x - (i : ZMod (p ^ 2)))) *
        ((t.factorial : ZMod (p ^ 2)) * (t.factorial : ZMod (p ^ 2))⁻¹) *
        (((2 * m - t).factorial : ZMod (p ^ 2)) * ((2 * m - t).factorial : ZMod (p ^ 2))⁻¹) := by ring
    _ = ((2 * m).choose t : ZMod (p ^ 2)) *
        (∏ i ∈ Finset.range t, (x - (i : ZMod (p ^ 2)))) *
        (∏ i ∈ Finset.range (2 * m - t), (x - (i : ZMod (p ^ 2)))) := by
          rw [hu1, hu2, mul_one, mul_one]

/-- Exact central-binomial ratio in `ZMod (p ^ 2)`:
$\binom{p - 1 - 2m}{h - m} \cdot 4^m \cdot (1 - p/2)_m = \binom{p - 1}{h} \cdot (1/2 - p/2)_m$. -/
lemma central_choose_ratio_zmod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ)
    (hm : m ≤ p / 2) :
    let h := p / 2
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    ((p - 1 - 2 * m).choose (h - m) : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ m *
        poch (1 - (p : ZMod (p ^ 2)) * inv2) m =
      ((p - 1).choose h : ZMod (p ^ 2)) *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m := by
  intro h inv2
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have h2inv := two_mul_inv_zmod_sq hp hp2
  induction m with
  | zero =>
    simp [poch]
  | succ m ih =>
    have hih := ih (by omega)
    rw [poch_succ, poch_succ, pow_succ (4 : ZMod (p ^ 2)) m]
    -- Exact ℕ recurrence:
    -- C(2k, k) * (2k+2)*(2k+1) = C(2k+2, k+1) * (k+1)^2, for k = h - (m + 1)
    set k := h - (m + 1)
    have hk_eq : h - m = k + 1 := by omega
    have h2k_eq : p - 1 - 2 * (m + 1) = 2 * k := by omega
    have h2k2_eq : p - 1 - 2 * m = 2 * (k + 1) := by omega
    have hnat : (2 * k).choose k * (2 * k + 1) * (2 * k + 2) =
        (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) := by
      have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
        have := Nat.add_one_mul_choose_eq (2 * k + 1) k
        have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [heq] at this
        linarith
      have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
        have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
          have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub] at this; exact this.symm
        rw [hsym]
        have := Nat.add_one_mul_choose_eq (2 * k) k
        linarith
      nlinarith
    have hcast : ((2 * k).choose k : ZMod (p ^ 2)) * (2 * (k : ZMod (p ^ 2)) + 1) *
        (2 * (k : ZMod (p ^ 2)) + 2) =
        ((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) + 1) *
          ((k : ZMod (p ^ 2)) + 1) := by
      simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
    -- Express (2k+2) and (k+1) in terms of p and m:
    have h2k2_mod : (2 * (k : ZMod (p ^ 2)) + 2) = (p : ZMod (p ^ 2)) - 2 * (m : ZMod (p ^ 2)) - 1 := by
      have hsum : (2 * k + 2) + (2 * m + 1) = p := by omega
      have hcz : (((2 * k + 2) + (2 * m + 1) : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) :=
        congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hsum
      push_cast at hcz
      linear_combination hcz
    have h2k1_mod : (2 * (k : ZMod (p ^ 2)) + 1) = (p : ZMod (p ^ 2)) - 2 * (m : ZMod (p ^ 2)) - 2 := by
      linear_combination h2k2_mod
    have hk1_mod : (2 : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) + 1) =
        (p : ZMod (p ^ 2)) - 2 * (m : ZMod (p ^ 2)) - 1 := by
      linear_combination h2k2_mod
    have h2inv' : (2 : ZMod (p ^ 2)) * inv2 = 1 := h2inv
    -- Notice (2k + 2) = 2*(k + 1) is a unit in ZMod (p^2) since 1 ≤ 2k + 2 < p!
    have hunit : IsUnit (2 * (k : ZMod (p ^ 2)) + 2) := by
      have h := isUnit_natCast_zmod_sq hp (show 0 < 2 * k + 2 by omega) (show 2 * k + 2 < p by omega)
      simpa [Nat.cast_add, Nat.cast_mul] using h
    -- Cancel (2k + 2) from 2 * hcast:
    have hrel : ((2 * k).choose k : ZMod (p ^ 2)) * (4 * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) =
        ((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) := by
      apply hunit.mul_left_cancel
      have hl : (2 * (k : ZMod (p ^ 2)) + 2) *
          (((2 * k).choose k : ZMod (p ^ 2)) * (4 * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))))) =
          -2 * (((2 * k).choose k : ZMod (p ^ 2)) * (2 * (k : ZMod (p ^ 2)) + 1) * (2 * (k : ZMod (p ^ 2)) + 2)) := by
        have h4 : (4 : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
            -2 * (2 * (k : ZMod (p ^ 2)) + 1) := by
          linear_combination 2 * h2k1_mod - 2 * (p : ZMod (p ^ 2)) * h2inv'
        rw [h4]; ring
      have hr : (2 * (k : ZMod (p ^ 2)) + 2) *
          (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) =
          -2 * (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) + 1) * ((k : ZMod (p ^ 2)) + 1)) := by
        have h1 : (2 : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
            -(2 * ((k : ZMod (p ^ 2)) + 1)) := by
          linear_combination hk1_mod + (1 - (p : ZMod (p ^ 2))) * h2inv'
        have h2 : (2 * (k : ZMod (p ^ 2)) + 2) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) =
            -2 * (((k : ZMod (p ^ 2)) + 1) * ((k : ZMod (p ^ 2)) + 1)) := by
          linear_combination ((k : ZMod (p ^ 2)) + 1) * h1
        calc (2 * (k : ZMod (p ^ 2)) + 2) *
              (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))))
            = ((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) *
              ((2 * (k : ZMod (p ^ 2)) + 2) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) := by ring
          _ = -2 * (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * ((k : ZMod (p ^ 2)) + 1) * ((k : ZMod (p ^ 2)) + 1)) := by
              rw [h2]; ring
      rw [hl, hr, hcast]
    rw [h2k_eq]
    rw [h2k2_eq, hk_eq] at hih
    calc ((2 * k).choose k : ZMod (p ^ 2)) * ((4 : ZMod (p ^ 2)) ^ m * 4) *
          (poch (1 - (p : ZMod (p ^ 2)) * inv2) m * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))))
        = (((2 * k).choose k : ZMod (p ^ 2)) * (4 * (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))))) *
          ((4 : ZMod (p ^ 2)) ^ m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m) := by ring
      _ = (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) *
          ((4 : ZMod (p ^ 2)) ^ m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m) := by rw [hrel]
      _ = (((2 * (k + 1)).choose (k + 1) : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ m *
            poch (1 - (p : ZMod (p ^ 2)) * inv2) m) *
          (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) := by ring
      _ = ((p - 1).choose h : ZMod (p ^ 2)) *
          (poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2)))) := by
          rw [hih]; ring

/-- Key product congruence in `ZMod (p ^ 2)`:
for an odd prime $p$ and $m \le (p - 1) / 2$,
$\left(\prod_{i=0}^{2m-1} (4m - 2p - i)\right) \cdot \left(\prod_{s=1}^{2m} (s - p)\right)
  = (2m)! \cdot 4^m \cdot \prod_{r=0}^{2m-1} (2r + 1 - 2p)$ in `ZMod (p ^ 2)`. -/
lemma prod_four_m_sub_two_p_zmod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ)
    (hm : m ≤ p / 2) :
    (∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) *
      (∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) =
      ((2 * m).factorial : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ m *
        ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have hp2z := p_sq_eq_zero_zmod_sq p
  -- Helper: reindex ∏_{i=0}^{2m-1} (4m - 2p - i) = ∏_{j=0}^{2m-1} (2m + 1 + j - 2p)
  have hrew : ∀ n : ℕ,
      (∏ i ∈ Finset.range (2 * n), ((4 * n : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) =
        ∏ j ∈ Finset.range (2 * n), ((2 * n + 1 + j : ℕ) - 2 * (p : ZMod (p ^ 2))) := by
    intro n
    rw [← Finset.prod_range_reflect (fun j => ((2 * n + 1 + j : ℕ) - 2 * (p : ZMod (p ^ 2)))) (2 * n)]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi2n : i < 2 * n := Finset.mem_range.mp hi
    have hnat : 2 * n + 1 + (2 * n - 1 - i) + i = 4 * n := by omega
    have hcz : (((2 * n + 1 + (2 * n - 1 - i) : ℕ) : ZMod (p ^ 2)) + (i : ZMod (p ^ 2))) = (4 * n : ZMod (p ^ 2)) := by
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hnat
    linear_combination -hcz
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (by omega)
    -- Units (2m + 1 - 2p) and (2m + 2 - 2p) in ZMod (p^2) since 1 ≤ 2m + 1 < 2m + 2 < p
    have hu1 : IsUnit (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      have h := isUnit_add_p_mul_zmod_sq (b := -2) (isUnit_natCast_zmod_sq hp (by omega) (show 2 * m + 1 < p by omega))
      convert h using 1; push_cast; ring
    have hu2 : IsUnit (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      have h := isUnit_add_p_mul_zmod_sq (b := -2) (isUnit_natCast_zmod_sq hp (by omega) (show 2 * m + 2 < p by omega))
      convert h using 1; push_cast; ring
    -- Relate the ∏_{j=0}^{2m+1} (2m+3+j-2p) product to ∏_{j=0}^{2m-1} (2m+1+j-2p)
    set P0 : ZMod (p ^ 2) := ∏ j ∈ Finset.range (2 * m), (((2 * m + 1 + j : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))
    set P1 : ZMod (p ^ 2) := ∏ j ∈ Finset.range (2 * (m + 1)), (((2 * (m + 1) + 1 + j : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))
    have hP_step : (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
        (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) * P1 =
        P0 * (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 4 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      -- Both sides equal ∏_{j=0}^{2m+3} (2m + 1 + j - 2p)
      have hL : ∏ j ∈ Finset.range (2 * m + 4), (((2 * m + 1 + j : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) =
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) * P1 := by
        rw [show 2 * m + 4 = 2 + 2 * (m + 1) by omega, Finset.prod_range_add]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero, P1]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2; omega
      have hR : ∏ j ∈ Finset.range (2 * m + 4), (((2 * m + 1 + j : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) =
          P0 * (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 4 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
        rw [show 2 * m + 4 = (((2 * m) + 1) + 1) + 1 + 1 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        simp only [P0, show 2 * m + 1 + 2 * m = 4 * m + 1 by omega,
          show 2 * m + 1 + (2 * m + 1) = 4 * m + 2 by omega,
          show 2 * m + 1 + (2 * m + 1 + 1) = 4 * m + 3 by omega,
          show 2 * m + 1 + (2 * m + 1 + 1 + 1) = 4 * m + 4 by omega]
      rw [← hL, hR]
    have hS_step :
        (∏ s ∈ Finset.range (2 * (m + 1)), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) =
        (∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) *
          (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast; ring
    have hR_step :
        (∏ r ∈ Finset.range (2 * (m + 1)), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) =
        (∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) *
          (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
      push_cast; ring
    have hfac_step : ((2 * (m + 1)).factorial : ZMod (p ^ 2)) =
        ((2 * m).factorial : ZMod (p ^ 2)) * ((2 * m + 1 : ℕ) : ZMod (p ^ 2)) *
          ((2 * m + 2 : ℕ) : ZMod (p ^ 2)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hrew (m + 1)]
    rw [hrew m] at hih
    apply (hu1.mul hu2).mul_left_cancel
    change ((((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
        (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) *
        (P1 * ∏ s ∈ Finset.range (2 * (m + 1)), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) = _
    rw [hS_step, hR_step, hfac_step, pow_succ (4 : ZMod (p ^ 2)) m]
    have hsq1 : (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 =
        ((2 * m + 1 : ℕ) : ZMod (p ^ 2)) * (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      linear_combination hp2z
    have hsq2 : (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 =
        ((2 * m + 2 : ℕ) : ZMod (p ^ 2)) * (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) := by
      linear_combination hp2z
    have h42 : (((4 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) =
        2 * (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by
      push_cast; ring
    have h44 : (((4 * m + 4 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) =
        2 * (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by
      push_cast; ring
    calc ((((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) *
          (P1 * ((∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
            (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) *
            (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)))))
        = ((((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) * P1) *
          (∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) *
          (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by ring
      _ = (P0 * (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((4 * m + 4 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) *
          (∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) *
          (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) := by rw [hP_step]
      _ = (P0 * ∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          4 * (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 *
          (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2))) ^ 2 := by
            rw [h42, h44]; ring
      _ = (((2 * m).factorial : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ m *
            ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) *
          4 * (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
          (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) * (((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) *
          (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) * (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) := by
            rw [hih, hsq1, hsq2]
      _ = ((((2 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
            (((2 * m + 2 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)))) *
          (((2 * m).factorial : ZMod (p ^ 2)) * ((2 * m + 1 : ℕ) : ZMod (p ^ 2)) *
            ((2 * m + 2 : ℕ) : ZMod (p ^ 2)) *
            ((4 : ZMod (p ^ 2)) ^ m * 4) *
            ((∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) *
              (((4 * m + 1 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))) *
              (((4 * m + 3 : ℕ) : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2))))) := by ring

/-- Pochhammer denominator identity in `ZMod (p ^ 2)`:
$m! \cdot (1 - p)_m = (1 - p/2)_m^2$ in `ZMod (p ^ 2)`. -/
lemma factorial_mul_poch_one_sub_p_zmod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    (m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2))) m =
      (poch (1 - (p : ZMod (p ^ 2)) * inv2) m) ^ 2 := by
  intro inv2
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have hp2z := p_sq_eq_zero_zmod_sq p
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, poch_succ, poch_succ, mul_pow]
    have h2inv' : (2 : ZMod (p ^ 2)) * inv2 = 1 := h2inv
    have hstep : ((m : ZMod (p ^ 2)) + 1) * (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2))) =
        (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) ^ 2 := by
      linear_combination -(inv2 ^ 2) * hp2z + ((m : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * h2inv'
    calc ((m : ZMod (p ^ 2)) + 1) * (m.factorial : ZMod (p ^ 2)) *
          (poch (1 - (p : ZMod (p ^ 2))) m * (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2))))
        = ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2))) m) *
          (((m : ZMod (p ^ 2)) + 1) * (1 - (p : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)))) := by ring
      _ = (poch (1 - (p : ZMod (p ^ 2)) * inv2) m) ^ 2 *
          (1 - (p : ZMod (p ^ 2)) * inv2 + (m : ZMod (p ^ 2))) ^ 2 := by rw [ih, hstep]

/-- For $m \le (p - 1) / 2$, `poch (1 - p/2) m` is a unit in `ZMod (p ^ 2)`. -/
lemma isUnit_poch_one_sub_half_p {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ≤ p / 2) :
    IsUnit (poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) m) := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  induction m with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ]
    refine (ih (by omega)).mul ?_
    have h := isUnit_add_p_mul_zmod_sq (b := -(2 : ZMod (p ^ 2))⁻¹)
      (isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega))
    convert h using 1; push_cast; ring

/-- For $m \le (p - 1) / 2$, `poch (1 - p) m` is a unit in `ZMod (p ^ 2)`. -/
lemma isUnit_poch_one_sub_p {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : m ≤ p / 2) :
    IsUnit (poch (1 - (p : ZMod (p ^ 2))) m) := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  induction m with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ]
    refine (ih (by omega)).mul ?_
    have h := isUnit_add_p_mul_zmod_sq (b := -1)
      (isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (show k + 1 < p by omega))
    convert h using 1; push_cast; ring

/-- **Main Combinatorial Theorem (Module 1):**
For every odd prime $p = 2h + 1$, in $\mathbb{Z}/p^2\mathbb{Z}$,
$$
  \sum_{k=0}^{p-1} a(k)
  = (-4)^h \binom{p-1}{h}^2
    \sum_{m=0}^h
      \frac{(1/4 - p/2)_m (1/2 - p/2)_m (3/4 - p/2)_m}{m! (1 - p/2)_m (1 - p)_m}
      \left(-\frac{1}{4}\right)^m.
$$ -/
theorem sum_a179524_zmod_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    let h := p / 2
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    let inv4 : ZMod (p ^ 2) := inv2 ^ 2
    (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) =
      (-4 : ZMod (p ^ 2)) ^ h * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
        ∑ m ∈ Finset.range (h + 1),
          poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          ((m.factorial : ZMod (p ^ 2)) *
            poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
            poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ *
          (-inv4) ^ m := by
  intro h inv2 inv4
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * h + 1 = p := by omega
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have h4inv : (4 : ZMod (p ^ 2)) * inv4 = 1 := by
    change (4 : ZMod (p ^ 2)) * inv2 ^ 2 = 1
    calc (4 : ZMod (p ^ 2)) * inv2 ^ 2 = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  have hre := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (sum_a179524_eq_reindex p hp hp2)
  push_cast at hre
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h2m_lt : 2 * m < p := by omega
  -- Units we need for clean cancellation:
  have hu_2m : IsUnit ((2 * m).factorial : ZMod (p ^ 2)) := isUnit_factorial_zmod_sq hp h2m_lt
  have hu_c : IsUnit (poch (1 - (p : ZMod (p ^ 2)) * inv2) m) := isUnit_poch_one_sub_half_p hp hp2 hmh
  have hu_den : IsUnit ((m.factorial : ZMod (p ^ 2)) *
      poch (1 - (p : ZMod (p ^ 2)) * inv2) m * poch (1 - (p : ZMod (p ^ 2))) m) :=
    ((isUnit_factorial_zmod_sq hp (by omega)).mul hu_c).mul (isUnit_poch_one_sub_p hp hp2 hmh)
  have hden_inv := ZMod.mul_inv_of_unit _ hu_den
  have hpow_neg4 : (-4 : ZMod (p ^ 2)) ^ (h - m) = (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m := by
    have hneg4_inv : (-4 : ZMod (p ^ 2)) * (-inv4) = 1 := by linear_combination h4inv
    calc (-4 : ZMod (p ^ 2)) ^ (h - m)
        = (-4 : ZMod (p ^ 2)) ^ (h - m) * ((-4 : ZMod (p ^ 2)) * (-inv4)) ^ m := by
            rw [hneg4_inv, one_pow, mul_one]
      _ = ((-4 : ZMod (p ^ 2)) ^ (h - m) * (-4 : ZMod (p ^ 2)) ^ m) * (-inv4) ^ m := by
            rw [mul_pow]; ring
      _ = (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hmh]
  rw [hpow_neg4]
  -- Cancel the denominator and (2m)! and 4^(2m) * poch(1-p/2, m)^3!
  have hu_4 : IsUnit ((4 : ZMod (p ^ 2)) ^ (2 * m)) :=
    (isUnit_iff_exists_inv.mpr ⟨inv4, h4inv⟩).pow (2 * m)
  apply (hu_2m.mul (hu_c.pow 3 |>.mul hu_4)).mul_left_cancel
  -- Rewrite the LHS using inner_sum_mul_factorial_zmod_sq and central_choose_ratio_zmod_sq
  have hinner := inner_sum_mul_factorial_zmod_sq p hp hp2 m h2m_lt
  have hratio := central_choose_ratio_zmod_sq p hp hp2 m hmh
  have hfac_poch := factorial_mul_poch_one_sub_p_zmod_sq p hp hp2 m
  have hprod_id := prod_four_m_sub_two_p_zmod_sq p hp hp2 m hmh
  -- Relate poch(1/4-p/2, m) * poch(3/4-p/2, m) to ∏_{r=0}^{2m-1} (2r+1-2p)
  have hpoch14 : (16 : ZMod (p ^ 2)) ^ m *
      poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
      poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m =
      ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) := by
    clear hm hmh h2m_lt hu_2m hu_c hu_den hden_inv hpow_neg4 hu_4 hinner hratio hfac_poch hprod_id
    induction m with
    | zero => simp [poch]
    | succ k ihk =>
      rw [pow_succ (16 : ZMod (p ^ 2)) k, poch_succ, poch_succ, show 2 * (k + 1) = 2 * k + 2 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : (4 : ZMod (p ^ 2)) * (inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))) =
          2 * (2 * (k : ZMod (p ^ 2))) + 1 - 2 * (p : ZMod (p ^ 2)) := by
        linear_combination h4inv - 2 * (p : ZMod (p ^ 2)) * h2inv
      have h2 : (4 : ZMod (p ^ 2)) * (3 * inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))) =
          2 * (2 * (k : ZMod (p ^ 2)) + 1) + 1 - 2 * (p : ZMod (p ^ 2)) := by
        linear_combination 3 * h4inv - 2 * (p : ZMod (p ^ 2)) * h2inv
      calc (16 : ZMod (p ^ 2)) ^ k * 16 *
            (poch (inv4 - (p : ZMod (p ^ 2)) * inv2) k * (inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) *
            (poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) k * (3 * inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))))
          = ((16 : ZMod (p ^ 2)) ^ k * poch (inv4 - (p : ZMod (p ^ 2)) * inv2) k *
              poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) k) *
            ((4 : ZMod (p ^ 2)) * (inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) *
            ((4 : ZMod (p ^ 2)) * (3 * inv4 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) := by ring
        _ = (∏ r ∈ Finset.range (2 * k), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) *
            (2 * (2 * (k : ZMod (p ^ 2))) + 1 - 2 * (p : ZMod (p ^ 2))) *
            (2 * (2 * (k : ZMod (p ^ 2)) + 1) + 1 - 2 * (p : ZMod (p ^ 2))) := by
              rw [ihk, h1, h2]
        _ = _ := by push_cast; ring
  -- Relate 4^m * poch(1/2-p/2, m) * poch(1-p/2, m) to ∏_{s=0}^{2m-1} (s+1-p)
  have hpoch12 : (4 : ZMod (p ^ 2)) ^ m *
      poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
      poch (1 - (p : ZMod (p ^ 2)) * inv2) m =
      ∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) := by
    clear hm hmh h2m_lt hu_2m hu_c hu_den hden_inv hpow_neg4 hu_4 hinner hratio hfac_poch hprod_id hpoch14
    induction m with
    | zero => simp [poch]
    | succ k ihk =>
      rw [pow_succ (4 : ZMod (p ^ 2)) k, poch_succ, poch_succ, show 2 * (k + 1) = 2 * k + 2 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : (2 : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))) =
          2 * (k : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)) := by
        linear_combination (1 - (p : ZMod (p ^ 2))) * h2inv
      have h2 : (2 : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))) =
          2 * (k : ZMod (p ^ 2)) + 1 + 1 - (p : ZMod (p ^ 2)) := by
        linear_combination -(p : ZMod (p ^ 2)) * h2inv
      calc (4 : ZMod (p ^ 2)) ^ k * 4 *
            (poch (inv2 - (p : ZMod (p ^ 2)) * inv2) k * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) *
            (poch (1 - (p : ZMod (p ^ 2)) * inv2) k * (1 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2))))
          = ((4 : ZMod (p ^ 2)) ^ k * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) k *
              poch (1 - (p : ZMod (p ^ 2)) * inv2) k) *
            ((2 : ZMod (p ^ 2)) * (inv2 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) *
            ((2 : ZMod (p ^ 2)) * (1 - (p : ZMod (p ^ 2)) * inv2 + (k : ZMod (p ^ 2)))) := by ring
        _ = (∏ s ∈ Finset.range (2 * k), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
            (2 * (k : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) *
            (2 * (k : ZMod (p ^ 2)) + 1 + 1 - (p : ZMod (p ^ 2))) := by
              rw [ihk, h1, h2]
        _ = _ := by push_cast; ring
  have h16eq : (4 : ZMod (p ^ 2)) ^ (2 * m) = (16 : ZMod (p ^ 2)) ^ m := by
    rw [pow_mul]; norm_num
  have hden_eq : (m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
      poch (1 - (p : ZMod (p ^ 2))) m = poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 := by
    calc (m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (1 - (p : ZMod (p ^ 2))) m
        = ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2))) m) *
          poch (1 - (p : ZMod (p ^ 2)) * inv2) m := by ring
      _ = poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 2 *
          poch (1 - (p : ZMod (p ^ 2)) * inv2) m := by rw [hfac_poch]
      _ = poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 := by ring
  have hcube_inv : poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 *
      ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ = 1 := by
    rw [← hden_eq]; exact hden_inv
  have hratio_sq : ((p - 1 - 2 * m).choose (h - m) : ZMod (p ^ 2)) ^ 2 *
      (4 : ZMod (p ^ 2)) ^ (2 * m) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 2 =
      ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m ^ 2 := by
    have hsq := congrArg (fun z : ZMod (p ^ 2) => z ^ 2) hratio
    simp only [mul_pow, ← pow_mul, mul_comm m 2] at hsq
    linear_combination hsq
  -- Combine everything!
  have hlhs_calc :
      ((2 * m).factorial : ZMod (p ^ 2)) * (poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 * (4 : ZMod (p ^ 2)) ^ (2 * m)) *
        ((-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * ((p - 1 - 2 * m).choose (h - m) : ZMod (p ^ 2)) ^ 2 *
          ∑ t ∈ Finset.range (2 * m + 1), ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) ^ 2) =
      (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        ((∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) *
          (poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m)) := by
    calc ((2 * m).factorial : ZMod (p ^ 2)) * (poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 * (4 : ZMod (p ^ 2)) ^ (2 * m)) *
          ((-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * ((p - 1 - 2 * m).choose (h - m) : ZMod (p ^ 2)) ^ 2 *
            ∑ t ∈ Finset.range (2 * m + 1), ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) ^ 2)
        = (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
          (((p - 1 - 2 * m).choose (h - m) : ZMod (p ^ 2)) ^ 2 * (4 : ZMod (p ^ 2)) ^ (2 * m) *
            poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 2) *
          ((∑ t ∈ Finset.range (2 * m + 1), ((p - 1 - 2 * m + t).choose t : ZMod (p ^ 2)) ^ 2) *
            ((2 * m).factorial : ZMod (p ^ 2))) := by ring
      _ = (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
          (((p - 1).choose h : ZMod (p ^ 2)) ^ 2 * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m ^ 2) *
          (∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) := by
            rw [hratio_sq, hinner]
      _ = _ := by ring
  have hrhs_calc :
      ((2 * m).factorial : ZMod (p ^ 2)) * (poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 * (4 : ZMod (p ^ 2)) ^ (2 * m)) *
        ((-4 : ZMod (p ^ 2)) ^ h * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
          (poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
            poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
            ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
              poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ * (-inv4) ^ m)) =
      (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        (((2 * m).factorial : ZMod (p ^ 2)) *
          ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) := by
    calc ((2 * m).factorial : ZMod (p ^ 2)) * (poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 * (4 : ZMod (p ^ 2)) ^ (2 * m)) *
          ((-4 : ZMod (p ^ 2)) ^ h * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
            (poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
              poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
              ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
                poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ * (-inv4) ^ m))
        = (-4 : ZMod (p ^ 2)) ^ h * (-inv4) ^ m * ((p - 1).choose h : ZMod (p ^ 2)) ^ 2 *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          ((2 * m).factorial : ZMod (p ^ 2)) *
          (poch (1 - (p : ZMod (p ^ 2)) * inv2) m ^ 3 *
            ((m.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) m *
              poch (1 - (p : ZMod (p ^ 2))) m)⁻¹) *
          ((16 : ZMod (p ^ 2)) ^ m * poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
            poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m) := by rw [h16eq]; ring
      _ = _ := by rw [hcube_inv, hpoch14]; ring
  rw [hlhs_calc, hrhs_calc]
  congr 1
  -- Multiply by 4^m (a unit) and apply hpoch12 + hprod_id!
  have hu_4m : IsUnit ((4 : ZMod (p ^ 2)) ^ m) :=
    (isUnit_iff_exists_inv.mpr ⟨inv4, h4inv⟩).pow m
  apply hu_4m.mul_left_cancel
  calc (4 : ZMod (p ^ 2)) ^ m *
        ((∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) *
          (poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m * poch (1 - (p : ZMod (p ^ 2)) * inv2) m))
      = (∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) *
        ((4 : ZMod (p ^ 2)) ^ m * poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (1 - (p : ZMod (p ^ 2)) * inv2) m) := by ring
    _ = (∏ i ∈ Finset.range (2 * m), ((4 * m : ZMod (p ^ 2)) - 2 * (p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2)))) *
        (∏ s ∈ Finset.range (2 * m), ((s : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) := by rw [hpoch12]
    _ = ((2 * m).factorial : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ m *
        ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) := hprod_id
    _ = (4 : ZMod (p ^ 2)) ^ m *
        (((2 * m).factorial : ZMod (p ^ 2)) *
          ∏ r ∈ Finset.range (2 * m), (2 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2)))) := by ring

end Oeis179524Conj3
