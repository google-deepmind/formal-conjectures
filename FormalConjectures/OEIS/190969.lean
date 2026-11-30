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
# Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$

The sequence $a(n)$ satisfies the linear recurrence relation $a(n) = 5a(n-1) - 8a(n-2)$
with initial values $a(0) = 0$ and $a(1) = 1$.

*References:*
- [A190969](https://oeis.org/A190969)
- [Conjectures involving primes and quadratic forms](https://arxiv.org/abs/1211.1588)
  by *Zhi-Wei Sun*, arXiv:1211.1588 (2012)
-/

@[expose] public section

namespace OeisA190969

/--
The sequence defined by $a(0) = 0$, $a(1) = 1$, and $a(n+2) = 5a(n+1) - 8a(n)$.
-/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * a (n + 1) - 8 * a n

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 17 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 45 := by rfl

/--
The modular sum $S(p) = \sum_{k=0}^{p-1} \frac{a(4k) \binom{2k}{k}^3}{(-4096)^k}$ evaluated in
$\mathbb{Z}/p^m\mathbb{Z}$.
-/
def sMod (p m : ℕ) : ZMod (p ^ m) :=
  ∑ k ∈ Finset.range p,
    (a (4 * k) : ZMod (p ^ m)) * ((2 * k).choose k : ZMod (p ^ m)) ^ 3 *
      ((-4096 : ZMod (p ^ m)) ^ k)⁻¹

namespace Conjecture1Proof

open Polynomial Finset

/- Module 0: Small primes `p = 3, 5, 7` -/

@[category API, AMS 11]
lemma zmod_inv_pow_eq {n : ℕ} {x y : ZMod n} (h : x * y = 1) (k : ℕ) : (x ^ k)⁻¹ = y ^ k := by
  have hk : x ^ k * y ^ k = 1 := by rw [← mul_pow, h, one_pow]
  have hu : IsUnit (x ^ k) := ⟨⟨x ^ k, y ^ k, hk, by rw [mul_comm]; exact hk⟩, rfl⟩
  have h1 := ZMod.mul_inv_of_unit (x ^ k) hu
  calc (x ^ k)⁻¹ = 1 * (x ^ k)⁻¹ := (one_mul _).symm
    _ = (y ^ k * x ^ k) * (x ^ k)⁻¹ := by rw [mul_comm (y ^ k), hk]
    _ = y ^ k * (x ^ k * (x ^ k)⁻¹) := by ring
    _ = y ^ k := by rw [h1, mul_one]

@[category API, AMS 11]
lemma sMod_3 : sMod 3 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (3 ^ 2)) ^ k)⁻¹ = 8 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

@[category API, AMS 11]
lemma sMod_5 : sMod 5 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (5 ^ 2)) ^ k)⁻¹ = 19 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

@[category API, AMS 11]
lemma sMod_7 : sMod 7 2 = 0 := by
  unfold sMod
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hinv : ∀ k, ((-4096 : ZMod (7 ^ 2)) ^ k)⁻¹ = 27 ^ k := zmod_inv_pow_eq (by decide)
  simp only [hinv]
  decide

/- Module 1A: Quadratic extension `Quad7 R = R[s]/(s^2 + 7)` -/

@[ext]
structure Quad7 (R : Type*) where
  re : R
  im : R

namespace Quad7

variable {R : Type*}

instance [Zero R] : Zero (Quad7 R) := ⟨⟨0, 0⟩⟩
instance [One R] [Zero R] : One (Quad7 R) := ⟨⟨1, 0⟩⟩
instance [Add R] : Add (Quad7 R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Neg R] : Neg (Quad7 R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance [Sub R] : Sub (Quad7 R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance [CommRing R] : Mul (Quad7 R) :=
  ⟨fun x y => ⟨x.re * y.re - 7 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance [NatCast R] [Zero R] : NatCast (Quad7 R) := ⟨fun n => ⟨n, 0⟩⟩
instance [IntCast R] [Zero R] : IntCast (Quad7 R) := ⟨fun n => ⟨n, 0⟩⟩

@[category API, AMS 11, simp] lemma zero_re [Zero R] : (0 : Quad7 R).re = 0 := rfl
@[category API, AMS 11, simp] lemma zero_im [Zero R] : (0 : Quad7 R).im = 0 := rfl
@[category API, AMS 11, simp] lemma one_re [One R] [Zero R] : (1 : Quad7 R).re = 1 := rfl
@[category API, AMS 11, simp] lemma one_im [One R] [Zero R] : (1 : Quad7 R).im = 0 := rfl
@[category API, AMS 11, simp] lemma add_re [Add R] (x y : Quad7 R) : (x + y).re = x.re + y.re := rfl
@[category API, AMS 11, simp] lemma add_im [Add R] (x y : Quad7 R) : (x + y).im = x.im + y.im := rfl
@[category API, AMS 11, simp] lemma neg_re [Neg R] (x : Quad7 R) : (-x).re = -x.re := rfl
@[category API, AMS 11, simp] lemma neg_im [Neg R] (x : Quad7 R) : (-x).im = -x.im := rfl
@[category API, AMS 11, simp] lemma sub_re [Sub R] (x y : Quad7 R) : (x - y).re = x.re - y.re := rfl
@[category API, AMS 11, simp] lemma sub_im [Sub R] (x y : Quad7 R) : (x - y).im = x.im - y.im := rfl
@[category API, AMS 11, simp] lemma mul_re [CommRing R] (x y : Quad7 R) :
    (x * y).re = x.re * y.re - 7 * x.im * y.im := rfl
@[category API, AMS 11, simp] lemma mul_im [CommRing R] (x y : Quad7 R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[category API, AMS 11, simp] lemma natCast_re [NatCast R] [Zero R] (n : ℕ) : (n : Quad7 R).re = n := rfl
@[category API, AMS 11, simp] lemma natCast_im [NatCast R] [Zero R] (n : ℕ) : (n : Quad7 R).im = 0 := rfl
@[category API, AMS 11, simp] lemma intCast_re [IntCast R] [Zero R] (n : ℤ) : (n : Quad7 R).re = n := rfl
@[category API, AMS 11, simp] lemma intCast_im [IntCast R] [Zero R] (n : ℤ) : (n : Quad7 R).im = 0 := rfl

instance [CommRing R] : CommRing (Quad7 R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

def ofBase [Zero R] (r : R) : Quad7 R := ⟨r, 0⟩

@[category API, AMS 11, simp] lemma ofBase_re [Zero R] (r : R) : (ofBase r).re = r := rfl
@[category API, AMS 11, simp] lemma ofBase_im [Zero R] (r : R) : (ofBase r).im = 0 := rfl

def ofBaseHom [CommRing R] : R →+* Quad7 R where
  toFun := ofBase
  map_one' := rfl
  map_mul' x y := by ext <;> simp [ofBase]
  map_zero' := rfl
  map_add' x y := by ext <;> simp [ofBase]

@[category API, AMS 11, simp] lemma ofNat_re [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : Quad7 R)).re = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := Quad7 R), ← Nat.cast_ofNat (R := R), natCast_re]
@[category API, AMS 11, simp] lemma ofNat_im [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : Quad7 R)).im = 0 := by
  rw [← Nat.cast_ofNat (R := Quad7 R), natCast_im]

@[category API, AMS 11, simp] lemma ofBase_mul [CommRing R] (x y : R) : ofBase x * ofBase y = ofBase (x * y) := by
  ext <;> simp
@[category API, AMS 11, simp] lemma ofBase_pow [CommRing R] (x : R) (n : ℕ) : (ofBase x) ^ n = ofBase (x ^ n) := by
  change (ofBaseHom x) ^ n = ofBaseHom (x ^ n); exact (map_pow ofBaseHom x n).symm
@[category API, AMS 11, simp] lemma ofBase_neg [CommRing R] (x : R) : -ofBase x = ofBase (-x) := by ext <;> simp
@[category API, AMS 11, simp] lemma ofBase_natCast [CommRing R] (n : ℕ) : ofBase (n : R) = (n : Quad7 R) := by ext <;> simp
@[category API, AMS 11, simp] lemma ofBase_ofNat [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    ofBase (OfNat.ofNat n : R) = (OfNat.ofNat n : Quad7 R) := by ext <;> simp

def map {S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Quad7 R →+* Quad7 S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_ofNat]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def conj [CommRing R] : Quad7 R →+* Quad7 R where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

def s [CommRing R] : Quad7 R := ⟨0, 1⟩

@[category API, AMS 11, simp] lemma s_re [CommRing R] : (s : Quad7 R).re = 0 := rfl
@[category API, AMS 11, simp] lemma s_im [CommRing R] : (s : Quad7 R).im = 1 := rfl

@[category API, AMS 11]
lemma s_sq [CommRing R] : (s : Quad7 R) ^ 2 = ofBase (-7) := by
  ext <;> simp [sq, s, ofBase]

end Quad7

/- Module 1B: Legendre polynomial `P_m(u)`, Pfaff, Reflection, and Clausen identity -/

/-- `P_m(u) = ∑_{k=0}^m (-1)^k C(m,k) C(m+k,k) u^k` in `R[X]`. -/
noncomputable def legPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1), C ((-1 : R) ^ k * (m.choose k : R) * ((m + k).choose k : R)) * X ^ k

/-- `H_m(u) = ∑_{k=0}^m C(m,k) C(m+k,k) C(2k,k) (-u(1-u))^k` in `R[X]`. -/
noncomputable def clausenPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1),
    C ((m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R)) *
      (-X * (1 - X)) ^ k

/-- `h_m(w) = ∑_{k=0}^m C(m,k) C(m+k,k) C(2k,k) w^k` in `R[X]`. -/
noncomputable def clausenInner (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ k ∈ range (m + 1),
    C ((m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R)) * X ^ k

@[category API, AMS 11]
lemma legPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (legPoly R m).map f = legPoly S m := by
  unfold legPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]

@[category API, AMS 11]
lemma clausenPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (clausenPoly R m).map f = clausenPoly S m := by
  unfold clausenPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

@[category API, AMS 11]
lemma coeff_legPoly (R : Type*) [CommRing R] (m k : ℕ) :
    (legPoly R m).coeff k =
      if k ≤ m then (-1 : R) ^ k * (m.choose k : R) * ((m + k).choose k : R) else 0 := by
  unfold legPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range (m + 1)) k]
  simp

@[category API, AMS 11]
lemma coeff_clausenInner (R : Type*) [CommRing R] (m k : ℕ) :
    (clausenInner R m).coeff k =
      if k ≤ m then (m.choose k : R) * ((m + k).choose k : R) * ((2 * k).choose k : R) else 0 := by
  unfold clausenInner
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range (m + 1)) k]
  simp

@[category API, AMS 11]
lemma clausenPoly_eq_comp (R : Type*) [CommRing R] (m : ℕ) :
    clausenPoly R m = (clausenInner R m).comp (-X * (1 - X)) := by
  unfold clausenPoly clausenInner
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comp, pow_comp]

@[category API, AMS 11]
lemma natDegree_legPoly_le (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_legPoly, if_neg (by omega)]

@[category API, AMS 11]
lemma eval_zero_legPoly (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_legPoly]
  simp

/-- Exact Pfaff identity in `R[X]`: `P_m(u) = ∑_{k=0}^m C(m,k)^2 (-u)^k (1-u)^(m-k)`. -/
@[category API, AMS 11]
lemma legPoly_eq_pfaff (R : Type*) [CommRing R] (m : ℕ) :
    legPoly R m = ∑ k ∈ range (m + 1), C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k) := by
  -- Expand `(1 - X)^(m - k)` via binomial theorem and use Vandermonde (`Nat.add_choose_eq`)
  have hexp : ∀ k ∈ range (m + 1),
      C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k) =
      ∑ j ∈ range (m - k + 1),
        C ((m.choose k : R) ^ 2 * ((m - k).choose j : R)) * (-X) ^ (k + j) := by
    intro k _
    have h1 : (1 - X : R[X]) ^ (m - k) =
        ∑ j ∈ range (m - k + 1), (-X) ^ j * C (((m - k).choose j : R)) := by
      have := add_pow (-X : R[X]) (1 : R[X]) (m - k)
      rw [show (-X : R[X]) + 1 = 1 - X by ring] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [one_pow, mul_comm]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, map_mul]
    ring
  rw [Finset.sum_congr rfl hexp]
  -- Compare coefficients of `X^n` on both sides
  ext n
  rw [coeff_legPoly, finsetSum_coeff]
  simp_rw [finsetSum_coeff]
  have hterm : ∀ k j : ℕ,
      (C ((m.choose k : R) ^ 2 * ((m - k).choose j : R)) * (-X) ^ (k + j)).coeff n =
      if k + j = n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose j : R) else 0 := by
    intro k j
    rw [show (-X : R[X]) ^ (k + j) = C ((-1 : R) ^ (k + j)) * X ^ (k + j) by
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← map_pow]]
    rw [← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : k + j = n
    · rw [if_pos h.symm, if_pos h, h]; ring
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  simp_rw [hterm]
  by_cases hn : n ≤ m
  · rw [if_pos hn]
    -- Inner sum over `j` picks out `j = n - k` when `k ≤ n`
    have hinner : ∀ k ∈ range (m + 1),
        (∑ j ∈ range (m - k + 1),
          if k + j = n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose j : R) else 0) =
        if k ≤ n then (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R) else 0 := by
      intro k hk
      rw [mem_range] at hk
      by_cases hkn : k ≤ n
      · rw [if_pos hkn]
        rw [Finset.sum_eq_single (n - k)]
        · rw [if_pos (by omega)]
        · intro j _ hj; rw [if_neg (by omega)]
        · intro hmem; exfalso; apply hmem; rw [mem_range]; omega
      · rw [if_neg hkn]
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter]
    have hfilt : (range (m + 1)).filter (· ≤ n) = range (n + 1) := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
    -- Now use `C(m, k) * C(m - k, n - k) = C(m, n) * C(n, k)` and Vandermonde!
    have hstep : ∀ k ∈ range (n + 1),
        (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R) =
        (-1 : R) ^ n * (m.choose n : R) * ((m.choose k : R) * (n.choose (n - k) : R)) := by
      intro k hk
      rw [mem_range] at hk
      have hkn : k ≤ n := by omega
      have hid : m.choose k * (m - k).choose (n - k) = m.choose n * n.choose k :=
        (Nat.choose_mul (n := m) hkn).symm
      have hsym : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
      rw [hsym]
      have hcast : ((m.choose k * (m - k).choose (n - k) : ℕ) : R) =
          ((m.choose n * n.choose k : ℕ) : R) := congr_arg Nat.cast hid
      push_cast at hcast
      calc (-1 : R) ^ n * (m.choose k : R) ^ 2 * ((m - k).choose (n - k) : R)
          = (-1 : R) ^ n * (m.choose k : R) * ((m.choose k : R) * ((m - k).choose (n - k) : R)) := by ring
        _ = (-1 : R) ^ n * (m.choose k : R) * ((m.choose n : R) * (n.choose k : R)) := by rw [hcast]
        _ = (-1 : R) ^ n * (m.choose n : R) * ((m.choose k : R) * (n.choose k : R)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hvand : ∑ k ∈ range (n + 1), (m.choose k : R) * (n.choose (n - k) : R) =
        ((m + n).choose n : R) := by
      have hv := Nat.add_choose_eq m n n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j) n] at hv
      have hcast : ((∑ k ∈ range (n + 1), m.choose k * n.choose (n - k) : ℕ) : R) =
          (((m + n).choose n : ℕ) : R) := congr_arg Nat.cast hv.symm
      simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    rw [hvand]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [if_neg (by omega)]

/-- Reflection symmetry: `P_m(1 - u) = (-1)^m P_m(u)` in `R[X]`. -/
@[category API, AMS 11]
lemma legPoly_comp_one_sub (R : Type*) [CommRing R] (m : ℕ) :
    (legPoly R m).comp (1 - X) = C ((-1 : R) ^ m) * legPoly R m := by
  rw [legPoly_eq_pfaff R m, Polynomial.sum_comp]
  have h1 : ∀ k ∈ range (m + 1),
      (C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k)).comp (1 - X) =
      C ((-1 : R) ^ m) * (C ((m.choose (m - k) : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by
    intro k hk
    rw [mem_range] at hk
    have hkm : k ≤ m := by omega
    rw [mul_comp, mul_comp, C_comp, pow_comp, pow_comp, neg_comp, sub_comp, one_comp, X_comp]
    rw [show (1 : R[X]) - (1 - X) = X by ring]
    rw [show (-(1 - X) : R[X]) = C (-1 : R) * (1 - X) by simp]
    rw [mul_pow, ← map_pow]
    rw [show (X : R[X]) ^ (m - k) = C ((-1 : R) ^ (m - k)) * (-X) ^ (m - k) by
      rw [show (-X : R[X]) = C (-1 : R) * X by simp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        ← mul_pow]; simp]
    rw [Nat.choose_symm hkm]
    have hpow : (-1 : R) ^ k * (-1 : R) ^ (m - k) = (-1 : R) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    calc C ((m.choose k : R) ^ 2) * (C ((-1 : R) ^ k) * (1 - X) ^ k) *
          (C ((-1 : R) ^ (m - k)) * (-X) ^ (m - k))
        = (C ((-1 : R) ^ k) * C ((-1 : R) ^ (m - k))) *
            (C ((m.choose k : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by ring
      _ = C ((-1 : R) ^ m) *
            (C ((m.choose k : R) ^ 2) * (-X) ^ (m - k) * (1 - X) ^ k) := by
          rw [← map_mul, hpow]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_range_reflect (fun k => C ((m.choose k : R) ^ 2) * (-X) ^ k * (1 - X) ^ (m - k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have : m + 1 - 1 - k = m - k := by omega
  have h2 : m - (m - k) = k := by omega
  rw [this, h2]

/- Helper lemma for coefficients of `(a * X^2 + b * X + c) * P` -/
@[category API, AMS 11]
lemma coeff_X_mul_poly {R : Type*} [CommRing R] (P : R[X]) (k : ℕ) :
    (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ n => simp

/-- Exact 2nd-order Legendre ODE: `u(1-u) P'' + (1-2u) P' + m(m+1) P = 0`. -/
@[category API, AMS 11]
lemma legPoly_ode (m : ℕ) :
    (X * (1 - X) : ℚ[X]) * derivative (derivative (legPoly ℚ m)) +
      (1 - 2 * X) * derivative (legPoly ℚ m) +
      C ((m : ℚ) * ((m : ℚ) + 1)) * legPoly ℚ m = 0 := by
  ext k
  have h1 : ((X * (1 - X) : ℚ[X]) * derivative (derivative (legPoly ℚ m))).coeff k =
      ((k + 1 : ℚ) * (k : ℚ)) * (legPoly ℚ m).coeff (k + 1) -
      ((k : ℚ) * ((k : ℚ) - 1)) * (legPoly ℚ m).coeff k := by
    have : (X * (1 - X) : ℚ[X]) = X - X ^ 2 := by ring
    rw [this, sub_mul, coeff_sub, coeff_X_mul_poly, coeff_X_pow_mul']
    cases k with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [coeff_derivative]; ring
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.reduceLeDiff,
          coeff_derivative]
        have : j + 1 + 1 - 2 = j := by omega
        rw [this]; push_cast; ring
  have h2 : ((1 - 2 * X : ℚ[X]) * derivative (legPoly ℚ m)).coeff k =
      (k + 1 : ℚ) * (legPoly ℚ m).coeff (k + 1) -
      2 * (k : ℚ) * (legPoly ℚ m).coeff k := by
    rw [sub_mul, one_mul, coeff_sub, show (2 : ℚ[X]) * X * derivative (legPoly ℚ m) =
        C 2 * (X * derivative (legPoly ℚ m)) by simp [map_ofNat]; ring, coeff_C_mul, coeff_X_mul_poly]
    cases k with
    | zero => simp [coeff_derivative]
    | succ n => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, coeff_derivative]; push_cast; ring
  simp only [coeff_add, coeff_C_mul, coeff_zero, h1, h2]
  set c := fun j => (legPoly ℚ m).coeff j
  have hcomb : ((k + 1 : ℚ) ^ 2) * c (k + 1) =
      ((k : ℚ) * ((k : ℚ) + 1) - (m : ℚ) * ((m : ℚ) + 1)) * c k := by
    by_cases hk : k + 1 ≤ m
    · have hk0 : k ≤ m := by omega
      simp only [c, coeff_legPoly, if_pos hk, if_pos hk0]
      have hch1 : ((m.choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
          (m.choose k : ℚ) * ((m : ℚ) - (k : ℚ)) := by
        have := Nat.choose_succ_right_eq m k
        have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℚ) =
            ((m.choose k * (m - k) : ℕ) : ℚ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk0] at hcast
        push_cast at hcast ⊢; linarith
      have hch2 : (((m + (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
          (((m + k).choose k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) := by
        have := Nat.add_one_mul_choose_eq (m + k) k
        have hcast : (((m + k + 1) * (m + k).choose k : ℕ) : ℚ) =
            ((((m + k + 1).choose (k + 1)) * (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        have heq : m + (k + 1) = m + k + 1 := by omega
        rw [heq]; push_cast at hcast ⊢; linarith
      calc ((k + 1 : ℚ) ^ 2) * ((-1 : ℚ) ^ (k + 1) * (m.choose (k + 1) : ℚ) *
              ((m + (k + 1)).choose (k + 1) : ℚ))
          = (-1 : ℚ) ^ (k + 1) * ((m.choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
              (((m + (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (k + 1) * ((m.choose k : ℚ) * ((m : ℚ) - (k : ℚ))) *
              (((m + k).choose k : ℚ) * ((m : ℚ) + (k : ℚ) + 1)) := by rw [hch1, hch2]
        _ = ((k : ℚ) * ((k : ℚ) + 1) - (m : ℚ) * ((m : ℚ) + 1)) *
              ((-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ)) := by
            rw [pow_succ]; ring
    · by_cases hk0 : k ≤ m
      · have hkm : k = m := by omega
        subst hkm
        simp only [c, coeff_legPoly, if_neg (by omega : ¬ (k + 1 ≤ k)), if_pos le_rfl]
        ring
      · simp only [c, coeff_legPoly, if_neg hk, if_neg hk0]; ring
  linear_combination hcomb

/-- Exact 3rd-order Clausen ODE operator on `ℚ[X]`. -/
noncomputable def clausenOp (m : ℕ) (y : ℚ[X]) : ℚ[X] :=
  let lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  let w : ℚ[X] := X * (1 - X)
  let o2u : ℚ[X] := 1 - 2 * X
  w ^ 2 * derivative (derivative (derivative y)) +
    3 * w * o2u * derivative (derivative y) +
    (1 + C (4 * lam - 6) * w) * derivative y +
    C (2 * lam) * o2u * y

@[category API, AMS 11]
lemma clausenOp_sub (m : ℕ) (y₁ y₂ : ℚ[X]) :
    clausenOp m (y₁ - y₂) = clausenOp m y₁ - clausenOp m y₂ := by
  unfold clausenOp
  simp only [map_sub]
  ring

/-- `P_m(u)^2` satisfies the 3rd-order Clausen ODE. -/
@[category API, AMS 11]
lemma clausenOp_legPoly_sq (m : ℕ) : clausenOp m (legPoly ℚ m ^ 2) = 0 := by
  set P := legPoly ℚ m
  set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  set w : ℚ[X] := X * (1 - X)
  set o2u : ℚ[X] := 1 - 2 * X
  have hode : w * derivative (derivative P) + o2u * derivative P + C lam * P = 0 :=
    legPoly_ode m
  have hw' : derivative w = o2u := by
    simp only [w, o2u, derivative_mul, derivative_X, derivative_sub, derivative_one]
    ring
  have ho2u' : derivative o2u = -2 := by
    simp only [o2u, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_X]
    ring
  have hode' : w * derivative (derivative (derivative P)) +
      2 * o2u * derivative (derivative P) + (C lam - 2) * derivative P = 0 := by
    have := congr_arg derivative hode
    simp only [map_zero, map_add, derivative_mul, derivative_C, zero_mul, zero_add, hw', ho2u'] at this
    linear_combination this
  have hy1 : derivative (P ^ 2) = 2 * P * derivative P := by
    rw [derivative_pow]; simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
  have hy2 : derivative (derivative (P ^ 2)) =
      2 * (derivative P) ^ 2 + 2 * P * derivative (derivative P) := by
    rw [hy1]; simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add]; ring
  have hy3 : derivative (derivative (derivative (P ^ 2))) =
      6 * derivative P * derivative (derivative P) +
      2 * P * derivative (derivative (derivative P)) := by
    rw [hy2]
    simp only [map_add, derivative_mul, derivative_pow, derivative_ofNat, zero_mul, zero_add,
      Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  unfold clausenOp
  dsimp only
  rw [hy3, hy2, hy1]
  have hsq : o2u ^ 2 = 1 - 4 * w := by simp only [w, o2u]; ring
  have hC : (C (4 * lam - 6) : ℚ[X]) = 4 * C lam - 6 := by simp [map_sub, map_mul, map_ofNat]
  have hC2 : (C (2 * lam) : ℚ[X]) = 2 * C lam := by simp [map_mul, map_ofNat]
  rw [hC, hC2]
  linear_combination
    (2 * w * P) * hode'
    + (6 * w * derivative P + 2 * o2u * P) * hode
    - (2 * derivative P * P) * hsq

/-- The inner polynomial `h_m(w)` satisfies the compact 3rd-order hypergeometric ODE. -/
@[category API, AMS 11]
lemma clausenInner_ode (m : ℕ) :
    let lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
    let h := clausenInner ℚ m
    X ^ 2 * (1 + 4 * X) * derivative (derivative (derivative h)) +
      3 * X * (1 + 6 * X) * derivative (derivative h) +
      (1 + C (12 - 4 * lam) * X) * derivative h -
      C (2 * lam) * h = 0 := by
  intro lam h
  ext k
  have hX1 : ∀ P : ℚ[X], (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
    intro P; cases k with | zero => simp | succ n => simp
  have hX2 : ∀ P : ℚ[X], (X ^ 2 * P).coeff k = if 2 ≤ k then P.coeff (k - 2) else 0 := by
    intro P; rw [coeff_X_pow_mul']
  have hX3 : ∀ P : ℚ[X], (X ^ 3 * P).coeff k = if 3 ≤ k then P.coeff (k - 3) else 0 := by
    intro P; rw [coeff_X_pow_mul']
  have hd1 : ∀ j, (derivative h).coeff j = (j + 1 : ℚ) * h.coeff (j + 1) := fun j => by
    rw [coeff_derivative]; ring
  have hd2 : ∀ j, (derivative (derivative h)).coeff j =
      (j + 2 : ℚ) * (j + 1 : ℚ) * h.coeff (j + 2) := fun j => by
    rw [coeff_derivative, coeff_derivative]; push_cast; ring
  have hd3 : ∀ j, (derivative (derivative (derivative h))).coeff j =
      (j + 3 : ℚ) * (j + 2 : ℚ) * (j + 1 : ℚ) * h.coeff (j + 3) := fun j => by
    rw [coeff_derivative, coeff_derivative, coeff_derivative]; push_cast; ring
  have hexp :
      X ^ 2 * (1 + 4 * X) * derivative (derivative (derivative h)) +
        3 * X * (1 + 6 * X) * derivative (derivative h) +
        (1 + C (12 - 4 * lam) * X) * derivative h - C (2 * lam) * h =
      (X ^ 2 * derivative (derivative (derivative h)) +
        C 3 * (X * derivative (derivative h)) + derivative h) +
      (C 4 * (X ^ 3 * derivative (derivative (derivative h))) +
        C 18 * (X ^ 2 * derivative (derivative h)) +
        C (12 - 4 * lam) * (X * derivative h) - C (2 * lam) * h) := by
    simp only [map_ofNat]; ring
  rw [hexp]
  have hA : (X ^ 2 * derivative (derivative (derivative h)) +
      C 3 * (X * derivative (derivative h)) + derivative h).coeff k =
      ((k + 1 : ℚ) ^ 3) * h.coeff (k + 1) := by
    simp only [coeff_add, coeff_C_mul, hX2, hX1, hd1, hd2, hd3]
    rcases k with _ | _ | j
    · simp
    · simp; ring
    · simp only [Nat.reduceLeDiff, ↓reduceIte,
        show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
      push_cast; ring
  have hB : (C 4 * (X ^ 3 * derivative (derivative (derivative h))) +
      C 18 * (X ^ 2 * derivative (derivative h)) +
      C (12 - 4 * lam) * (X * derivative h) - C (2 * lam) * h).coeff k =
      2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) * h.coeff k := by
    simp only [coeff_sub, coeff_add, coeff_C_mul, hX3, hX2, hX1, hd1, hd2, hd3]
    rcases k with _ | _ | _ | j
    · simp
    · simp; ring
    · simp; ring
    · simp only [Nat.reduceLeDiff, ↓reduceIte,
        show j + 3 - 3 = j by omega, show j + 3 - 2 = j + 1 by omega,
        show j + 3 - 1 = j + 2 by omega]
      push_cast; ring
  rw [coeff_add, hA, hB, coeff_zero]
  -- Binomial ratio for `h.coeff k = C(m,k) C(m+k,k) C(2k,k)`
  by_cases hk : k + 1 ≤ m
  · have hk0 : k ≤ m := by omega
    simp only [h, coeff_clausenInner, if_pos hk, if_pos hk0]
    have hch1 : ((m.choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (m.choose k : ℚ) * ((m : ℚ) - (k : ℚ)) := by
      have := Nat.choose_succ_right_eq m k
      have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℚ) =
          ((m.choose k * (m - k) : ℕ) : ℚ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk0] at hcast
      push_cast at hcast ⊢; linarith
    have hch2 : (((m + (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (((m + k).choose k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) := by
      have := Nat.add_one_mul_choose_eq (m + k) k
      have hcast : (((m + k + 1) * (m + k).choose k : ℕ) : ℚ) =
          ((((m + k + 1).choose (k + 1)) * (k + 1) : ℕ) : ℚ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul] at hcast
      rw [show m + (k + 1) = m + k + 1 by omega]; push_cast at hcast ⊢; linarith
    have hch3 : (((2 * (k + 1)).choose (k + 1) : ℚ)) * (k + 1 : ℚ) =
        (((2 * k).choose k : ℚ)) * (2 * (2 * (k : ℚ) + 1)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      -- (2k+2) * C(2k+1, k) = C(2k+2, k+1) * (k+1)
      have h2 := Nat.choose_succ_right_eq (2 * k + 1) k
      -- C(2k+1, k+1) * (k+1) = C(2k+1, k) * (k+1)
      have h3 := Nat.add_one_mul_choose_eq (2 * k) k
      -- (2k+1) * C(2k, k) = C(2k+1, k+1) * (k+1)
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1; omega
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have hstep1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; exact h1.symm
        have hstep2 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
          rw [← hsym]; exact h3.symm
        have hk1 : k + 1 ≠ 0 := by omega
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
        calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1)
            = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by rw [hstep1]; ring
          _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [hstep2]
          _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
      have hcast : (((2 * (k + 1)).choose (k + 1) * (k + 1) : ℕ) : ℚ) =
          ((2 * (2 * k + 1) * (2 * k).choose k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    calc ((k + 1 : ℚ) ^ 3) * ((m.choose (k + 1) : ℚ) * ((m + (k + 1)).choose (k + 1) : ℚ) *
            ((2 * (k + 1)).choose (k + 1) : ℚ)) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ))
        = ((m.choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
            (((m + (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) *
            (((2 * (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ)) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by ring
      _ = ((m.choose k : ℚ) * ((m : ℚ) - (k : ℚ))) *
            (((m + k).choose k : ℚ) * ((m : ℚ) + (k : ℚ) + 1)) *
            (((2 * k).choose k : ℚ) * (2 * (2 * (k : ℚ) + 1))) +
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - lam) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by
          rw [hch1, hch2, hch3]
      _ = 0 := by simp only [lam]; ring
  · by_cases hk0 : k ≤ m
    · have hkm : k = m := by omega
      subst hkm
      simp only [h, coeff_clausenInner, if_neg (by omega : ¬ (k + 1 ≤ k)), if_pos le_rfl, lam]
      ring
    · simp only [h, coeff_clausenInner, if_neg hk, if_neg hk0]; ring

/-- `clausenPoly ℚ m` satisfies the 3rd-order Clausen ODE. -/
@[category API, AMS 11]
lemma clausenOp_clausenPoly (m : ℕ) : clausenOp m (clausenPoly ℚ m) = 0 := by
  rw [clausenPoly_eq_comp]
  set h := clausenInner ℚ m
  set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
  set u1u : ℚ[X] := X * (1 - X)
  set w : ℚ[X] := -X * (1 - X)
  set o2u : ℚ[X] := 1 - 2 * X
  have hw_eq : w = -u1u := by simp only [w, u1u]; ring
  have hw' : derivative w = -o2u := by
    simp only [w, o2u, derivative_mul, derivative_neg, derivative_X, derivative_sub, derivative_one]
    ring
  have ho2u' : derivative o2u = -2 := by
    simp only [o2u, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_X]
    ring
  have ho2u_sq : o2u ^ 2 = 1 + 4 * w := by simp only [w, o2u]; ring
  have h1 : derivative (h.comp w) = (derivative h).comp w * (-o2u) := by
    rw [derivative_comp, hw']; ring
  have h2 : derivative (derivative (h.comp w)) =
      (derivative (derivative h)).comp w * (1 + 4 * w) + 2 * (derivative h).comp w := by
    rw [h1, derivative_mul, derivative_comp, hw', map_neg, ho2u']
    linear_combination (derivative (derivative h)).comp w * ho2u_sq
  have h3 : derivative (derivative (derivative (h.comp w))) =
      (-o2u) * ((derivative (derivative (derivative h))).comp w * (1 + 4 * w) +
        6 * (derivative (derivative h)).comp w) := by
    rw [h2, map_add, derivative_mul, derivative_comp, hw', derivative_mul, derivative_ofNat,
      zero_mul, zero_add, derivative_comp, hw', map_add, derivative_one, zero_add,
      derivative_mul, derivative_ofNat, zero_mul, zero_add, hw']
    ring
  have hinner := congr_arg (fun P : ℚ[X] => P.comp w) (clausenInner_ode m)
  simp only [zero_comp, sub_comp, add_comp, mul_comp, pow_comp, C_comp, one_comp, X_comp,
    ofNat_comp] at hinner
  unfold clausenOp
  dsimp only
  change u1u ^ 2 * derivative (derivative (derivative (h.comp w))) +
      3 * u1u * o2u * derivative (derivative (h.comp w)) +
      (1 + C (4 * lam - 6) * u1u) * derivative (h.comp w) +
      C (2 * lam) * o2u * h.comp w = 0
  rw [h3, h2, h1]
  have hC1 : (C (4 * lam - 6) : ℚ[X]) = 4 * C lam - 6 := by simp [map_sub, map_mul, map_ofNat]
  have hC2 : (C (12 - 4 * lam) : ℚ[X]) = 12 - 4 * C lam := by simp [map_sub, map_mul, map_ofNat]
  have hC3 : (C (2 * lam) : ℚ[X]) = 2 * C lam := by simp [map_mul, map_ofNat]
  rw [hC2, hC3] at hinner
  rw [hC1, hC3]
  have hu1u : u1u = -w := by rw [hw_eq]; ring
  rw [hu1u]
  linear_combination (-o2u) * hinner

/-- Uniqueness for the 3rd-order Clausen ODE over `ℚ`: if `D(0) = 0` then `D = 0`. -/
@[category API, AMS 11]
lemma clausenOp_unique (m : ℕ) (D : ℚ[X]) (hode : clausenOp m D = 0) (h0 : D.coeff 0 = 0) :
    D = 0 := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simpa using h0
    | succ n =>
      have hcoeff := congr_arg (fun P : ℚ[X] => P.coeff n) hode
      rw [coeff_zero] at hcoeff
      set lam : ℚ := (m : ℚ) * ((m : ℚ) + 1)
      have hlow : ∀ j ≤ n, D.coeff j = 0 := fun j hj => by
        simpa using ih j (by omega)
      have hd1 : ∀ j ≤ n, (derivative D).coeff j = if j = n then (n + 1 : ℚ) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative]
        split_ifs with hjn
        · subst hjn; ring
        · rw [hlow (j + 1) (by omega)]; ring
      have hd2 : ∀ j, j + 1 ≤ n → (derivative (derivative D)).coeff j =
          if j + 1 = n then (n + 1 : ℚ) * (n : ℚ) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative, coeff_derivative]
        split_ifs with hjn
        · have hj1 : j + 1 + 1 = n + 1 := by omega
          have hjq : (j : ℚ) + 1 = n := by exact_mod_cast hjn
          rw [hj1]; push_cast; rw [hjq]; ring
        · rw [hlow (j + 2) (by omega)]; ring
      have hd3 : ∀ j, j + 2 ≤ n → (derivative (derivative (derivative D))).coeff j =
          if j + 2 = n then (n + 1 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * D.coeff (n + 1) else 0 := by
        intro j hj
        rw [coeff_derivative, coeff_derivative, coeff_derivative]
        split_ifs with hjn
        · have hj1 : j + 1 + 1 + 1 = n + 1 := by omega
          have hjq : (j : ℚ) = (n : ℚ) - 2 := by
            have : (j : ℚ) + 2 = n := by exact_mod_cast hjn
            linarith
          rw [hj1]; push_cast; rw [hjq]; ring
        · rw [hlow (j + 3) (by omega)]; ring
      have hX : ∀ (r : ℕ) (P : ℚ[X]), (X ^ r * P).coeff n = if r ≤ n then P.coeff (n - r) else 0 :=
        fun r P => coeff_X_pow_mul' P r n
      have hexp : clausenOp m D =
          (X ^ 2 - C 2 * X ^ 3 + X ^ 4) * derivative (derivative (derivative D)) +
          (C 3 * X - C 9 * X ^ 2 + C 6 * X ^ 3) * derivative (derivative D) +
          (1 + C (4 * lam - 6) * X - C (4 * lam - 6) * X ^ 2) * derivative D +
          (C (2 * lam) - C (4 * lam) * X) * D := by
        unfold clausenOp
        have hc4l : (C (4 * lam) : ℚ[X]) = 2 * C (2 * lam) := by simp [map_mul, map_ofNat]; ring
        simp only [map_ofNat]
        rw [hc4l]; ring
      rw [hexp] at hcoeff
      have ht3 : ((X ^ 2 - C 2 * X ^ 3 + X ^ 4) * derivative (derivative (derivative D))).coeff n =
          (n + 1 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * D.coeff (n + 1) := by
        rw [add_mul, sub_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul, hX 2, hX 3, hX 4]
        rcases n with _ | _ | j
        · simp
        · simp
        · have h2 : 2 ≤ j + 2 := by omega
          rw [if_pos h2, hd3 (j + 2 - 2) (by omega), if_pos (by omega)]
          have h3 : (if 3 ≤ j + 2 then (derivative (derivative (derivative D))).coeff (j + 2 - 3) else 0) = 0 := by
            split_ifs with h
            · rw [hd3 (j + 2 - 3) (by omega), if_neg (by omega)]
            · rfl
          have h4 : (if 4 ≤ j + 2 then (derivative (derivative (derivative D))).coeff (j + 2 - 4) else 0) = 0 := by
            split_ifs with h
            · rw [hd3 (j + 2 - 4) (by omega), if_neg (by omega)]
            · rfl
          rw [h3, h4]; ring
      have ht2 : ((C 3 * X - C 9 * X ^ 2 + C 6 * X ^ 3) * derivative (derivative D)).coeff n =
          3 * (n + 1 : ℚ) * (n : ℚ) * D.coeff (n + 1) := by
        rw [add_mul, sub_mul, coeff_add, coeff_sub, mul_assoc, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * derivative (derivative D) = X ^ 1 * derivative (derivative D) by simp,
          hX 1, hX 2, hX 3]
        rcases n with _ | j
        · simp
        · rw [if_pos (by omega : 1 ≤ j + 1), hd2 (j + 1 - 1) (by omega), if_pos (by omega)]
          have h2 : (if 2 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 2) else 0) = 0 := by
            split_ifs with h
            · rw [hd2 (j + 1 - 2) (by omega), if_neg (by omega)]
            · rfl
          have h3 : (if 3 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 3) else 0) = 0 := by
            split_ifs with h
            · rw [hd2 (j + 1 - 3) (by omega), if_neg (by omega)]
            · rfl
          rw [h2, h3]; ring
      have ht1 : ((1 + C (4 * lam - 6) * X - C (4 * lam - 6) * X ^ 2) * derivative D).coeff n =
          (n + 1 : ℚ) * D.coeff (n + 1) := by
        rw [sub_mul, add_mul, one_mul, coeff_sub, coeff_add, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * derivative D = X ^ 1 * derivative D by simp,
          hX 1, hX 2, hd1 n le_rfl, if_pos rfl]
        have h1 : (if 1 ≤ n then (derivative D).coeff (n - 1) else 0) = 0 := by
          split_ifs with h
          · rw [hd1 (n - 1) (by omega), if_neg (by omega)]
          · rfl
        have h2 : (if 2 ≤ n then (derivative D).coeff (n - 2) else 0) = 0 := by
          split_ifs with h
          · rw [hd1 (n - 2) (by omega), if_neg (by omega)]
          · rfl
        rw [h1, h2]; ring
      have ht0 : ((C (2 * lam) - C (4 * lam) * X) * D).coeff n = 0 := by
        rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul,
          show (X : ℚ[X]) * D = X ^ 1 * D by simp, hX 1, hlow n le_rfl]
        split_ifs with h
        · rw [hlow (n - 1) (by omega)]; ring
        · ring
      simp only [coeff_add, ht3, ht2, ht1, ht0] at hcoeff
      have hne : ((n + 1 : ℚ) ^ 3) ≠ 0 := by positivity
      have : ((n + 1 : ℚ) ^ 3) * D.coeff (n + 1) = 0 := by linarith
      simpa using (mul_eq_zero.mp this).resolve_left hne

/-- Exact Clausen polynomial identity in `ℚ[X]`: `P_m(u)^2 = H_m(u)`. -/
@[category API, AMS 11]
lemma clausen_identity_rat (m : ℕ) : legPoly ℚ m ^ 2 = clausenPoly ℚ m := by
  have hdiff : legPoly ℚ m ^ 2 - clausenPoly ℚ m = 0 := by
    apply clausenOp_unique m
    · rw [clausenOp_sub, clausenOp_legPoly_sq, clausenOp_clausenPoly, sub_self]
    · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow,
        eval_zero_legPoly, clausenPoly_eq_comp, eval_comp]
      have h0 : (-X * (1 - X) : ℚ[X]).eval 0 = 0 := by simp
      rw [h0, ← coeff_zero_eq_eval_zero, coeff_clausenInner]
      simp
  exact sub_eq_zero.mp hdiff

/-- Exact Clausen polynomial identity in ANY `CommRing R`! -/
@[category API, AMS 11]
lemma clausen_identity (R : Type*) [CommRing R] (m : ℕ) :
    legPoly R m ^ 2 = clausenPoly R m := by
  -- Lift from `ℤ[X]` via `ℤ ↪ ℚ`!
  have hz : legPoly ℤ m ^ 2 = clausenPoly ℤ m := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, legPoly_map, clausenPoly_map]
    exact clausen_identity_rat m
  have hR := congr_arg (Polynomial.map (Int.castRingHom R)) hz
  rw [Polynomial.map_pow, legPoly_map, clausenPoly_map] at hR
  exact hR

/- Module 1C: Reduction of `sMod p 2` to `P_m(u_1)^2 - P_m(u_2)^2` in `Quad7 (ZMod (p^2))` -/

@[category API, AMS 11]
lemma binet_a {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (n : ℕ) :
    let inv2 : R := ↑h2.unit⁻¹
    let α : Quad7 R := ⟨5 * inv2, inv2⟩
    let β : Quad7 R := ⟨5 * inv2, -inv2⟩
    Quad7.ofBase (a n : R) * Quad7.s = α ^ n - β ^ n := by
  intro inv2 α β
  have h2inv : (2 : R) * inv2 = 1 := h2.mul_val_inv
  have hsum : α + β = Quad7.ofBase (5 : R) := by
    ext
    · simp only [α, β, Quad7.add_re, Quad7.ofBase_re]
      linear_combination 5 * h2inv
    · simp [α, β]
  have hprod : α * β = Quad7.ofBase (8 : R) := by
    ext
    · simp only [α, β, Quad7.mul_re, Quad7.ofBase_re]
      linear_combination (8 + 16 * inv2) * h2inv
    · simp [α, β]; ring
  have hrec : ∀ k, Quad7.ofBase (a k : R) * Quad7.s = α ^ k - β ^ k ∧
      Quad7.ofBase (a (k + 1) : R) * Quad7.s = α ^ (k + 1) - β ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · ext <;> simp [a]
      · ext
        · simp [a, α, β]
        · simp only [a, Int.cast_one, Quad7.mul_im, Quad7.ofBase_re, Quad7.ofBase_im,
            Quad7.s_re, Quad7.s_im, zero_add, pow_one, Quad7.sub_im, α, β]
          linear_combination -h2inv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have ha : (a (k + 2) : R) = 5 * (a (k + 1) : R) - 8 * (a k : R) := by
        simp [a]
      have hof : Quad7.ofBase (a (k + 2) : R) =
          Quad7.ofBase (5 : R) * Quad7.ofBase (a (k + 1) : R) -
          Quad7.ofBase (8 : R) * Quad7.ofBase (a k : R) := by
        rw [ha]; ext <;> simp
      rw [hof, sub_mul, mul_assoc, mul_assoc, ih.2, ih.1, ← hsum, ← hprod]
      ring
  exact (hrec n).1

@[category API, AMS 11]
lemma prime_dvd_centralBinom_of_gt {p k : ℕ} (hp : p.Prime) (hk1 : p / 2 < k) (hk2 : k < p) :
    p ∣ (2 * k).choose k := by
  have h1 : p ≤ 2 * k := by omega
  have h2 : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  have h3 : p ∣ (2 * k).factorial := by
    rw [hp.dvd_factorial]; exact h1
  have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hfac
  have hdvd : p ∣ (2 * k).choose k * k.factorial * k.factorial := by
    rw [hfac]; exact h3
  rcases hp.dvd_mul.mp hdvd with h | h
  · rcases hp.dvd_mul.mp h with h' | h'
    · exact h'
    · exact absurd h' h2
  · exact absurd h h2

/-- Key binomial congruence mod `p^2`:
    `(-1)^k C(m,k) C(m+k,k) * 16^k ≡ C(2k,k)^2 (mod p^2)` for `p = 2m + 1` and `k ≤ m`. -/
@[category API, AMS 11]
lemma binom_congr_mod_sq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ (p - 1) / 2) :
    let m := (p - 1) / 2
    ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2))) *
      (16 : ZMod (p ^ 2)) ^ k = ((2 * k).choose k : ZMod (p ^ 2)) ^ 2 := by
  intro m
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  -- Prove by multiplying both sides by `(k!)^2` (which is a unit in `ZMod (p^2)` since `k < p`)!
  have hkf_cop : Nat.Coprime (k.factorial ^ 2) (p ^ 2) := by
    apply Nat.Coprime.pow
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  have hkf_unit : IsUnit ((k.factorial : ZMod (p ^ 2)) ^ 2) := by
    rw [← Nat.cast_pow]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hkf_cop
  apply hkf_unit.mul_right_cancel
  -- Express both sides as products over `j ∈ range k`!
  have hL : ∀ n ≤ m,
      ((m.choose n : ℤ) * ((m + n).choose n : ℤ) * (n.factorial : ℤ) ^ 2) * (-4 : ℤ) ^ n =
      ∏ j ∈ range n, ((2 * (j : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn0 : n ≤ m := by omega
      have hch1 : (m.choose (n + 1) : ℤ) * (n + 1 : ℤ) = (m.choose n : ℤ) * ((m : ℤ) - n) := by
        have := Nat.choose_succ_right_eq m n
        have hcast : ((m.choose (n + 1) * (n + 1) : ℕ) : ℤ) =
            ((m.choose n * (m - n) : ℕ) : ℤ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn0] at hcast
        push_cast at hcast ⊢; linarith
      have hch2 : ((m + (n + 1)).choose (n + 1) : ℤ) * (n + 1 : ℤ) =
          ((m + n).choose n : ℤ) * ((m : ℤ) + n + 1) := by
        have := Nat.add_one_mul_choose_eq (m + n) n
        have hcast : (((m + n + 1) * (m + n).choose n : ℕ) : ℤ) =
            ((((m + n + 1).choose (n + 1)) * (n + 1) : ℕ) : ℤ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        rw [show m + (n + 1) = m + n + 1 by omega]; push_cast at hcast ⊢; linarith
      rw [Finset.prod_range_succ, ← ih hn0, Nat.factorial_succ, pow_succ (-4 : ℤ) n]
      have hpz : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hp_odd.symm
      calc ((m.choose (n + 1) : ℤ) * ((m + (n + 1)).choose (n + 1) : ℤ) *
              (((n + 1) * n.factorial : ℕ) : ℤ) ^ 2) * ((-4 : ℤ) ^ n * -4)
          = ((m.choose (n + 1) : ℤ) * (n + 1 : ℤ)) *
              (((m + (n + 1)).choose (n + 1) : ℤ) * (n + 1 : ℤ)) *
              (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n * (-4) := by push_cast; ring
        _ = ((m.choose n : ℤ) * ((m : ℤ) - n)) *
              (((m + n).choose n : ℤ) * ((m : ℤ) + n + 1)) *
              (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n * (-4) := by rw [hch1, hch2]
        _ = (m.choose n : ℤ) * ((m + n).choose n : ℤ) * (n.factorial : ℤ) ^ 2 * (-4 : ℤ) ^ n *
              ((2 * (n : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) := by rw [hpz]; ring
  have hR : ∀ n,
      ((2 * n).choose n : ℤ) * (n.factorial : ℤ) = 2 ^ n * ∏ j ∈ range n, (2 * (j : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnat : (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
        have h1 := Nat.add_one_mul_choose_eq (2 * n + 1) n
        have h3 := Nat.add_one_mul_choose_eq (2 * n) n
        have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
          rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]; congr 1; omega
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
        have hs1 : (2 * (n + 1)).choose (n + 1) * (n + 1) = (2 * n + 2) * (2 * n + 1).choose n := by
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; exact h1.symm
        have hs2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
          rw [← hsym]; exact h3.symm
        calc (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1)
            = (2 * n + 2) * ((2 * n + 1).choose n * (n + 1)) := by rw [hs1]; ring
          _ = (2 * n + 2) * ((2 * n + 1) * (2 * n).choose n) := by rw [hs2]
          _ = 2 * (2 * n + 1) * (2 * n).choose n * (n + 1) := by ring
      have hcast : (((2 * (n + 1)).choose (n + 1) * (n + 1) : ℕ) : ℤ) =
          ((2 * (2 * n + 1) * (2 * n).choose n : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
      calc ((2 * (n + 1)).choose (n + 1) : ℤ) * (((n + 1) * n.factorial : ℕ) : ℤ)
          = (((2 * (n + 1)).choose (n + 1) * (n + 1) : ℕ) : ℤ) * (n.factorial : ℤ) := by
            push_cast; ring
        _ = ((2 * (2 * n + 1) * (2 * n).choose n : ℕ) : ℤ) * (n.factorial : ℤ) := by rw [hcast]
        _ = 2 * (2 * (n : ℤ) + 1) * (((2 * n).choose n : ℤ) * (n.factorial : ℤ)) := by
            push_cast; ring
        _ = 2 * (2 * (n : ℤ) + 1) * (2 ^ n * ∏ j ∈ range n, (2 * (j : ℤ) + 1)) := by rw [ih]
        _ = 2 ^ n * 2 * ((∏ j ∈ range n, (2 * (j : ℤ) + 1)) * (2 * (n : ℤ) + 1)) := by ring
  have hLz := congr_arg (Int.cast : ℤ → ZMod (p ^ 2)) (hL k hk)
  have hRz := congr_arg (Int.cast : ℤ → ZMod (p ^ 2)) (hR k)
  push_cast at hLz hRz
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hprod_eq :
      ∏ j ∈ range k, ((2 * (j : ZMod (p ^ 2)) + 1) ^ 2 - (p : ZMod (p ^ 2)) ^ 2) =
      (∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hp2_zero, sub_zero]
  rw [hprod_eq] at hLz
  have h16 : (16 : ZMod (p ^ 2)) ^ k = (-4 : ZMod (p ^ 2)) ^ k * (-4 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have hm4 : (-4 : ZMod (p ^ 2)) ^ k = (-1 : ZMod (p ^ 2)) ^ k * (4 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have h4 : (4 : ZMod (p ^ 2)) ^ k = (2 : ZMod (p ^ 2)) ^ k * (2 : ZMod (p ^ 2)) ^ k := by
    rw [← mul_pow]; norm_num
  have hsq1 : ((-1 : ZMod (p ^ 2)) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc (-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
        (16 : ZMod (p ^ 2)) ^ k * (k.factorial : ZMod (p ^ 2)) ^ 2
      = ((-1 : ZMod (p ^ 2)) ^ k) ^ 2 * ((4 : ZMod (p ^ 2)) ^ k *
          ((m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
            (k.factorial : ZMod (p ^ 2)) ^ 2 * (-4 : ZMod (p ^ 2)) ^ k)) := by
        rw [h16, hm4]; ring
    _ = (4 : ZMod (p ^ 2)) ^ k * (∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
        rw [hsq1, one_mul, hLz]
    _ = ((2 : ZMod (p ^ 2)) ^ k * ∏ j ∈ range k, (2 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := by
        rw [h4]; ring
    _ = (((2 * k).choose k : ZMod (p ^ 2)) * (k.factorial : ZMod (p ^ 2))) ^ 2 := by rw [hRz]
    _ = ((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * (k.factorial : ZMod (p ^ 2)) ^ 2 := by ring

/-- Master reduction mod `p^2`: for any odd prime `p`,
    `sMod p 2 * s = P_m(u_1)^2 - P_m(u_2)^2` in `Quad7 (ZMod (p^2))`. -/
@[category API, AMS 11]
lemma sMod_mul_s_eq_legPoly_sq_diff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
    let u₁ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, -3 * inv32⟩
    let u₂ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, 3 * inv32⟩
    Quad7.ofBase (sMod p 2) * Quad7.s =
      (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 -
      (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 := by
  intro m inv32 u₁ u₂
  have h2cop : Nat.Coprime 2 (p ^ 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right 2
  have h2u : IsUnit (2 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr h2cop
  have h2inv : (2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit 2 h2u
  have h32u : IsUnit (32 : ZMod (p ^ 2)) := by
    have : (32 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 5 := by norm_num
    rw [this]; exact h2u.pow 5
  have h32inv : (32 : ZMod (p ^ 2)) * inv32 = 1 := ZMod.mul_inv_of_unit 32 h32u
  have h4096u : IsUnit (-4096 : ZMod (p ^ 2)) := by
    have : (-4096 : ZMod (p ^ 2)) = -(2 : ZMod (p ^ 2)) ^ 12 := by norm_num
    rw [this]; exact (h2u.pow 12).neg
  have h4096inv : (-4096 : ZMod (p ^ 2)) * (-4096 : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (-4096) h4096u
  -- Express `u₁, u₂` in terms of `α, β`
  set inv2 : ZMod (p ^ 2) := ↑h2u.unit⁻¹
  have h2inv' : (2 : ZMod (p ^ 2)) * inv2 = 1 := h2u.mul_val_inv
  set α : Quad7 (ZMod (p ^ 2)) := ⟨5 * inv2, inv2⟩
  set β : Quad7 (ZMod (p ^ 2)) := ⟨5 * inv2, -inv2⟩
  -- Check `u₁ * (1 - u₁) = α^4 * (16 * (-4096)⁻¹)` and `u₂ * (1 - u₂) = β^4 * (16 * (-4096)⁻¹)`!
  have hinv2_eq : inv2 = 16 * inv32 := by
    have h2_16 : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
    calc inv2 = inv2 * ((2 : ZMod (p ^ 2)) * (16 * inv32)) := by rw [h2_16, mul_one]
      _ = (2 * inv2) * (16 * inv32) := by ring
      _ = 16 * inv32 := by rw [h2inv', one_mul]
  have hinv4096_eq : 16 * (-4096 : ZMod (p ^ 2))⁻¹ = -(16 * inv32) ^ 8 := by
    have hmul : (-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8) = 16 := by
      have h216 : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
      have h8 : (2 : ZMod (p ^ 2)) ^ 8 * (16 * inv32) ^ 8 = 1 := by
        rw [← mul_pow, h216, one_pow]
      calc (-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8)
          = 16 * ((2 : ZMod (p ^ 2)) ^ 8 * (16 * inv32) ^ 8) := by ring
        _ = 16 := by rw [h8, mul_one]
    calc 16 * (-4096 : ZMod (p ^ 2))⁻¹
        = ((-4096 : ZMod (p ^ 2)) * (-(16 * inv32) ^ 8)) * (-4096 : ZMod (p ^ 2))⁻¹ := by
          rw [hmul]
      _ = (-4096 * (-4096 : ZMod (p ^ 2))⁻¹) * (-(16 * inv32) ^ 8) := by ring
      _ = -(16 * inv32) ^ 8 := by rw [h4096inv, one_mul]
  have hz1 : u₁ * (1 - u₁) = α ^ 4 * Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by
    rw [hinv4096_eq]
    have hα : α = ⟨5 * (16 * inv32), 16 * inv32⟩ := by rw [← hinv2_eq]
    rw [hα]
    have h2t : (2 : ZMod (p ^ 2)) * (16 * inv32) = 1 := by linear_combination h32inv
    have h2_2 : (4 : ZMod (p ^ 2)) * (16 * inv32) ^ 2 = 1 := by
      linear_combination (1 + 2 * (16 * inv32)) * h2t
    have h2_4 : (16 : ZMod (p ^ 2)) * (16 * inv32) ^ 4 = 1 := by
      linear_combination (1 + 4 * (16 * inv32) ^ 2) * h2_2
    have h2_8 : (256 : ZMod (p ^ 2)) * (16 * inv32) ^ 8 = 1 := by
      linear_combination (1 + 16 * (16 * inv32) ^ 4) * h2_4
    -- Note `32 * inv32 = 1`, `inv32 = (16 * inv32)^5`
    set t := 16 * inv32
    have h2t' : 2 * t = 1 := h2t
    have hinv32_pow : inv32 = t ^ 5 := by
      have h5 : (32 : ZMod (p ^ 2)) * t ^ 5 = 1 := by
        rw [show (32 : ZMod (p ^ 2)) * t ^ 5 = (2 * t) ^ 5 by ring, h2t', one_pow]
      calc inv32 = inv32 * ((32 : ZMod (p ^ 2)) * t ^ 5) := by rw [h5, mul_one]
        _ = (32 * inv32) * t ^ 5 := by ring
        _ = t ^ 5 := by rw [h32inv, one_mul]
    have h1 : (1 : ZMod (p ^ 2)) = 32 * t ^ 5 := by
      rw [show (32 : ZMod (p ^ 2)) * t ^ 5 = (2 * t) ^ 5 by ring, h2t', one_pow]
    have h2 : (1 : ZMod (p ^ 2)) = 4 * t ^ 2 := by
      rw [show (4 : ZMod (p ^ 2)) * t ^ 2 = (2 * t) ^ 2 by ring, h2t', one_pow]
    have hα4 : (⟨5 * t, t⟩ : Quad7 (ZMod (p ^ 2))) ^ 4 = ⟨-376 * t ^ 4, 360 * t ^ 4⟩ := by
      ext <;> simp only [pow_succ, pow_zero, one_mul, Quad7.mul_re, Quad7.mul_im] <;> ring
    rw [hα4]
    ext
    · simp only [u₁, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.mul_re, Quad7.ofBase_re, Quad7.ofBase_im]
      rw [hinv32_pow]
      calc t ^ 5 * (1 - t ^ 5) - 7 * (-3 * t ^ 5) * (0 - -3 * t ^ 5)
          = t ^ 5 * 1 + 62 * t ^ 10 := by ring
        _ = t ^ 5 * (32 * t ^ 5) + 62 * t ^ 10 := by rw [← h1]
        _ = 94 * t ^ 10 * 1 := by ring
        _ = 94 * t ^ 10 * (4 * t ^ 2) := by rw [← h2]
        _ = -376 * t ^ 4 * -t ^ 8 - 7 * (360 * t ^ 4) * 0 := by ring
    · simp only [u₁, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.mul_im, Quad7.ofBase_re, Quad7.ofBase_im]
      rw [hinv32_pow]
      calc t ^ 5 * (0 - -3 * t ^ 5) + -3 * t ^ 5 * (1 - t ^ 5)
          = -3 * t ^ 5 * 1 + 6 * t ^ 10 := by ring
        _ = -3 * t ^ 5 * (32 * t ^ 5) + 6 * t ^ 10 := by rw [← h1]
        _ = -90 * t ^ 10 * 1 := by ring
        _ = -90 * t ^ 10 * (4 * t ^ 2) := by rw [← h2]
        _ = -376 * t ^ 4 * 0 + 360 * t ^ 4 * -t ^ 8 := by ring
  have hz2 : u₂ * (1 - u₂) = β ^ 4 * Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by
    have hconj := congr_arg Quad7.conj hz1
    have hcu1 : Quad7.conj u₁ = u₂ := by ext <;> simp [u₁, u₂, Quad7.conj]
    have hcα : Quad7.conj α = β := by ext <;> simp [α, β, Quad7.conj]
    have hcb : Quad7.conj (Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹)) =
        Quad7.ofBase (16 * (-4096 : ZMod (p ^ 2))⁻¹) := by ext <;> simp [Quad7.conj]
    simpa [map_mul, map_sub, map_one, map_pow, hcu1, hcα, hcb] using hconj
  -- Now evaluate `P_m(u_i)^2 = H_m(u_i)` via `clausen_identity`!
  have hclaus := clausen_identity (Quad7 (ZMod (p ^ 2))) m
  have heval1 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 =
      ∑ k ∈ range (m + 1),
        Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
          α ^ (4 * k) := by
    rw [← eval_pow, hclaus, clausenPoly, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hkm : k ≤ m := by omega
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_neg, eval_X, eval_sub, eval_one, eval_X]
    have hneg : (-u₁ * (1 - u₁)) ^ k = Quad7.ofBase ((-1 : ZMod (p ^ 2)) ^ k) * (u₁ * (1 - u₁)) ^ k := by
      rw [show -u₁ * (1 - u₁) = Quad7.ofBase (-1 : ZMod (p ^ 2)) * (u₁ * (1 - u₁)) by
        ext <;> simp, mul_pow, Quad7.ofBase_pow]
    rw [hneg, hz1, mul_pow, ← pow_mul, Quad7.ofBase_pow]
    have hbc := binom_congr_mod_sq hp hp2 hkm
    have hinv_pow : ((-4096 : ZMod (p ^ 2))⁻¹) ^ k = ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹ :=
      (zmod_inv_pow_eq h4096inv k).symm
    rw [← Quad7.ofBase_natCast, ← Quad7.ofBase_natCast, ← Quad7.ofBase_natCast,
      Quad7.ofBase_mul, Quad7.ofBase_mul]
    rw [mul_pow, hinv_pow]
    calc Quad7.ofBase ((m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
              ((2 * k).choose k : ZMod (p ^ 2))) *
            (Quad7.ofBase ((-1 : ZMod (p ^ 2)) ^ k) *
              (α ^ (4 * k) * Quad7.ofBase ((16 : ZMod (p ^ 2)) ^ k *
                ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹)))
        = Quad7.ofBase (((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) *
              ((m + k).choose k : ZMod (p ^ 2)) * (16 : ZMod (p ^ 2)) ^ k) *
            ((2 * k).choose k : ZMod (p ^ 2)) * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          simp only [← Quad7.ofBase_mul]; ring
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 *
            ((2 * k).choose k : ZMod (p ^ 2)) * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          rw [hbc]
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
            ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * α ^ (4 * k) := by
          congr 1; apply congr_arg Quad7.ofBase; ring
  have heval2 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 =
      ∑ k ∈ range (m + 1),
        Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
          β ^ (4 * k) := by
    have hconj := congr_arg Quad7.conj heval1
    have hcu1 : Quad7.conj u₁ = u₂ := by ext <;> simp [u₁, u₂, Quad7.conj]
    have hcα : Quad7.conj α = β := by ext <;> simp [α, β, Quad7.conj]
    have hleg_conj : (legPoly (Quad7 (ZMod (p ^ 2))) m).map Quad7.conj =
        legPoly (Quad7 (ZMod (p ^ 2))) m := legPoly_map Quad7.conj m
    have hlhs : Quad7.conj ((legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2) =
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2 := by
      rw [map_pow, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hleg_conj, hcu1]
    rw [hlhs, map_sum] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcb : ∀ r : ZMod (p ^ 2), Quad7.conj (Quad7.ofBase r) = Quad7.ofBase r := fun r => by
      ext <;> simp [Quad7.conj]
    rw [map_mul, map_pow, hcb, hcα]
  rw [heval1, heval2, ← Finset.sum_sub_distrib]
  -- Now rewrite LHS `Quad7.ofBase (sMod p 2) * Quad7.s` as a sum over `range p`, and drop `k > m`!
  unfold sMod
  change Quad7.ofBaseHom (∑ k ∈ range p,
      (a (4 * k) : ZMod (p ^ 2)) * ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
        ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * Quad7.s = _
  rw [map_sum, Finset.sum_mul]
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hmlt : m + 1 ≤ p := by omega
  rw [← Finset.sum_subset (Finset.range_mono hmlt)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hbin := binet_a h2u (4 * k)
    dsimp only at hbin
    calc Quad7.ofBaseHom ((a (4 * k) : ZMod (p ^ 2)) * ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 *
            ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) * Quad7.s
        = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            (Quad7.ofBase (a (4 * k) : ZMod (p ^ 2)) * Quad7.s) := by
          change Quad7.ofBase _ * _ = _
          rw [← mul_assoc, Quad7.ofBase_mul]
          congr 2; ring
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            (α ^ (4 * k) - β ^ (4 * k)) := by rw [hbin]
      _ = Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            α ^ (4 * k) -
          Quad7.ofBase (((2 * k).choose k : ZMod (p ^ 2)) ^ 3 * ((-4096 : ZMod (p ^ 2)) ^ k)⁻¹) *
            β ^ (4 * k) := by ring
  · intro k hk hkm
    rw [mem_range] at hk hkm
    have hdvd : p ∣ (2 * k).choose k := prime_dvd_centralBinom_of_gt hp (by omega) hk
    obtain ⟨c, hc⟩ := hdvd
    have hcube : ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 = 0 := by
      have : p ^ 2 ∣ ((2 * k).choose k) ^ 3 := ⟨p * c ^ 3, by rw [hc]; ring⟩
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact this
    rw [hcube, mul_zero, zero_mul, map_zero, zero_mul]

/- Module 2: Inert Case (`¬ IsSquare (-7 : ZMod p)`) -/

section InertCase

/-- In `ZMod p`, `(-1)^k C(m,k) C(m+k,k) = C(m,k)^2` for `p = 2m + 1` and `k ≤ m`. -/
@[category API, AMS 11]
lemma binom_pfaff_mod_p {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≤ (p - 1) / 2) :
    let m := (p - 1) / 2
    (-1 : ZMod p) ^ k * (m.choose k : ZMod p) * ((m + k).choose k : ZMod p) =
      (m.choose k : ZMod p) ^ 2 := by
  intro m
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  -- Prove `(-1)^k * C(m+k, k) = C(m, k)` in `ZMod p` by induction on `k`!
  suffices h : ∀ n ≤ m, (-1 : ZMod p) ^ n * ((m + n).choose n : ZMod p) = (m.choose n : ZMod p) by
    calc (-1 : ZMod p) ^ k * (m.choose k : ZMod p) * ((m + k).choose k : ZMod p)
        = (m.choose k : ZMod p) * ((-1 : ZMod p) ^ k * ((m + k).choose k : ZMod p)) := by ring
      _ = (m.choose k : ZMod p) * (m.choose k : ZMod p) := by rw [h k hk]
      _ = (m.choose k : ZMod p) ^ 2 := by ring
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hn0 : n ≤ m := by omega
    have hnz : (n + 1 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ n + 1 := (ZMod.natCast_eq_zero_iff (n + 1) p).mp (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    apply mul_right_cancel₀ hnz
    have hch1 : ((m.choose (n + 1) : ZMod p)) * (n + 1 : ZMod p) =
        (m.choose n : ZMod p) * ((m : ZMod p) - n) := by
      have := Nat.choose_succ_right_eq m n
      have hcast : ((m.choose (n + 1) * (n + 1) : ℕ) : ZMod p) =
          ((m.choose n * (m - n) : ℕ) : ZMod p) := congr_arg Nat.cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn0] at hcast
      push_cast at hcast ⊢; exact hcast
    have hch2 : (((m + (n + 1)).choose (n + 1) : ZMod p)) * (n + 1 : ZMod p) =
        (((m + n).choose n : ZMod p)) * ((m : ZMod p) + n + 1) := by
      have := Nat.add_one_mul_choose_eq (m + n) n
      have hcast : (((m + n + 1) * (m + n).choose n : ℕ) : ZMod p) =
          ((((m + n + 1).choose (n + 1)) * (n + 1) : ℕ) : ZMod p) := congr_arg Nat.cast this
      rw [Nat.cast_mul, Nat.cast_mul] at hcast
      rw [show m + (n + 1) = m + n + 1 by omega]; push_cast at hcast ⊢; linear_combination -hcast
    have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
      rw [ZMod.natCast_self] at this
      push_cast at this; exact this
    rw [hch1, pow_succ, mul_assoc, hch2]
    have hih : (-1 : ZMod p) ^ n * ((m + n).choose n : ZMod p) = (m.choose n : ZMod p) := ih hn0
    linear_combination (-(m : ZMod p) - n - 1) * hih - (m.choose n : ZMod p) * h2m

/-- The mod-`p` Landen ODE operator: `r(1 - r^2) y'' + (1 - 3r^2) y' - r y`. -/
noncomputable def landenOp (p : ℕ) (y : (ZMod p)[X]) : (ZMod p)[X] :=
  X * (1 - X ^ 2) * derivative (derivative y) + (1 - 3 * X ^ 2) * derivative y - X * y

@[category API, AMS 11]
lemma landenOp_sub (p : ℕ) (y₁ y₂ : (ZMod p)[X]) :
    landenOp p (y₁ - y₂) = landenOp p y₁ - landenOp p y₂ := by
  unfold landenOp; simp only [map_sub]; ring

/-- Uniqueness for the mod-`p` Landen ODE on polynomials of degree `< p` with `D(0) = 0`. -/
@[category API, AMS 11]
lemma landenOp_unique {p : ℕ} (hp : p.Prime) (D : (ZMod p)[X])
    (hode : landenOp p D = 0) (hdeg : D.natDegree < p) (h0 : D.coeff 0 = 0) : D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  ext k
  by_cases hkp : k < p
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => simpa using h0
      | succ n =>
        have hnp : n + 1 < p := hkp
        have hcoeff := congr_arg (fun P : (ZMod p)[X] => P.coeff n) hode
        rw [coeff_zero] at hcoeff
        have hlow : ∀ j ≤ n, D.coeff j = 0 := fun j hj => by
          simpa using ih j (by omega) (by omega)
        have hd1 : ∀ j ≤ n, (derivative D).coeff j =
            if j = n then (n + 1 : ZMod p) * D.coeff (n + 1) else 0 := by
          intro j hj
          rw [coeff_derivative]
          split_ifs with hjn
          · subst hjn; ring
          · rw [hlow (j + 1) (by omega)]; ring
        have hd2 : ∀ j, j + 1 ≤ n → (derivative (derivative D)).coeff j =
            if j + 1 = n then (n + 1 : ZMod p) * (n : ZMod p) * D.coeff (n + 1) else 0 := by
          intro j hj
          rw [coeff_derivative, coeff_derivative]
          split_ifs with hjn
          · have hj1 : j + 1 + 1 = n + 1 := by omega
            have hjz : (j : ZMod p) + 1 = (n : ZMod p) := by
              have := congr_arg (Nat.cast : ℕ → ZMod p) hjn
              push_cast at this; exact this
            rw [hj1]; push_cast; rw [hjz]; ring
          · rw [hlow (j + 2) (by omega)]; ring
        have hexp : landenOp p D =
            (X - X ^ 3) * derivative (derivative D) + (1 - C 3 * X ^ 2) * derivative D - X * D := by
          unfold landenOp; simp only [map_ofNat]; ring
        rw [hexp] at hcoeff
        have ht2 : ((X - X ^ 3) * derivative (derivative D)).coeff n =
            (n + 1 : ZMod p) * (n : ZMod p) * D.coeff (n + 1) := by
          rw [sub_mul, coeff_sub, show (X : (ZMod p)[X]) * derivative (derivative D) =
              X ^ 1 * derivative (derivative D) by simp, coeff_X_pow_mul', coeff_X_pow_mul']
          rcases n with _ | j
          · simp
          · rw [if_pos (by omega : 1 ≤ j + 1), hd2 (j + 1 - 1) (by omega), if_pos (by omega)]
            have h3 : (if 3 ≤ j + 1 then (derivative (derivative D)).coeff (j + 1 - 3) else 0) = 0 := by
              split_ifs with h
              · rw [hd2 (j + 1 - 3) (by omega), if_neg (by omega)]
              · rfl
            rw [h3]; ring
        have ht1 : ((1 - C 3 * X ^ 2) * derivative D).coeff n =
            (n + 1 : ZMod p) * D.coeff (n + 1) := by
          rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
            hd1 n le_rfl, if_pos rfl]
          have h2 : (if 2 ≤ n then (derivative D).coeff (n - 2) else 0) = 0 := by
            split_ifs with h
            · rw [hd1 (n - 2) (by omega), if_neg (by omega)]
            · rfl
          rw [h2]; ring
        have ht0 : (X * D).coeff n = 0 := by
          rw [show (X : (ZMod p)[X]) * D = X ^ 1 * D by simp, coeff_X_pow_mul']
          split_ifs with h
          · rw [hlow (n - 1) (by omega)]
          · rfl
        rw [coeff_sub, coeff_add, ht2, ht1, ht0] at hcoeff
        have hnz : ((n + 1 : ZMod p) ^ 2) ≠ 0 := by
          apply pow_ne_zero
          intro h0'
          have hdvd : p ∣ n + 1 := (ZMod.natCast_eq_zero_iff (n + 1) p).mp (by exact_mod_cast h0')
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hmul : ((n + 1 : ZMod p) ^ 2) * D.coeff (n + 1) = 0 := by linear_combination hcoeff
        simpa using (mul_eq_zero.mp hmul).resolve_left hnz
  · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `P_m(r^2)` satisfies `landenOp p` in `(ZMod p)[X]`. -/
@[category API, AMS 11]
lemma landenOp_legPoly_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    landenOp p ((legPoly (ZMod p) ((p - 1) / 2)).comp (X ^ 2)) = 0 := by
  set m := (p - 1) / 2
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hodeZ : (X * (1 - X) : ℤ[X]) * derivative (derivative (legPoly ℤ m)) +
      (1 - 2 * X) * derivative (legPoly ℤ m) +
      C ((m : ℤ) * ((m : ℤ) + 1)) * legPoly ℤ m = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, ← Polynomial.derivative_map,
      Polynomial.map_ofNat, legPoly_map]
    simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact legPoly_ode m
  have hodeP : 4 * X * (1 - X) * derivative (derivative (legPoly (ZMod p) m)) +
      4 * (1 - 2 * X) * derivative (legPoly (ZMod p) m) -
      legPoly (ZMod p) m = 0 := by
    have hm := congr_arg (Polynomial.map (Int.castRingHom (ZMod p))) hodeZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, ← Polynomial.derivative_map,
      Polynomial.map_ofNat, legPoly_map] at hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hm
    have h4m : (4 : ZMod p) * ((m : ZMod p) * ((m : ZMod p) + 1)) = -1 := by
      have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
        have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
        rw [ZMod.natCast_self] at this; push_cast at this; exact this
      linear_combination (2 * (m : ZMod p) + 1) * h2m
    have hC4m : (4 : (ZMod p)[X]) * C ((m : ZMod p) * ((m : ZMod p) + 1)) = -1 := by
      rw [show (4 : (ZMod p)[X]) = C 4 by simp [map_ofNat], ← map_mul, h4m]; simp
    linear_combination 4 * hm - legPoly (ZMod p) m * hC4m
  set P := legPoly (ZMod p) m
  have hd1 : derivative (P.comp (X ^ 2)) = 2 * X * (derivative P).comp (X ^ 2) := by
    rw [derivative_comp, derivative_pow]; simp [map_ofNat]
  have hd2 : derivative (derivative (P.comp (X ^ 2))) =
      2 * (derivative P).comp (X ^ 2) + 4 * X ^ 2 * (derivative (derivative P)).comp (X ^ 2) := by
    rw [hd1, derivative_mul, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
      mul_one, derivative_comp, derivative_pow]
    simp [map_ofNat]; ring
  have hcomp := congr_arg (fun Q : (ZMod p)[X] => Q.comp (X ^ 2)) hodeP
  simp only [zero_comp, sub_comp, add_comp, mul_comp, one_comp, X_comp, ofNat_comp] at hcomp
  unfold landenOp
  rw [hd2, hd1]
  linear_combination X * hcomp

/-- Mod-`p` Landen identity: `∑ c_k (4r)^k (1+r)^(2m-2k) = P_m(r^2)` in `(ZMod p)[X]`. -/
@[category API, AMS 11]
lemma landen_poly_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    ∑ k ∈ range (m + 1),
      C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k) =
    (legPoly (ZMod p) m).comp (X ^ 2) := by
  intro m
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  set L : (ZMod p)[X] := ∑ k ∈ range (m + 1),
    C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)
  set R : (ZMod p)[X] := (legPoly (ZMod p) m).comp (X ^ 2)
  -- Show `(1 + X) * landenOp p L = 0`, hence `landenOp p L = 0`!
  have hLode : landenOp p L = 0 := by
    have h1X_ne : (1 + X : (ZMod p)[X]) ≠ 0 := by
      intro h; have := congr_arg (fun Q => Q.coeff 0) h; simp at this
    apply (mul_eq_zero.mp _).resolve_left h1X_ne
    -- Compute `(1 + X) * landenOp p f_k` for `f_k = (C 4 * X)^k * (1 + X)^(2*m - 2*k)`!
    let f : ℕ → (ZMod p)[X] := fun k => (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)
    have hfk_ode : ∀ k ≤ m,
        (1 + X) * landenOp p (f k) =
        (1 - X) * ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2) * f (k - 1)) -
          C ((2 * (k : ZMod p) + 1) ^ 2) * f k) := by
      intro k hk
      set n := 2 * m - 2 * k
      have hn_cast : (n : ZMod p) = -(2 * (k : ZMod p) + 1) := by
        have h2m : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
          have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
          rw [ZMod.natCast_self] at this; push_cast at this; exact this
        have : n + 2 * k = 2 * m := by omega
        have hcast : ((n + 2 * k : ℕ) : ZMod p) = ((2 * m : ℕ) : ZMod p) := by rw [this]
        push_cast at hcast
        linear_combination hcast + h2m
      have hd1X : ∀ r : ℕ, derivative ((1 + X : (ZMod p)[X]) ^ r) =
          C (r : ZMod p) * (1 + X) ^ (r - 1) := by
        intro r
        cases r with
        | zero => simp
        | succ r =>
          rw [derivative_pow, map_add, derivative_one, derivative_X, zero_add, mul_one]
      have hd4X : ∀ r : ℕ, derivative ((C 4 * X : (ZMod p)[X]) ^ r) =
          C (4 * (r : ZMod p)) * (C 4 * X) ^ (r - 1) := by
        intro r
        cases r with
        | zero => simp
        | succ r =>
          rw [derivative_pow, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
          simp only [Nat.add_sub_cancel, map_mul, Nat.cast_succ, map_natCast, map_add, map_one]; ring
      -- Split on whether `n ≥ 2`, `n = 1`, or `n = 0` (actually `n = 2*(m-k)` is ALWAYS even, so `n = 0` or `n ≥ 2`!)
      have hn_even : n = 0 ∨ 2 ≤ n := by omega
      rcases hn_even with hn0 | hn2
      · -- `k = m`, `n = 0`, `f k = (C 4 * X)^m`, `(2k+1 : ZMod p) = 0`, `4k^2 = 1`!
        have hkm : k = m := by omega
        subst hkm
        have h2m1 : (2 * (m : ZMod p) + 1 : ZMod p) = 0 := by
          have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
          rw [ZMod.natCast_self] at this; push_cast at this; exact this
        have h4m2 : (4 * (m : ZMod p) ^ 2 : ZMod p) = 1 := by
          linear_combination (2 * (m : ZMod p) - 1) * h2m1
        have hmpos : m ≠ 0 := by
          have hp3 := hp.two_le; omega
        have hf_eq : f m = (C 4 * X) ^ m := by simp [f]
        have hfm1_eq : f (m - 1) = (C 4 * X) ^ (m - 1) * (1 + X) ^ 2 := by
          simp only [f, show 2 * m - 2 * (m - 1) = 2 by omega]
        rw [if_neg hmpos, h2m1, zero_pow two_ne_zero, map_zero, zero_mul, sub_zero,
          h4m2, map_one, one_mul, hfm1_eq, hf_eq]
        -- Case split `m = 1` vs `m ≥ 2`
        rcases Nat.eq_or_lt_of_le (show 1 ≤ m by omega) with hm1 | hm2
        · -- `p = 3`, `m = 1`!
          have hp3 : p = 3 := by omega
          subst hp3
          have hm1' : m = 1 := hm1.symm
          rw [hm1']
          unfold landenOp
          simp only [pow_one, Nat.sub_self, pow_zero, one_mul, derivative_mul, derivative_C,
            zero_mul, zero_add, derivative_X, mul_one]
          have h3z : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
          have hC4 : (C 4 : (ZMod 3)[X]) = 1 := by
            rw [show (4 : ZMod 3) = 3 + 1 by ring, h3z, zero_add, map_one]
          rw [hC4]
          have h30 : (3 : (ZMod 3)[X]) = 0 := by
            rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) by simp [map_ofNat], h3z, map_zero]
          rw [h30]; ring
        · -- `m ≥ 2`: write `m = (m - 2) + 2`!
          have hm_sub : (C 4 * X : (ZMod p)[X]) ^ m = (C 4 * X) ^ (m - 2) * (C 4 * X) ^ 2 := by
            rw [← pow_add, show m - 2 + 2 = m by omega]
          have hm1_sub : (C 4 * X : (ZMod p)[X]) ^ (m - 1) = (C 4 * X) ^ (m - 2) * (C 4 * X) := by
            rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
          have hd1 : derivative ((C 4 * X : (ZMod p)[X]) ^ m) =
              C (4 * (m : ZMod p)) * ((C 4 * X) ^ (m - 2) * (C 4 * X)) := by
            rw [hd4X, hm1_sub]
          have hd2 : derivative (derivative ((C 4 * X : (ZMod p)[X]) ^ m)) =
              C (16 * (m : ZMod p) * ((m : ZMod p) - 1)) * (C 4 * X) ^ (m - 2) := by
            rw [hd4X, derivative_mul, derivative_C, zero_mul, zero_add, hd4X]
            rw [show m - 1 - 1 = m - 2 by omega, ← mul_assoc, ← map_mul]
            congr 2
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
          unfold landenOp
          rw [hd2, hd1, hm_sub, hm1_sub]
          have hc1 : (4 * (m : ZMod p) : ZMod p) = -2 := by linear_combination 2 * h2m1
          have hc2 : (16 * (m : ZMod p) * ((m : ZMod p) - 1) : ZMod p) = 12 := by
            linear_combination (8 * (m : ZMod p) - 12) * h2m1
          rw [hc1, hc2]
          simp only [map_neg, map_ofNat]; ring
      · -- `n ≥ 2`! Handle `k = 0`, `k = 1`, `k ≥ 2`!
        have hn_sub : (1 + X : (ZMod p)[X]) ^ n = (1 + X) ^ (n - 2) * (1 + X) ^ 2 := by
          rw [← pow_add, show n - 2 + 2 = n by omega]
        have hn1_sub : (1 + X : (ZMod p)[X]) ^ (n - 1) = (1 + X) ^ (n - 2) * (1 + X) := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        have hf_eq : f k = (C 4 * X) ^ k * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) := by
          simp only [f]; rw [← hn_sub]
        rcases k with _ | _ | j
        · -- `k = 0`!
          have hn_eq : n = 2 * m := by simp [n]
          simp only [↓reduceIte, zero_sub, Nat.cast_zero, mul_zero, zero_add, one_pow, map_one,
            one_mul, pow_zero] at *
          have hd1 : derivative (f 0) = C (n : ZMod p) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, ← hn_eq]
            rw [hd1X, hn1_sub]
          have hd2 : derivative (derivative (f 0)) =
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * (1 + X) ^ (n - 2) := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, ← hn_eq]
            rw [hd1X, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              show n - 1 - 1 = n - 2 by omega, ← mul_assoc, ← map_mul]
            congr 2; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          unfold landenOp
          rw [hd2, hd1, hf_eq, hn_cast]
          simp only [map_mul, map_sub, map_neg, map_one]; ring
        · -- `k = 1`!
          have hf0_eq : f 0 = (1 + X) ^ (n - 2) * (1 + X) ^ 4 := by
            simp only [f, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
            rw [← pow_add, show n - 2 + 4 = 2 * m by omega]
          have hd1 : derivative (f 1) =
              C 4 * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (n : ZMod p) * (C 4 * X) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f, pow_one]
            rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, hd1X]
            change C 4 * (1 + X) ^ n + C 4 * X * (C (n : ZMod p) * (1 + X) ^ (n - 1)) = _
            rw [hn_sub, hn1_sub]; ring
          have hd2 : derivative (derivative (f 1)) =
              C (8 * (n : ZMod p)) * ((1 + X) ^ (n - 2) * (1 + X)) +
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * (C 4 * X) * (1 + X) ^ (n - 2) := by
            simp only [f, pow_one]
            rw [derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, hd1X]
            change derivative (C 4 * (1 + X) ^ n + C 4 * X * (C (n : ZMod p) * (1 + X) ^ (n - 1))) = _
            rw [map_add, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
              mul_one, derivative_mul, derivative_C, zero_mul, zero_add, hd1X,
              show n - 1 - 1 = n - 2 by omega, hn1_sub]
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          unfold landenOp
          rw [if_neg (by omega), show 1 - 1 = 0 by rfl, hd2, hd1, hf_eq, hf0_eq, hn_cast]
          push_cast
          simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
          ring
        · -- `k = j + 2 ≥ 2`!
          set k := j + 2
          have hf_k : f k = (C 4 * X) ^ j * (C 4 * X) ^ 2 * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) := by
            simp only [f, k]; rw [pow_add, hn_sub]
          have hf_km1 : f (k - 1) = (C 4 * X) ^ j * (C 4 * X) * ((1 + X) ^ (n - 2) * (1 + X) ^ 4) := by
            simp only [f, k, show j + 2 - 1 = j + 1 by omega, show 2 * m - 2 * (j + 1) = n - 2 + 4 by omega]
            rw [pow_succ, pow_add]
          have hd1 : derivative (f k) =
              C (4 * (k : ZMod p)) * ((C 4 * X) ^ j * (C 4 * X)) * ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (n : ZMod p) * ((C 4 * X) ^ j * (C 4 * X) ^ 2) * ((1 + X) ^ (n - 2) * (1 + X)) := by
            simp only [f]
            rw [derivative_mul, hd4X, hd1X]
            have hk1 : (C 4 * X : (ZMod p)[X]) ^ (k - 1) = (C 4 * X) ^ j * (C 4 * X) := by
              rw [show k - 1 = j + 1 by omega, pow_succ]
            have hk2 : (C 4 * X : (ZMod p)[X]) ^ k = (C 4 * X) ^ j * (C 4 * X) ^ 2 := by
              rw [show k = j + 2 by rfl, pow_add]
            rw [hk1, hk2, hn_sub, hn1_sub]; ring
          have hd2 : derivative (derivative (f k)) =
              C (16 * (k : ZMod p) * ((k : ZMod p) - 1)) * (C 4 * X) ^ j *
                ((1 + X) ^ (n - 2) * (1 + X) ^ 2) +
              C (8 * (k : ZMod p) * (n : ZMod p)) * ((C 4 * X) ^ j * (C 4 * X)) *
                ((1 + X) ^ (n - 2) * (1 + X)) +
              C ((n : ZMod p) * ((n : ZMod p) - 1)) * ((C 4 * X) ^ j * (C 4 * X) ^ 2) *
                (1 + X) ^ (n - 2) := by
            simp only [f]
            rw [derivative_mul, hd4X, hd1X, map_add, derivative_mul, derivative_mul, derivative_C,
              zero_mul, zero_add, hd4X, hd1X, derivative_mul, hd4X, derivative_mul, derivative_C,
              zero_mul, zero_add, hd1X]
            rw [show k - 1 - 1 = j by omega, show n - 1 - 1 = n - 2 by omega]
            have hk1 : (C 4 * X : (ZMod p)[X]) ^ (k - 1) = (C 4 * X) ^ j * (C 4 * X) := by
              rw [show k - 1 = j + 1 by omega, pow_succ]
            have hk2 : (C 4 * X : (ZMod p)[X]) ^ k = (C 4 * X) ^ j * (C 4 * X) ^ 2 := by
              rw [show k = j + 2 by rfl, pow_add]
            rw [hk1, hk2, hn_sub, hn1_sub]
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          unfold landenOp
          rw [if_neg (by omega : k ≠ 0), hd2, hd1, hf_k, hf_km1, hn_cast]
          simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
          ring
    -- Linearity of `landenOp p` over `Finset.sum` and scalar `C c * ·`
    have hL_sum : (1 + X) * landenOp p L =
        ∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) * ((1 + X) * landenOp p (f k)) := by
      have hlin : ∀ (s : Finset ℕ) (g : ℕ → (ZMod p)[X]),
          landenOp p (∑ k ∈ s, g k) = ∑ k ∈ s, landenOp p (g k) := by
        intro s g
        unfold landenOp
        simp only [map_sum, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hsc : ∀ (c : ZMod p) (Q : (ZMod p)[X]),
          landenOp p (C c * Q) = C c * landenOp p Q := by
        intro c Q
        unfold landenOp
        simp only [derivative_mul, derivative_C, zero_mul, zero_add]
        ring
      have hLf : L = ∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) * f k := by
        refine Finset.sum_congr rfl fun k _ => by simp only [f]; ring
      rw [hLf, hlin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hsc]; ring
    rw [hL_sum]
    rw [Finset.sum_congr rfl fun k hk => by rw [hfk_ode k (by rw [mem_range] at hk; omega)]]
    rw [show (∑ k ∈ range (m + 1), C ((legPoly (ZMod p) m).coeff k) *
          ((1 - X) * ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2) * f (k - 1)) -
            C ((2 * (k : ZMod p) + 1) ^ 2) * f k))) =
        (1 - X) * (∑ k ∈ range (m + 1),
          ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) -
            C ((2 * (k : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff k) * f k)) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp only [map_mul] <;> ring]
    -- Show the telescoping sum is `0`!
    suffices htel : ∑ k ∈ range (m + 1),
        ((if k = 0 then 0 else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) -
          C ((2 * (k : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff k) * f k) = 0 by
      rw [htel, mul_zero]
    rw [Finset.sum_sub_distrib]
    -- Shift the first sum: `k = j + 1` for `j ∈ range m`!
    have hshift : ∑ k ∈ range (m + 1),
        (if k = 0 then (0 : (ZMod p)[X]) else C (4 * (k : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff k) * f (k - 1)) =
        ∑ j ∈ range m, C (4 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff (j + 1)) * f j := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
    rw [hshift, Finset.sum_range_succ]
    -- The `k = m` term of the second sum vanishes because `(2m + 1 : ZMod p) = 0`!
    have h2m1 : (2 * (m : ZMod p) + 1 : ZMod p) = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hp_odd]
      rw [ZMod.natCast_self] at this; push_cast at this; exact this
    rw [h2m1, zero_pow two_ne_zero, zero_mul, map_zero, zero_mul, add_zero]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    -- Use the Legendre coeff recurrence mod `p`: `4(j+1)^2 c_{j+1} = (2j+1)^2 c_j`!
    have hrec : 4 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (legPoly (ZMod p) m).coeff (j + 1) =
        (2 * (j : ZMod p) + 1) ^ 2 * (legPoly (ZMod p) m).coeff j := by
      have hrat := congr_arg (fun Q : ℚ[X] => Q.coeff j) (legPoly_ode m)
      -- Even cleaner: prove directly in `ZMod p` from `Nat.choose_succ_right_eq` and `Nat.add_one_mul_choose_eq`!
      have hj1 : j + 1 ≤ m := by omega
      have hj0 : j ≤ m := by omega
      rw [coeff_legPoly, if_pos hj1, coeff_legPoly, if_pos hj0]
      have hch1 : ((m.choose (j + 1) : ZMod p)) * (j + 1 : ZMod p) =
          (m.choose j : ZMod p) * ((m : ZMod p) - j) := by
        have := Nat.choose_succ_right_eq m j
        have hcast : ((m.choose (j + 1) * (j + 1) : ℕ) : ZMod p) =
            ((m.choose j * (m - j) : ℕ) : ZMod p) := congr_arg Nat.cast this
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj0] at hcast
        push_cast at hcast ⊢; exact hcast
      have hch2 : (((m + (j + 1)).choose (j + 1) : ZMod p)) * (j + 1 : ZMod p) =
          (((m + j).choose j : ZMod p)) * ((m : ZMod p) + j + 1) := by
        have := Nat.add_one_mul_choose_eq (m + j) j
        have hcast : (((m + j + 1) * (m + j).choose j : ℕ) : ZMod p) =
            ((((m + j + 1).choose (j + 1)) * (j + 1) : ℕ) : ZMod p) := congr_arg Nat.cast this
        rw [Nat.cast_mul, Nat.cast_mul] at hcast
        rw [show m + (j + 1) = m + j + 1 by omega]; push_cast at hcast ⊢; linear_combination -hcast
      have h4m : (4 : ZMod p) * ((m : ZMod p) - j) * ((m : ZMod p) + j + 1) =
          -(2 * (j : ZMod p) + 1) ^ 2 := by
        linear_combination (2 * (m : ZMod p) + 1) * h2m1
      push_cast
      calc 4 * ((j : ZMod p) + 1) ^ 2 *
            ((-1 : ZMod p) ^ (j + 1) * (m.choose (j + 1) : ZMod p) *
              ((m + (j + 1)).choose (j + 1) : ZMod p))
          = 4 * (-1 : ZMod p) ^ (j + 1) *
              ((m.choose (j + 1) : ZMod p) * ((j : ZMod p) + 1)) *
              (((m + (j + 1)).choose (j + 1) : ZMod p) * ((j : ZMod p) + 1)) := by ring
        _ = 4 * (-1 : ZMod p) ^ (j + 1) *
              ((m.choose j : ZMod p) * ((m : ZMod p) - j)) *
              (((m + j).choose j : ZMod p) * ((m : ZMod p) + j + 1)) := by rw [hch1, hch2]
        _ = -(4 * ((m : ZMod p) - j) * ((m : ZMod p) + j + 1)) *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) * ((m + j).choose j : ZMod p)) := by
            rw [pow_succ]; ring
        _ = (2 * (j : ZMod p) + 1) ^ 2 *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) * ((m + j).choose j : ZMod p)) := by
            rw [h4m]; ring
    rw [hrec, sub_self]
  -- Now apply `landenOp_unique` to `L - R`!
  have hdiff : L - R = 0 := by
    apply landenOp_unique hp
    · rw [landenOp_sub, hLode, landenOp_legPoly_sq hp hp2, sub_self]
    · have hLdeg : L.natDegree ≤ 2 * m := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro k hk
        rw [mem_range] at hk
        calc (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)).natDegree
            ≤ (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k).natDegree +
              ((1 + X : (ZMod p)[X]) ^ (2 * m - 2 * k)).natDegree := natDegree_mul_le
          _ ≤ ((C ((legPoly (ZMod p) m).coeff k)).natDegree + ((C 4 * X : (ZMod p)[X]) ^ k).natDegree) +
              (2 * m - 2 * k) * (1 + X : (ZMod p)[X]).natDegree :=
              add_le_add natDegree_mul_le natDegree_pow_le
          _ ≤ (0 + k * (C 4 * X : (ZMod p)[X]).natDegree) + (2 * m - 2 * k) * 1 := by
              have h1X : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by
                calc (1 + X : (ZMod p)[X]).natDegree ≤ max (1 : (ZMod p)[X]).natDegree X.natDegree :=
                      natDegree_add_le _ _
                  _ ≤ 1 := by simp
              exact add_le_add (add_le_add (by simp) natDegree_pow_le) (Nat.mul_le_mul_left _ h1X)
          _ ≤ (0 + k * 1) + (2 * m - 2 * k) * 1 := by
              have h4X : (C 4 * X : (ZMod p)[X]).natDegree ≤ 1 := by
                calc (C 4 * X : (ZMod p)[X]).natDegree ≤ (C 4 : (ZMod p)[X]).natDegree + X.natDegree :=
                      natDegree_mul_le
                  _ ≤ 1 := by simp
              exact add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ h4X)) le_rfl
          _ ≤ 2 * m := by omega
      have hRdeg : R.natDegree ≤ 2 * m := by
        calc R.natDegree ≤ (legPoly (ZMod p) m).natDegree * (X ^ 2 : (ZMod p)[X]).natDegree :=
              natDegree_comp_le
          _ ≤ m * 2 := Nat.mul_le_mul (natDegree_legPoly_le (ZMod p) m) (by simp)
          _ = 2 * m := by omega
      have hsub : (L - R).natDegree ≤ 2 * m := by
        simpa using natDegree_sub_le_of_le hLdeg hRdeg
      omega
    · rw [coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      have hL0 : L.eval 0 = 1 := by
        simp only [L, eval_finsetSum]
        rw [Finset.sum_eq_single 0]
        · simp [coeff_legPoly]
        · intro k _ hk0
          simp [zero_pow hk0]
        · intro h; simp at h
      have hR0 : R.eval 0 = 1 := by
        simp [R, eval_comp, eval_zero_legPoly]
      rw [hL0, hR0, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Frobenius on `Quad7 (ZMod p)` in the inert case (`¬ IsSquare (-7 : ZMod p)`): `z^p = conj z`. -/
@[category API, AMS 11]
lemma quad7_pow_prime_inert {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (_hp7 : p ≠ 7)
    (hinert : ¬ IsSquare (-7 : ZMod p)) (z : Quad7 (ZMod p)) :
    z ^ p = Quad7.conj z := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (Quad7 (ZMod p)) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have hre := congr_arg Quad7.re h
      simp only [Quad7.natCast_re, Quad7.zero_re] at hre
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro hdvd
      ext
      · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
      · simp
  have hsp : (Quad7.s : Quad7 (ZMod p)) ^ p = -Quad7.s := by
    have hm : 2 * ((p - 1) / 2) + 1 = p := by
      have := hp.eq_two_or_odd.resolve_left hp2
      omega
    have hleg : legendreSym p (-7 : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hinert
    have heuler := legendreSym.eq_pow p (-7 : ℤ)
    rw [hleg] at heuler
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    have hpow7 : (-7 : ZMod p) ^ ((p - 1) / 2) = -1 := by
      rw [← hdiv]; simpa using heuler.symm
    calc (Quad7.s : Quad7 (ZMod p)) ^ p
        = (Quad7.s ^ 2) ^ ((p - 1) / 2) * Quad7.s := by
          rw [← pow_mul, ← pow_succ, hm]
      _ = (Quad7.ofBase (-7 : ZMod p)) ^ ((p - 1) / 2) * Quad7.s := by rw [Quad7.s_sq]
      _ = Quad7.ofBase ((-7 : ZMod p) ^ ((p - 1) / 2)) * Quad7.s := by rw [Quad7.ofBase_pow]
      _ = Quad7.ofBase (-1 : ZMod p) * Quad7.s := by rw [hpow7]
      _ = -Quad7.s := by ext <;> simp
  have hdecomp : z = Quad7.ofBase z.re + Quad7.ofBase z.im * Quad7.s := by
    ext <;> simp
  rw [hdecomp, add_pow_char, mul_pow, hsp]
  have hbase : ∀ x : ZMod p, (Quad7.ofBase x) ^ p = Quad7.ofBase x := fun x => by
    rw [Quad7.ofBase_pow, ZMod.pow_card]
  rw [hbase, hbase]
  ext <;> simp [Quad7.conj]

/-- Full Inert Case: for any prime `p ≠ 2, 7` with `¬ IsSquare (-7 : ZMod p)`, `sMod p 2 = 0`. -/
@[category API, AMS 11]
lemma sMod_inert {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hinert : ¬ IsSquare (-7 : ZMod p)) : sMod p 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set m := (p - 1) / 2
  have hp_odd : 2 * m + 1 = p := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  set inv32p : ZMod p := (32 : ZMod p)⁻¹
  set u₁p : Quad7 (ZMod p) := ⟨inv32p, -3 * inv32p⟩
  set u₂p : Quad7 (ZMod p) := ⟨inv32p, 3 * inv32p⟩
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have h7p : (7 : ZMod p) ≠ 0 := by
    intro h; exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 7 p).mp (by exact_mod_cast h)))
  have h32ne : (32 : ZMod p) ≠ 0 := by
    rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]; exact pow_ne_zero 5 h2p
  have h32p : (32 : ZMod p) * inv32p = 1 := mul_inv_cancel₀ h32ne
  set inv8p : ZMod p := 4 * inv32p
  set r : Quad7 (ZMod p) := ⟨3 * inv8p, -inv8p⟩
  set rbar : Quad7 (ZMod p) := ⟨3 * inv8p, inv8p⟩
  have hr_sq : r ^ 2 = u₁p := by
    ext
    · simp only [r, u₁p, inv8p, sq, Quad7.mul_re]
      linear_combination inv32p * h32p
    · simp only [r, u₁p, inv8p, sq, Quad7.mul_im]
      linear_combination (-3 * inv32p) * h32p
  have h1_u1_eq : 1 - u₁p = -(4 * u₁p) ^ 2 := by
    ext
    · simp only [u₁p, Quad7.sub_re, Quad7.one_re, Quad7.neg_re, sq, Quad7.mul_re,
        Quad7.mul_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-1 - 31 * inv32p) * h32p
    · simp only [u₁p, Quad7.sub_im, Quad7.one_im, Quad7.neg_im, sq, Quad7.mul_re,
        Quad7.mul_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-3 * inv32p) * h32p
  have hu2_mul : u₂p * (1 - u₁p) = -u₁p := by
    ext
    · simp only [u₁p, u₂p, Quad7.mul_re, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.neg_re]
      linear_combination (-2 * inv32p) * h32p
    · simp only [u₁p, u₂p, Quad7.mul_im, Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im,
        Quad7.neg_im]
      ring
  have h4r_eq : (1 - u₂p) * (1 + r) ^ 2 = 4 * r := by
    ext
    · simp only [u₂p, r, inv8p, sq, Quad7.mul_re, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-64 * inv32p ^ 2 - 7 * inv32p - 1) * h32p
    · simp only [u₂p, r, inv8p, sq, Quad7.mul_re, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.sub_re, Quad7.sub_im, Quad7.one_re, Quad7.one_im, Quad7.ofNat_re, Quad7.ofNat_im]
      linear_combination (-5 * inv32p) * h32p
  -- Relation 1 from Pfaff + Frobenius: `u₁p * P_m(u₁p) = (-1)^m * u₂p * P_m(u₂p)`!
  have hrel1 : u₁p * (legPoly (Quad7 (ZMod p)) m).eval u₁p =
      Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
    have hpfaff : (legPoly (Quad7 (ZMod p)) m).eval u₁p =
        (1 - u₁p) ^ m * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
      conv_lhs => rw [legPoly_eq_pfaff, eval_finsetSum]
      conv_rhs => unfold legPoly; rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hkm : k ≤ m := by omega
      rw [eval_mul, eval_mul, eval_C, eval_pow, eval_neg, eval_X, eval_pow, eval_sub, eval_one,
        eval_X, eval_mul, eval_C, eval_pow, eval_X]
      rw [← hu2_mul, mul_pow]
      have hbc := congr_arg Quad7.ofBaseHom (binom_pfaff_mod_p hp hp2 hkm)
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hbc
      have hpow_add : (1 - u₁p) ^ k * (1 - u₁p) ^ (m - k) = (1 - u₁p) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [← hbc, ← hpow_add]
      ring
    have hu1_frob : u₁p * (1 - u₁p) ^ m = Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p := by
      have h4 : (4 : Quad7 (ZMod p)) * u₁p * (1 - u₁p) ^ m =
          (4 : Quad7 (ZMod p)) * (Quad7.ofBase ((-1 : ZMod p) ^ m) * u₂p) := by
        have h1 : (1 - u₁p) ^ m = Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ (2 * m) := by
          rw [h1_u1_eq, show -(4 * u₁p) ^ 2 = Quad7.ofBase (-1 : ZMod p) * (4 * u₁p) ^ 2 by
            ext <;> simp, mul_pow, ← pow_mul, Quad7.ofBase_pow]
        rw [h1]
        have hmul : 4 * u₁p * (Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ (2 * m)) =
            Quad7.ofBase ((-1 : ZMod p) ^ m) * (4 * u₁p) ^ p := by
          have hpowp : (4 * u₁p) ^ p = (4 * u₁p) ^ (2 * m) * (4 * u₁p) := by
            rw [← pow_succ]
            exact congr_arg (fun e => (4 * u₁p) ^ e) hp_odd.symm
          rw [hpowp]; ring
        rw [hmul, quad7_pow_prime_inert hp hp2 hp7 hinert]
        have hconj4u1 : Quad7.conj (4 * u₁p) = 4 * u₂p := by
          rw [map_mul, map_ofNat]
          have : Quad7.conj u₁p = u₂p := by ext <;> simp [u₁p, u₂p, Quad7.conj]
          rw [this]
        rw [hconj4u1]; ring
      have h4u : IsUnit (4 : Quad7 (ZMod p)) := by
        have h4p : IsUnit (4 : ZMod p) := isUnit_iff_ne_zero.mpr (by
          rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2p)
        have h4m := h4p.map Quad7.ofBaseHom
        rwa [map_ofNat] at h4m
      exact h4u.mul_left_cancel (by linear_combination h4)
    rw [hpfaff, ← mul_assoc, hu1_frob]
  -- Relation 2 from mod-`p` Landen + reflection + Frobenius:
  have hrel2 : (1 + r) * (legPoly (Quad7 (ZMod p)) m).eval u₁p =
      Quad7.ofBase ((-1 : ZMod p) ^ m) * (1 + rbar) * (legPoly (Quad7 (ZMod p)) m).eval u₂p := by
    have hland := congr_arg (Polynomial.map Quad7.ofBaseHom) (landen_poly_mod_p hp hp2)
    have hland_eval := congr_arg (Polynomial.eval r) hland
    rw [Polynomial.map_sum] at hland_eval
    have hR_eval : ((legPoly (ZMod p) m).comp (X ^ 2)).map Quad7.ofBaseHom =
        (legPoly (Quad7 (ZMod p)) m).comp (X ^ 2) := by
      rw [Polynomial.map_comp, legPoly_map, Polynomial.map_pow, Polynomial.map_X]
    rw [hR_eval, eval_comp, eval_pow, eval_X, hr_sq] at hland_eval
    have hL_eval : (∑ k ∈ range (m + 1),
          (C ((legPoly (ZMod p) m).coeff k) * (C 4 * X) ^ k * (1 + X) ^ (2 * m - 2 * k)).map
            Quad7.ofBaseHom).eval r =
        (1 + r) ^ (2 * m) * (legPoly (Quad7 (ZMod p)) m).eval (1 - u₂p) := by
      rw [eval_finsetSum]
      conv_rhs => unfold legPoly; rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hkm : k ≤ m := by omega
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, eval_mul, eval_pow, eval_C,
        eval_X, eval_add, eval_one, eval_ofNat, map_ofNat]
      rw [← h4r_eq, mul_pow, ← pow_mul]
      have hpow_add : (1 + r) ^ (2 * k) * (1 + r) ^ (2 * m - 2 * k) = (1 + r) ^ (2 * m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [coeff_legPoly, if_pos hkm]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      rw [← hpow_add]
      ring
    rw [hL_eval] at hland_eval
    have hrefl := congr_arg (Polynomial.eval u₂p) (legPoly_comp_one_sub (Quad7 (ZMod p)) m)
    rw [eval_comp, eval_sub, eval_one, eval_X, eval_mul, eval_C] at hrefl
    rw [hrefl] at hland_eval
    have hmul := congr_arg (fun z => (1 + r) * z) hland_eval.symm
    have hpow_p : (1 + r) * (1 + r) ^ (2 * m) = 1 + rbar := by
      have hp' : (1 + r) ^ p = (1 + r) * (1 + r) ^ (2 * m) := by
        rw [← pow_succ']
        exact congr_arg (fun e => (1 + r) ^ e) hp_odd.symm
      rw [← hp', quad7_pow_prime_inert hp hp2 hp7 hinert]
      ext <;> simp [r, rbar, Quad7.conj]
    have hneg1 : ((-1 : Quad7 (ZMod p)) ^ m) = Quad7.ofBase ((-1 : ZMod p) ^ m) := by
      rw [show (-1 : Quad7 (ZMod p)) = Quad7.ofBase (-1 : ZMod p) by ext <;> simp, Quad7.ofBase_pow]
    rw [hneg1] at hmul
    calc (1 + r) * (legPoly (Quad7 (ZMod p)) m).eval u₁p
        = ((1 + r) * (1 + r) ^ (2 * m)) * (Quad7.ofBase ((-1 : ZMod p) ^ m) *
            (legPoly (Quad7 (ZMod p)) m).eval u₂p) := by linear_combination hmul
      _ = Quad7.ofBase ((-1 : ZMod p) ^ m) * (1 + rbar) *
            (legPoly (Quad7 (ZMod p)) m).eval u₂p := by rw [hpow_p]; ring
  have hdet_mul : (u₂p * (1 + r) - u₁p * (1 + rbar)) *
      (Quad7.ofBase ((-1 : ZMod p) ^ m) * (legPoly (Quad7 (ZMod p)) m).eval u₂p) = 0 := by
    linear_combination (1 + r) * hrel1.symm - u₁p * hrel2.symm
  have hdet_val : u₂p * (1 + r) - u₁p * (1 + rbar) = Quad7.ofBase (8 * inv32p) * Quad7.s := by
    ext
    · simp only [u₁p, u₂p, r, rbar, inv8p, Quad7.sub_re, Quad7.mul_re, Quad7.add_re, Quad7.add_im,
        Quad7.one_re, Quad7.one_im, Quad7.ofBase_re, Quad7.ofBase_im, Quad7.s_re, Quad7.s_im]
      ring
    · simp only [u₁p, u₂p, r, rbar, inv8p, Quad7.sub_im, Quad7.mul_im, Quad7.add_re, Quad7.add_im,
        Quad7.one_re, Quad7.one_im, Quad7.ofBase_re, Quad7.ofBase_im, Quad7.s_re, Quad7.s_im]
      linear_combination (2 * inv32p) * h32p
  rw [hdet_val] at hdet_mul
  have hunit_s : IsUnit (Quad7.s : Quad7 (ZMod p)) := by
    refine ⟨⟨Quad7.s, Quad7.ofBase (-(7 : ZMod p)⁻¹) * Quad7.s, ?_, ?_⟩, rfl⟩
    · ext <;> simp [mul_inv_cancel₀ h7p]
    · ext <;> simp [mul_inv_cancel₀ h7p]
  have hunit_8 : IsUnit (Quad7.ofBase (8 * inv32p) : Quad7 (ZMod p)) := by
    have h8u : IsUnit (8 * inv32p : ZMod p) := isUnit_iff_ne_zero.mpr (by
      intro h0
      have : (32 : ZMod p) * inv32p = 0 := by linear_combination 4 * h0
      rw [h32p] at this; exact one_ne_zero this)
    exact h8u.map Quad7.ofBaseHom
  have hunit_neg1 : IsUnit (Quad7.ofBase ((-1 : ZMod p) ^ m) : Quad7 (ZMod p)) :=
    (isUnit_one.neg.pow m).map Quad7.ofBaseHom
  have hPm2_zero : (legPoly (Quad7 (ZMod p)) m).eval u₂p = 0 := by
    have h1 : Quad7.ofBase ((-1 : ZMod p) ^ m) * (legPoly (Quad7 (ZMod p)) m).eval u₂p = 0 := by
      apply (hunit_8.mul hunit_s).mul_left_cancel
      rw [mul_zero]; linear_combination hdet_mul
    apply hunit_neg1.mul_left_cancel
    rw [mul_zero]; exact h1
  have hPm1_zero : (legPoly (Quad7 (ZMod p)) m).eval u₁p = 0 := by
    have hconj := congr_arg Quad7.conj hPm2_zero
    have hleg_conj : (legPoly (Quad7 (ZMod p)) m).map Quad7.conj =
        legPoly (Quad7 (ZMod p)) m := legPoly_map Quad7.conj m
    have hcu2 : Quad7.conj u₂p = u₁p := by ext <;> simp [u₁p, u₂p, Quad7.conj]
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hleg_conj, hcu2] at hconj
    exact hconj
  have hred := sMod_mul_s_eq_legPoly_sq_diff hp hp2
  dsimp only at hred
  set red : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set redQ : Quad7 (ZMod (p ^ 2)) →+* Quad7 (ZMod p) := Quad7.map red
  have hred_sq_zero : ∀ z : Quad7 (ZMod (p ^ 2)), redQ z = 0 → z ^ 2 = 0 := by
    intro z hz
    have hre0 : red z.re = 0 := congr_arg Quad7.re hz
    have him0 : red z.im = 0 := congr_arg Quad7.im hz
    have hp_dvd : ∀ x : ZMod (p ^ 2), red x = 0 → ∃ y : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * y := by
      intro x hx
      have hdvd : p ∣ x.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have : red (x.val : ZMod (p ^ 2)) = (x.val : ZMod p) := map_natCast red x.val
        rw [ZMod.natCast_zmod_val] at this
        exact this.symm.trans hx
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(c : ZMod (p ^ 2)), ?_⟩
      rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := hp_dvd z.re hre0
    obtain ⟨b, hb⟩ := hp_dvd z.im him0
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    ext
    · simp only [sq, Quad7.mul_re, Quad7.zero_re, ha, hb]
      linear_combination (a ^ 2 - 7 * b ^ 2) * hp2z
    · simp only [sq, Quad7.mul_im, Quad7.zero_im, ha, hb]
      linear_combination (2 * a * b) * hp2z
  have hred_inv32 : red (32 : ZMod (p ^ 2))⁻¹ = inv32p := by
    have h2cop : Nat.Coprime 2 (p ^ 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_right 2
    have h32u : IsUnit (32 : ZMod (p ^ 2)) := by
      rw [show (32 : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) ^ 5 by norm_num]
      exact ((ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr h2cop).pow 5
    have hmul := congr_arg red (ZMod.mul_inv_of_unit 32 h32u)
    rw [map_mul, map_ofNat, map_one] at hmul
    apply mul_left_cancel₀ h32ne
    rw [hmul, h32p]
  have hred_u1 : redQ ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ = u₁p := by
    ext <;> simp [redQ, Quad7.map, u₁p, hred_inv32, map_ofNat]
  have hred_u2 : redQ ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ = u₂p := by
    ext <;> simp [redQ, Quad7.map, u₂p, hred_inv32, map_ofNat]
  have hsq1 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval
      ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ ^ 2 = 0 := by
    apply hred_sq_zero
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, legPoly_map, hred_u1]
    exact hPm1_zero
  have hsq2 : (legPoly (Quad7 (ZMod (p ^ 2))) m).eval
      ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ ^ 2 = 0 := by
    apply hred_sq_zero
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, legPoly_map, hred_u2]
    exact hPm2_zero
  rw [hsq1, hsq2, sub_self] at hred
  have him := congr_arg Quad7.im hred
  simpa using him

end InertCase

namespace SplitCase

/- ### Module 1: Field `K = Quad7 ℚ`, Euclidean Domain `EtaRing = ℤ[η]`, Splitting `p = a² + 7b²`, Subring `S`, and Gauss's Lemma -/

abbrev K := Quad7 ℚ

namespace KField

def normQ (z : K) : ℚ := z.re ^ 2 + 7 * z.im ^ 2

@[category API, AMS 11]
lemma normQ_eq_zero_iff (z : K) : normQ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : z.re = 0 := by
      by_contra hne
      have h1 : 0 < z.re ^ 2 := sq_pos_of_ne_zero hne
      have h2 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
      unfold normQ at h; linarith
    have him : z.im = 0 := by
      by_contra hne
      have h1 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hne
      unfold normQ at h; rw [hre] at h; linarith
    ext <;> simp [hre, him]
  · rintro rfl; simp [normQ]

noncomputable instance : Inv K := ⟨fun z => ⟨z.re / normQ z, -z.im / normQ z⟩⟩

@[category API, AMS 11]
lemma inv_re (z : K) : z⁻¹.re = z.re / normQ z := rfl
@[category API, AMS 11]
lemma inv_im (z : K) : z⁻¹.im = -z.im / normQ z := rfl

noncomputable instance : Field K where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg Quad7.re h; norm_num at this⟩
  mul_inv_cancel z hz := by
    have hn : normQ z ≠ 0 := mt (normQ_eq_zero_iff z).mp hz
    ext
    · simp only [Quad7.mul_re, Quad7.one_re, inv_re, inv_im]
      unfold normQ at hn ⊢
      field_simp [hn]; ring
    · simp only [Quad7.mul_im, Quad7.one_im, inv_re, inv_im]
      unfold normQ at hn ⊢
      field_simp [hn]; ring
  inv_zero := by ext <;> simp [inv_re, inv_im, normQ]
  nnqsmul := _
  qsmul := _

instance : CharZero K where
  cast_injective a b h := by
    have := congr_arg Quad7.re h
    simpa using this

end KField

/-- Ring of integers `ℤ[η]` where `η = (1 + √(-7))/2` satisfies `η² - η + 2 = 0`. -/
@[ext]
structure EtaRing where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace EtaRing

instance : Zero EtaRing := ⟨⟨0, 0⟩⟩
instance : One EtaRing := ⟨⟨1, 0⟩⟩
instance : Add EtaRing := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg EtaRing := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub EtaRing := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
-- (a + bη)(c + dη) = (ac - 2bd) + (ad + bc + bd)η since η² = η - 2
instance : Mul EtaRing := ⟨fun x y => ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : NatCast EtaRing := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast EtaRing := ⟨fun n => ⟨n, 0⟩⟩

@[category API, AMS 11, simp] lemma zero_a : (0 : EtaRing).a = 0 := rfl
@[category API, AMS 11, simp] lemma zero_b : (0 : EtaRing).b = 0 := rfl
@[category API, AMS 11, simp] lemma one_a : (1 : EtaRing).a = 1 := rfl
@[category API, AMS 11, simp] lemma one_b : (1 : EtaRing).b = 0 := rfl
@[category API, AMS 11, simp] lemma add_a (x y : EtaRing) : (x + y).a = x.a + y.a := rfl
@[category API, AMS 11, simp] lemma add_b (x y : EtaRing) : (x + y).b = x.b + y.b := rfl
@[category API, AMS 11, simp] lemma neg_a (x : EtaRing) : (-x).a = -x.a := rfl
@[category API, AMS 11, simp] lemma neg_b (x : EtaRing) : (-x).b = -x.b := rfl
@[category API, AMS 11, simp] lemma sub_a (x y : EtaRing) : (x - y).a = x.a - y.a := rfl
@[category API, AMS 11, simp] lemma sub_b (x y : EtaRing) : (x - y).b = x.b - y.b := rfl
@[category API, AMS 11, simp] lemma mul_a (x y : EtaRing) : (x * y).a = x.a * y.a - 2 * x.b * y.b := rfl
@[category API, AMS 11, simp] lemma mul_b (x y : EtaRing) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[category API, AMS 11, simp] lemma natCast_a (n : ℕ) : (n : EtaRing).a = n := rfl
@[category API, AMS 11, simp] lemma natCast_b (n : ℕ) : (n : EtaRing).b = 0 := rfl
@[category API, AMS 11, simp] lemma intCast_a (n : ℤ) : (n : EtaRing).a = n := rfl
@[category API, AMS 11, simp] lemma intCast_b (n : ℤ) : (n : EtaRing).b = 0 := rfl

instance : CommRing EtaRing where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[category API, AMS 11, simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : EtaRing)).a = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := EtaRing), natCast_a]; simp
@[category API, AMS 11, simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : EtaRing)).b = 0 := by
  rw [← Nat.cast_ofNat (R := EtaRing), natCast_b]

def eta : EtaRing := ⟨0, 1⟩
def conj (x : EtaRing) : EtaRing := ⟨x.a + x.b, -x.b⟩
def normZ (x : EtaRing) : ℤ := x.a ^ 2 + x.a * x.b + 2 * x.b ^ 2
def norm (x : EtaRing) : ℕ := (normZ x).toNat

@[category API, AMS 11]
lemma normZ_nonneg (x : EtaRing) : 0 ≤ normZ x := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

@[category API, AMS 11]
lemma norm_coe (x : EtaRing) : (norm x : ℤ) = normZ x :=
  Int.toNat_of_nonneg (normZ_nonneg x)

@[category API, AMS 11]
lemma normZ_mul (x y : EtaRing) : normZ (x * y) = normZ x * normZ y := by
  simp only [normZ, mul_a, mul_b]; ring

@[category API, AMS 11]
lemma norm_mul (x y : EtaRing) : norm (x * y) = norm x * norm y := by
  zify; rw [norm_coe, norm_coe, norm_coe, normZ_mul]

@[category API, AMS 11]
lemma normZ_eq_zero_iff (x : EtaRing) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.a + x.b) ^ 2 + 7 * x.b ^ 2 = 0 := by unfold normZ at h; linarith
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by rw [hb] at h4; nlinarith
    ext <;> simp [ha, hb]
  · rintro rfl; simp [normZ]

@[category API, AMS 11]
lemma norm_eq_zero_iff (x : EtaRing) : norm x = 0 ↔ x = 0 := by
  rw [← normZ_eq_zero_iff, ← norm_coe]; omega

@[category API, AMS 11]
lemma norm_pos {x : EtaRing} (hx : x ≠ 0) : 0 < norm x :=
  Nat.pos_of_ne_zero (mt (norm_eq_zero_iff x).mp hx)

@[category API, AMS 11]
lemma mul_conj (x : EtaRing) : x * conj x = (normZ x : EtaRing) := by
  ext
  · simp only [mul_a, conj, intCast_a, normZ]; ring
  · simp only [mul_b, conj, intCast_b]; ring

instance : IsDomain EtaRing where
  exists_pair_ne := ⟨0, 1, by intro h; have := congr_arg EtaRing.a h; norm_num at this⟩
  mul_left_cancel_of_ne_zero {x} hx y z h := by
    dsimp only at h
    have hsub : x * (y - z) = 0 := by rw [mul_sub, h, sub_self]
    have hn : norm x * norm (y - z) = 0 := by rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    have hnx : norm x ≠ 0 := mt (norm_eq_zero_iff x).mp hx
    have hnyz : norm (y - z) = 0 := (mul_eq_zero.mp hn).resolve_left hnx
    exact sub_eq_zero.mp ((norm_eq_zero_iff (y - z)).mp hnyz)
  mul_right_cancel_of_ne_zero {x} hx y z h := by
    dsimp only at h
    have hsub : (y - z) * x = 0 := by rw [sub_mul, h, sub_self]
    have hn : norm (y - z) * norm x = 0 := by rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    have hnx : norm x ≠ 0 := mt (norm_eq_zero_iff x).mp hx
    have hnyz : norm (y - z) = 0 := (mul_eq_zero.mp hn).resolve_right hnx
    exact sub_eq_zero.mp ((norm_eq_zero_iff (y - z)).mp hnyz)

/-- Nearest-integer rounding of `num / den` for `den > 0`. -/
def roundDiv (num den : ℤ) : ℤ := (2 * num + den) / (2 * den)

@[category API, AMS 11]
lemma roundDiv_bound (num den : ℤ) (hd : 0 < den) :
    |2 * (num - roundDiv num den * den)| ≤ den := by
  unfold roundDiv
  have h2d : 0 < 2 * den := by omega
  have hmod_lo : 0 ≤ (2 * num + den) % (2 * den) := Int.emod_nonneg _ (by omega)
  have hmod_hi : (2 * num + den) % (2 * den) < 2 * den := Int.emod_lt_of_pos _ h2d
  have hdiv := Int.mul_ediv_add_emod (2 * num + den) (2 * den)
  have hcomm : 2 * (num - (2 * num + den) / (2 * den) * den) =
      2 * num - 2 * den * ((2 * num + den) / (2 * den)) := by ring
  rw [hcomm, abs_le]
  constructor <;> omega

def edivEta (x y : EtaRing) : EtaRing :=
  if y = 0 then 0 else
  let xy := x * conj y
  let N := normZ y
  let q2 := roundDiv xy.b N
  let r2 := xy.b - q2 * N
  let q1 := roundDiv (2 * xy.a + r2) (2 * N)
  ⟨q1, q2⟩

@[category API, AMS 11]
lemma norm_emod_lt (x y : EtaRing) (hy : y ≠ 0) :
    norm (x - y * edivEta x y) < norm y := by
  have hNpos : 0 < normZ y := by
    have := norm_pos hy; rw [← norm_coe]; omega
  set q := edivEta x y
  set xy := x * conj y
  set N := normZ y
  set q2 := roundDiv xy.b N
  set r2 := xy.b - q2 * N
  set q1 := roundDiv (2 * xy.a + r2) (2 * N)
  have hq : q = ⟨q1, q2⟩ := by simp [q, edivEta, hy, xy, N, q2, r2, q1]
  have hr2_bd : |2 * r2| ≤ N := roundDiv_bound xy.b N hNpos
  have hr1_bd_raw : |2 * ((2 * xy.a + r2) - q1 * (2 * N))| ≤ 2 * N :=
    roundDiv_bound (2 * xy.a + r2) (2 * N) (by omega)
  set r1 := xy.a - q1 * N
  have hr1_bd : |2 * r1 + r2| ≤ N := by
    have hEq : 2 * ((2 * xy.a + r2) - q1 * (2 * N)) = 2 * (2 * r1 + r2) := by
      simp [r1]; ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hr1_bd_raw
    omega
  have hrem_conj : (x - y * q) * conj y = ⟨r1, r2⟩ := by
    rw [sub_mul, mul_assoc, mul_comm q (conj y), ← mul_assoc, mul_conj]
    rw [hq]
    ext <;> simp [xy, N, r1, r2] <;> ring
  have h16 : 16 * normZ ⟨r1, r2⟩ = 4 * (2 * r1 + r2) ^ 2 + 7 * (2 * r2) ^ 2 := by
    simp [normZ]; ring
  have hsq1 : (2 * r1 + r2) ^ 2 ≤ N ^ 2 := by
    have := abs_le.mp hr1_bd; nlinarith
  have hsq2 : (2 * r2) ^ 2 ≤ N ^ 2 := by
    have := abs_le.mp hr2_bd; nlinarith
  have hlt : normZ ⟨r1, r2⟩ < N ^ 2 := by nlinarith
  have hconj_norm : normZ (conj y) = N := by simp [conj, normZ, N]; ring
  have hprod : normZ (x - y * q) * N = normZ ⟨r1, r2⟩ := by
    rw [← hconj_norm, ← normZ_mul, hrem_conj]
  have hres : normZ (x - y * q) < N := by nlinarith
  zify; rw [norm_coe, norm_coe]; exact hres

noncomputable instance : EuclideanDomain EtaRing where
  quotient := edivEta
  quotient_zero x := by simp [edivEta]
  remainder x y := x - y * edivEta x y
  quotient_mul_add_remainder_eq x y := by ring
  r a b := norm a < norm b
  r_wellFounded := InvImage.wf norm wellFounded_lt
  remainder_lt x y hy := norm_emod_lt x y hy
  mul_left_not_lt a b hb := by
    show ¬ norm (a * b) < norm a
    rw [norm_mul]
    have hnb : 1 ≤ norm b := norm_pos hb
    nlinarith

/-- Embedding `ℤ[η] →+* K = Quad7 ℚ` sending `a + bη ↦ (a + b/2) + (b/2)s`. -/
def toK : EtaRing →+* K where
  toFun x := ⟨(x.a : ℚ) + (x.b : ℚ) / 2, (x.b : ℚ) / 2⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp <;> ring

@[category API, AMS 11]
lemma toK_injective : Function.Injective toK := by
  intro x y h
  have him : (x.b : ℚ) / 2 = (y.b : ℚ) / 2 := congr_arg Quad7.im h
  have hb : x.b = y.b := by exact_mod_cast (by linarith : (x.b : ℚ) = (y.b : ℚ))
  have hre : (x.a : ℚ) + (x.b : ℚ) / 2 = (y.a : ℚ) + (y.b : ℚ) / 2 := congr_arg Quad7.re h
  have ha : x.a = y.a := by rw [hb] at hre; exact_mod_cast (by linarith : (x.a : ℚ) = (y.a : ℚ))
  ext <;> assumption

@[category API, AMS 11]
lemma norm_unit_iff (x : EtaRing) : IsUnit x ↔ norm x = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have := congr_arg norm huv
    rw [norm_mul, show norm 1 = 1 by rfl] at this
    exact Nat.eq_one_of_mul_eq_one_right this
  · intro h
    have h1 : x * conj x = 1 := by
      rw [mul_conj, ← norm_coe, h]; rfl
    exact ⟨⟨x, conj x, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-- Every odd prime `p` with `IsSquare (-7 : ZMod p)` splits as `p = a² + 7b²` with `a, b ∈ ℤ`. -/
@[category API, AMS 11]
lemma split_prime_sum_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ a b : ℤ, a ^ 2 + 7 * b ^ 2 = (p : ℤ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ (a + b) % 2 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hsq
  have hr_eq : r ^ 2 = (-7 : ZMod p) := by rw [sq]; exact hr.symm
  have hr0_div : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 + 7) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.natCast_zmod_val]
    rw [hr_eq]; ring
  set r₀ : ℤ := if (r.val : ℤ) % 2 = 0 then (r.val : ℤ) + p else (r.val : ℤ)
  have hp_odd : (p : ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2; omega
  have hr₀_odd : r₀ % 2 = 1 := by
    dsimp only [r₀]; split_ifs with h <;> omega
  have hr₀_div : (p : ℤ) ∣ (r₀ ^ 2 + 7) := by
    dsimp only [r₀]; split_ifs with h
    · obtain ⟨c, hc⟩ := hr0_div
      exact ⟨c + 2 * (r.val : ℤ) + p, by linarith⟩
    · exact hr0_div
  set k : ℤ := (r₀ + 1) / 2
  have hr₀_eq : r₀ = 2 * k - 1 := by omega
  have hk_div : (p : ℤ) ∣ (k ^ 2 - k + 2) := by
    have h4 : r₀ ^ 2 + 7 = 4 * (k ^ 2 - k + 2) := by rw [hr₀_eq]; ring
    rw [h4] at hr₀_div
    have hcop : IsCoprime (p : ℤ) 4 := by
      have : Nat.Coprime p 4 := (hp.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right 2
      exact_mod_cast this.isCoprime
    exact hcop.dvd_of_dvd_mul_left hr₀_div
  set z : EtaRing := ⟨k, -1⟩
  set π : EtaRing := EuclideanDomain.gcd (p : EtaRing) z
  have hπp : π ∣ (p : EtaRing) := EuclideanDomain.gcd_dvd_left _ _
  have hπz : π ∣ z := EuclideanDomain.gcd_dvd_right _ _
  have hnorm_p : norm (p : EtaRing) = p ^ 2 := by
    zify; rw [norm_coe]; simp [normZ, sq]
  have hndvd : norm π ∣ p ^ 2 := by
    obtain ⟨q, hq⟩ := hπp
    rw [← hnorm_p, hq, norm_mul]
    exact dvd_mul_right _ _
  have hcases : norm π = 1 ∨ norm π = p ∨ norm π = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hndvd
    obtain ⟨i, hi, heq⟩ := hndvd
    interval_cases i <;> simp [heq]
  have hne1 : norm π ≠ 1 := by
    intro h1
    have hu : IsUnit π := (norm_unit_iff π).mpr h1
    obtain ⟨u, v, huv⟩ : ∃ u v : EtaRing, u * (p : EtaRing) + v * z = 1 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (p : EtaRing) z
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      refine ⟨w * EuclideanDomain.gcdA (p : EtaRing) z, w * EuclideanDomain.gcdB (p : EtaRing) z, ?_⟩
      calc w * EuclideanDomain.gcdA (p : EtaRing) z * (p : EtaRing) +
              w * EuclideanDomain.gcdB (p : EtaRing) z * z
          = w * ((p : EtaRing) * EuclideanDomain.gcdA (p : EtaRing) z +
              z * EuclideanDomain.gcdB (p : EtaRing) z) := by ring
        _ = w * π := by rw [← hbez]
        _ = 1 := by rw [mul_comm, hw]
    have hz_mul : (p : EtaRing) ∣ z * conj z := by
      rw [mul_conj]
      have hnz : normZ z = k ^ 2 - k + 2 := by simp [z, normZ]; ring
      rw [hnz]
      obtain ⟨c, hc⟩ := hk_div
      refine ⟨(c : EtaRing), ?_⟩
      ext <;> simp [hc]
    have hpdvd_cz : (p : EtaRing) ∣ conj z := by
      have h1' : conj z = (u * conj z) * (p : EtaRing) + v * (z * conj z) := by
        calc conj z = 1 * conj z := (one_mul _).symm
          _ = (u * (p : EtaRing) + v * z) * conj z := by rw [huv]
          _ = (u * conj z) * (p : EtaRing) + v * (z * conj z) := by ring
      rw [h1']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hz_mul v)
    obtain ⟨w, hw⟩ := hpdvd_cz
    have hwb := congr_arg EtaRing.b hw
    simp [conj, z] at hwb
    have hpdvd1 : (p : ℤ) ∣ 1 := ⟨w.b, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hpdvd1
    exact hp.not_dvd_one this
  have hnep2 : norm π ≠ p ^ 2 := by
    intro hp2eq
    obtain ⟨q, hq⟩ := hπp
    have hnq : norm q = 1 := by
      have := congr_arg norm hq
      rw [hnorm_p, norm_mul, hp2eq] at this
      have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have huq : IsUnit q := (norm_unit_iff q).mpr hnq
    obtain ⟨qinv, hqinv⟩ := huq.exists_right_inv
    have hpz : (p : EtaRing) ∣ z := by
      obtain ⟨w, hw⟩ := hπz
      refine ⟨qinv * w, ?_⟩
      calc z = π * w := hw
        _ = π * (q * qinv) * w := by rw [hqinv, mul_one]
        _ = (π * q) * (qinv * w) := by ring
        _ = (p : EtaRing) * (qinv * w) := by rw [← hq]
    obtain ⟨w, hw⟩ := hpz
    have hwb := congr_arg EtaRing.b hw
    simp [z] at hwb
    have hpdvd1 : (p : ℤ) ∣ 1 := ⟨-w.b, by linarith⟩
    have : p ∣ 1 := by exact_mod_cast hpdvd1
    exact hp.not_dvd_one this
  have hnorm_π : norm π = p := by
    rcases hcases with h | h | h
    · exact absurd h hne1
    · exact h
    · exact absurd h hnep2
  have hnz : π.a ^ 2 + π.a * π.b + 2 * π.b ^ 2 = (p : ℤ) := by
    have := norm_coe π; rw [hnorm_π] at this; exact this.symm
  have hmod2_sq : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := fun t => by
    rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp [sq, Int.mul_emod, h]
  have hb_even : π.b % 2 = 0 := by
    by_contra hodd
    have hb1 : π.b % 2 = 1 := by omega
    have hsum_mod : (π.a ^ 2 + π.a * π.b + 2 * π.b ^ 2) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one π.a with ha0 | ha1
      · simp [Int.add_emod, Int.mul_emod, hmod2_sq, ha0, hb1]
      · simp [Int.add_emod, Int.mul_emod, hmod2_sq, ha1, hb1]
    rw [hnz] at hsum_mod; omega
  set b : ℤ := π.b / 2
  set a : ℤ := π.a + b
  have hπb : π.b = 2 * b := by omega
  have hsq_eq : a ^ 2 + 7 * b ^ 2 = (p : ℤ) := by
    have h1 : a ^ 2 + 7 * b ^ 2 = π.a ^ 2 + π.a * (2 * b) + 2 * (2 * b) ^ 2 := by
      dsimp only [a]; ring
    rw [h1, ← hπb, hnz]
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hsq_eq
    have h7p : (7 : ℤ) ∣ (p : ℤ) := ⟨b ^ 2, by linarith⟩
    have : 7 ∣ p := by exact_mod_cast h7p
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp this).symm
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0] at hsq_eq
    have hpsq : (a.natAbs) ^ 2 = p := by
      zify; rw [sq_abs]; linarith
    have : a.natAbs ∣ p := ⟨a.natAbs, by linarith [sq a.natAbs]⟩
    rcases hp.eq_one_or_self_of_dvd _ this with h1 | hself
    · rw [h1] at hpsq; exact hp.ne_one hpsq.symm
    · rw [hself] at hpsq; have := hp.two_le; nlinarith
  have hpar : (a + b) % 2 ≠ 0 := by
    intro hev
    have hsum_mod : (a ^ 2 + 7 * b ^ 2) % 2 = 0 := by
      rw [Int.add_emod, hmod2_sq, Int.mul_emod, hmod2_sq]
      rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1 <;> omega
    rw [hsq_eq] at hsum_mod; omega
  exact ⟨a, b, hsq_eq, ha_ne, hb_ne, hpar⟩

/-- Subring `S = ℤ[η][1/2] ⊂ K = Quad7 ℚ`. -/
def inS (x : K) : Prop := ∃ k : ℕ, ∃ z : EtaRing, (2 : K) ^ k * x = toK z

def S : Subring K where
  carrier := { x | inS x }
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k1, z1, h1⟩ ⟨k2, z2, h2⟩
    refine ⟨k1 + k2, (2 : EtaRing) ^ k2 * z1 + (2 : EtaRing) ^ k1 * z2, ?_⟩
    simp only [map_add, map_mul, map_pow, map_ofNat]
    calc (2 : K) ^ (k1 + k2) * (x + y)
        = (2 : K) ^ k2 * ((2 : K) ^ k1 * x) + (2 : K) ^ k1 * ((2 : K) ^ k2 * y) := by
          rw [pow_add]; ring
      _ = (2 : K) ^ k2 * toK z1 + (2 : K) ^ k1 * toK z2 := by rw [h1, h2]
  mul_mem' := by
    rintro x y ⟨k1, z1, h1⟩ ⟨k2, z2, h2⟩
    refine ⟨k1 + k2, z1 * z2, ?_⟩
    simp only [map_mul]
    calc (2 : K) ^ (k1 + k2) * (x * y)
        = ((2 : K) ^ k1 * x) * ((2 : K) ^ k2 * y) := by rw [pow_add]; ring
      _ = toK z1 * toK z2 := by rw [h1, h2]
  neg_mem' := by
    rintro x ⟨k, z, h⟩
    exact ⟨k, -z, by rw [map_neg, mul_neg, h]⟩

@[category API, AMS 11]
lemma toK_mem_S (z : EtaRing) : toK z ∈ S := ⟨0, z, by simp⟩

@[category API, AMS 11]
lemma half_mem_S : (2 : K)⁻¹ ∈ S := ⟨1, 1, by simp⟩

@[category API, AMS 11]
lemma polyInS_mul {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f * g).coeff i ∈ S := by
  intro i
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hf p.1) (hg p.2)

@[category API, AMS 11]
lemma polyInS_add {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f + g).coeff i ∈ S := fun i => by rw [coeff_add]; exact S.add_mem (hf i) (hg i)

@[category API, AMS 11]
lemma polyInS_sub {f g : K[X]} (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    ∀ i, (f - g).coeff i ∈ S := fun i => by rw [coeff_sub]; exact S.sub_mem (hf i) (hg i)

@[category API, AMS 11]
lemma polyInS_neg {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∀ i, (-f).coeff i ∈ S := fun i => by rw [coeff_neg]; exact S.neg_mem (hf i)

@[category API, AMS 11]
lemma polyInS_pow {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) (n : ℕ) :
    ∀ i, (f ^ n).coeff i ∈ S := by
  induction n with
  | zero => intro i; rw [pow_zero, coeff_one]; split_ifs <;> simp [S.one_mem, S.zero_mem]
  | succ n ih => rw [pow_succ]; exact polyInS_mul ih hf

/-- Prime divisibility Gauss lemma in `EtaRing[X]`. -/
@[category API, AMS 11]
lemma gauss_prime_eta {ϖ : EtaRing} (hϖ : Prime ϖ) {f g : EtaRing[X]}
    (hf : ∃ i, ¬ ϖ ∣ f.coeff i) (hg : ∃ j, ¬ ϖ ∣ g.coeff j) :
    ∃ k, ¬ ϖ ∣ (f * g).coeff k := by
  classical
  let i₀ := Nat.find hf
  let j₀ := Nat.find hg
  have hi₀ : ¬ ϖ ∣ f.coeff i₀ := Nat.find_spec hf
  have hj₀ : ¬ ϖ ∣ g.coeff j₀ := Nat.find_spec hg
  refine ⟨i₀ + j₀, fun hdvd => ?_⟩
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f.coeff x * g.coeff y)] at hdvd
  have hmem : i₀ ∈ Finset.range (i₀ + j₀ + 1) := Finset.mem_range.mpr (by omega)
  have hrest : ϖ ∣ ∑ x ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀,
      f.coeff x * g.coeff (i₀ + j₀ - x) := by
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_erase, Finset.mem_range] at hx
    by_cases hlt : x < i₀
    · exact dvd_mul_of_dvd_left (by_contra fun h => Nat.find_min hf hlt h) _
    · have hlt2 : i₀ + j₀ - x < j₀ := by omega
      exact dvd_mul_of_dvd_right (by_contra fun h => Nat.find_min hg hlt2 h) _
  have hsplit : ∑ x ∈ Finset.range (i₀ + j₀ + 1), f.coeff x * g.coeff (i₀ + j₀ - x) =
      f.coeff i₀ * g.coeff j₀ +
      ∑ x ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀, f.coeff x * g.coeff (i₀ + j₀ - x) := by
    rw [← Finset.add_sum_erase _ (fun x => f.coeff x * g.coeff (i₀ + j₀ - x)) hmem,
      Nat.add_sub_cancel_left]
  rw [hsplit] at hdvd
  have hprod : ϖ ∣ f.coeff i₀ * g.coeff j₀ := (dvd_add_left hrest).mp hdvd
  rcases hϖ.dvd_or_dvd hprod with h1 | h2
  · exact hi₀ h1
  · exact hj₀ h2

/-- Any element `x : K` can be written as `toK z / (n : K)` with `n : ℕ`, `n ≠ 0`. -/
@[category API, AMS 11]
lemma exists_den_K (x : K) : ∃ n : ℕ, n ≠ 0 ∧ ∃ z : EtaRing, (n : K) * x = toK z := by
  let d := 2 * x.re.den * x.im.den
  have hd : d ≠ 0 := by positivity
  have hre : (d : ℚ) * x.re = (2 * x.im.den : ℤ) * x.re.num := by
    have h1 := x.re.mul_den_eq_num
    push_cast [d]
    calc (2 : ℚ) * (x.re.den : ℚ) * (x.im.den : ℚ) * x.re
        = 2 * (x.im.den : ℚ) * (x.re * (x.re.den : ℚ)) := by ring
      _ = 2 * (x.im.den : ℚ) * (x.re.num : ℚ) := by rw [h1]
  have him : (d : ℚ) * x.im = (2 * x.re.den : ℤ) * x.im.num := by
    have h1 := x.im.mul_den_eq_num
    push_cast [d]
    calc (2 : ℚ) * (x.re.den : ℚ) * (x.im.den : ℚ) * x.im
        = 2 * (x.re.den : ℚ) * (x.im * (x.im.den : ℚ)) := by ring
      _ = 2 * (x.re.den : ℚ) * (x.im.num : ℚ) := by rw [h1]
  set bZ : ℤ := 2 * (2 * x.re.den : ℤ) * x.im.num
  set aZ : ℤ := (2 * x.im.den : ℤ) * x.re.num - (2 * x.re.den : ℤ) * x.im.num
  refine ⟨d, hd, ⟨aZ, bZ⟩, ?_⟩
  ext
  · simp only [Quad7.mul_re, Quad7.natCast_re, Quad7.natCast_im, zero_mul, mul_zero, sub_zero,
      toK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hre]; push_cast [aZ, bZ]; ring
  · simp only [Quad7.mul_im, Quad7.natCast_re, Quad7.natCast_im, zero_mul, add_zero,
      toK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [him]; push_cast [bZ]; ring

/-- Any nonzero polynomial `f : K[X]` can be written as `C (toK c) * f = C (toK d) * fP.map toK`
    with `fP : EtaRing[X]` primitive and `c, d : EtaRing` nonzero and coprime. -/
@[category API, AMS 11]
lemma exists_primitive_eta (f : K[X]) (hf : f ≠ 0) :
    ∃ (c d : EtaRing) (fP : EtaRing[X]), c ≠ 0 ∧ d ≠ 0 ∧
      (∀ ϖ : EtaRing, Prime ϖ → ¬ (ϖ ∣ c ∧ ϖ ∣ d)) ∧
      (∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ fP.coeff i) ∧
      C (toK c) * f = C (toK d) * fP.map toK := by
  classical
  have hclear : ∃ (n : ℕ) (f₀ : EtaRing[X]), n ≠ 0 ∧ C (n : K) * f = f₀.map toK := by
    choose nf hnf_ne zf hzf using fun i => exists_den_K (f.coeff i)
    let N : ℕ := ∏ i ∈ Finset.range (f.natDegree + 1), nf i
    have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnf_ne i
    have hN_dvd : ∀ i ∈ Finset.range (f.natDegree + 1), nf i ∣ N := fun i hi =>
      Finset.dvd_prod_of_mem nf hi
    let f₀ : EtaRing[X] := ∑ i ∈ Finset.range (f.natDegree + 1),
      C (((N / nf i : ℕ) : EtaRing) * zf i) * X ^ i
    refine ⟨N, f₀, hN_ne, ?_⟩
    refine Polynomial.ext fun i => ?_
    rw [coeff_C_mul, Polynomial.coeff_map]
    by_cases hi : i ∈ Finset.range (f.natDegree + 1)
    · have hmul : (N / nf i) * nf i = N := Nat.div_mul_cancel (hN_dvd i hi)
      have hf₀i : f₀.coeff i = ((N / nf i : ℕ) : EtaRing) * zf i := by
        simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_pos hi]
      rw [hf₀i, map_mul, map_natCast, ← hzf i, ← mul_assoc, ← Nat.cast_mul, hmul]
    · have hf0 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi; omega)
      have hf₀i : f₀.coeff i = 0 := by
        simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_neg hi]
      simp [hf0, hf₀i]
  obtain ⟨n, f₀, hn_ne, hf₀⟩ := hclear
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hf₀
    have hnK : (n : K) ≠ 0 := fun h => hn_ne (by
      have := congr_arg Quad7.re h
      simp only [Quad7.natCast_re, Quad7.zero_re] at this
      exact_mod_cast this)
    exact hf ((mul_eq_zero.mp hf₀).resolve_left (C_ne_zero.mpr hnK))
  have hprim : ∀ (M : ℕ) (g : EtaRing[X]), g ≠ 0 →
      (∑ i ∈ g.support, norm (g.coeff i)) = M →
      ∃ (d : EtaRing) (fP : EtaRing[X]), d ≠ 0 ∧
        (∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ fP.coeff i) ∧
        g = C d * fP := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro g hg hM
      by_cases hall : ∀ ϖ : EtaRing, Prime ϖ → ∃ i, ¬ ϖ ∣ g.coeff i
      · exact ⟨1, g, one_ne_zero, hall, by simp⟩
      · push Not at hall
        obtain ⟨ϖ, hϖ, hϖg⟩ := hall
        have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
        have hϖ_norm : 2 ≤ norm ϖ := by
          have hpos := norm_pos hϖ_ne
          have hne1 : norm ϖ ≠ 1 := fun h1 => hϖ.not_isUnit ((norm_unit_iff ϖ).mpr h1)
          omega
        choose q hq using hϖg
        let g₁ : EtaRing[X] := ∑ i ∈ g.support, C (q i) * X ^ i
        have hg_eq : g = C ϖ * g₁ := by
          refine Polynomial.ext fun i => ?_
          rw [coeff_C_mul, finsetSum_coeff]
          simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq g.support i]
          by_cases hi : i ∈ g.support
          · rw [if_pos hi, hq i]
          · rw [if_neg hi, mul_zero]; exact Polynomial.notMem_support_iff.mp hi
        have hg₁_ne : g₁ ≠ 0 := fun h0 => hg (by rw [hg_eq, h0, mul_zero])
        have hsup : g₁.support = g.support := by
          ext i
          simp only [Polynomial.mem_support_iff, hg_eq, coeff_C_mul]
          constructor
          · intro h1 h2; exact h1 ((mul_eq_zero.mp h2).resolve_left hϖ_ne)
          · intro h1 h2; exact h1 (by rw [h2, mul_zero])
        have hsum_eq : ∑ i ∈ g.support, norm (g.coeff i) =
            norm ϖ * ∑ i ∈ g₁.support, norm (g₁.coeff i) := by
          rw [hsup, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_eq, coeff_C_mul, norm_mul]
        have hsum_pos : 0 < ∑ i ∈ g₁.support, norm (g₁.coeff i) := by
          obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hg₁_ne
          have hpos := norm_pos (Polynomial.mem_support_iff.mp hi)
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, hpos⟩
        have hlt : ∑ i ∈ g₁.support, norm (g₁.coeff i) < M := by
          rw [← hM, hsum_eq]; nlinarith
        obtain ⟨d₁, fP, hd₁, hpfP, hg₁_eq⟩ := ih _ hlt g₁ hg₁_ne rfl
        refine ⟨ϖ * d₁, fP, mul_ne_zero hϖ_ne hd₁, hpfP, ?_⟩
        rw [hg_eq, hg₁_eq, map_mul, mul_assoc]
  obtain ⟨d₀, fP, hd₀_ne, hpfP, hf₀_eq⟩ := hprim _ f₀ hf₀_ne rfl
  let c₀ : EtaRing := (n : EtaRing)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h; have := congr_arg EtaRing.a h; simp [c₀] at this; exact hn_ne this
  let g : EtaRing := EuclideanDomain.gcd c₀ d₀
  have hg_ne : g ≠ 0 := fun hg0 => hc₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1
  obtain ⟨c, hc_eq⟩ := EuclideanDomain.gcd_dvd_left c₀ d₀
  obtain ⟨d, hd_eq⟩ := EuclideanDomain.gcd_dvd_right c₀ d₀
  have hc_ne : c ≠ 0 := fun h => hc₀_ne (by rw [hc_eq, h, mul_zero])
  have hd_ne : d ≠ 0 := fun h => hd₀_ne (by rw [hd_eq, h, mul_zero])
  have hcop : ∀ ϖ : EtaRing, Prime ϖ → ¬ (ϖ ∣ c ∧ ϖ ∣ d) := by
    intro ϖ hϖ ⟨h1, h2⟩
    have hgdvd : g * ϖ ∣ g := by
      have hdvd1 : g * ϖ ∣ c₀ := by rw [hc_eq]; exact mul_dvd_mul_left g h1
      have hdvd2 : g * ϖ ∣ d₀ := by rw [hd_eq]; exact mul_dvd_mul_left g h2
      exact EuclideanDomain.dvd_gcd hdvd1 hdvd2
    obtain ⟨w, hw⟩ := hgdvd
    have h1eq : ϖ * w = 1 := mul_left_cancel₀ hg_ne (by linear_combination -hw)
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨w, h1eq.symm⟩)
  have hfin : C (toK c) * f = C (toK d) * fP.map toK := by
    have h1 : C (toK g) * (C (toK c) * f) = C (toK g) * (C (toK d) * fP.map toK) := by
      calc C (toK g) * (C (toK c) * f)
          = C (toK c₀) * f := by rw [← mul_assoc, ← map_mul, ← map_mul, ← hc_eq]
        _ = f₀.map toK := by simpa [c₀] using hf₀
        _ = C (toK d₀) * fP.map toK := by rw [hf₀_eq, Polynomial.map_mul, Polynomial.map_C]
        _ = C (toK g) * (C (toK d) * fP.map toK) := by
          rw [← mul_assoc, ← map_mul, ← map_mul, ← hd_eq]
    have hgK : C (toK g) ≠ 0 := C_ne_zero.mpr (fun h => hg_ne (toK_injective (by simpa using h)))
    exact mul_left_cancel₀ hgK h1
  exact ⟨c, d, fP, hc_ne, hd_ne, hcop, hpfP, hfin⟩

/-- If every prime factor of nonzero `z : EtaRing` divides `2`, then `z ∣ 2 ^ m` for some `m`. -/
@[category API, AMS 11]
lemma dvd_two_pow_of_prime_dvd_two (z : EtaRing) (hz : z ≠ 0)
    (h2 : ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ z → ϖ ∣ 2) :
    ∃ m : ℕ, z ∣ (2 : EtaRing) ^ m := by
  suffices ∀ (M : ℕ) (x : EtaRing), norm x = M → x ≠ 0 →
      (∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ x → ϖ ∣ 2) → ∃ m : ℕ, x ∣ (2 : EtaRing) ^ m from
    this (norm z) z rfl hz h2
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro x hM hx hx2
    by_cases hu : IsUnit x
    · exact ⟨0, by rw [pow_zero]; exact hu.dvd⟩
    · have hex : ∃ n : ℕ, 1 < n ∧ ∃ y : EtaRing, y ∣ x ∧ norm y = n := by
        refine ⟨norm x, ?_, x, dvd_refl x, rfl⟩
        have hpos := norm_pos hx
        have hne1 : norm x ≠ 1 := fun h1 => hu ((norm_unit_iff x).mpr h1)
        omega
      classical
      let n₀ := Nat.find hex
      have hn₀_spec := Nat.find_spec hex
      obtain ⟨ϖ, hϖx, hϖn⟩ := hn₀_spec.2
      have hϖ_ne : ϖ ≠ 0 := fun h0 => hx (zero_dvd_iff.mp (h0 ▸ hϖx))
      have hϖ_notu : ¬ IsUnit ϖ := fun h => by
        have := (norm_unit_iff ϖ).mp h; omega
      have hϖ_irr : Irreducible ϖ := by
        refine ⟨hϖ_notu, fun a b hab => ?_⟩
        by_contra hneither
        push Not at hneither
        have ha_ne : a ≠ 0 := fun h0 => hϖ_ne (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 => hϖ_ne (by rw [hab, h0, mul_zero])
        have ha_gt : 1 < norm a := by
          have := norm_pos ha_ne
          have h1 : norm a ≠ 1 := fun h => hneither.1 ((norm_unit_iff a).mpr h)
          omega
        have hb_gt : 1 < norm b := by
          have := norm_pos hb_ne
          have h1 : norm b ≠ 1 := fun h => hneither.2 ((norm_unit_iff b).mpr h)
          omega
        have hmul_n : norm a * norm b = n₀ := by rw [← norm_mul, ← hab, hϖn]
        have ha_lt : norm a < n₀ := by nlinarith
        have hmin := Nat.find_min hex ha_lt
        exact hmin ⟨ha_gt, a, dvd_trans ⟨b, hab⟩ hϖx, rfl⟩
      have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ_irr
      have hϖ2 : ϖ ∣ 2 := hx2 ϖ hϖ_prime hϖx
      obtain ⟨y, hy⟩ := hϖx
      have hy_ne : y ≠ 0 := fun h0 => hx (by rw [hy, h0, mul_zero])
      have hy_lt : norm y < M := by
        rw [← hM, hy, norm_mul, hϖn]
        have := norm_pos hy_ne
        have := hn₀_spec.1
        nlinarith
      obtain ⟨m, hm⟩ := ih (norm y) hy_lt y rfl hy_ne (fun q hq hqy =>
        hx2 q hq (dvd_trans hqy ⟨ϖ, by rw [hy, mul_comm]⟩))
      refine ⟨m + 1, ?_⟩
      rw [hy, pow_succ']
      exact mul_dvd_mul hϖ2 hm

/-- Clear powers of `2` from a polynomial in `S[X]`. -/
@[category API, AMS 11]
lemma poly_inS_clear_two {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∃ (k : ℕ) (f₀ : EtaRing[X]), C ((2 : K) ^ k) * f = f₀.map toK := by
  classical
  choose kf zf hzf using fun i => hf i
  let Kmax : ℕ := (Finset.range (f.natDegree + 1)).sup kf
  have hle : ∀ i ∈ Finset.range (f.natDegree + 1), kf i ≤ Kmax := fun i hi =>
    Finset.le_sup hi
  let f₀ : EtaRing[X] := ∑ i ∈ Finset.range (f.natDegree + 1),
    C ((2 : EtaRing) ^ (Kmax - kf i) * zf i) * X ^ i
  refine ⟨Kmax, f₀, ?_⟩
  refine Polynomial.ext fun i => ?_
  rw [coeff_C_mul, Polynomial.coeff_map]
  by_cases hi : i ∈ Finset.range (f.natDegree + 1)
  · have hf₀i : f₀.coeff i = (2 : EtaRing) ^ (Kmax - kf i) * zf i := by
      simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_pos hi]
    rw [hf₀i, map_mul, map_pow, map_ofNat, ← hzf i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hle i hi)]
  · have hf0 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hi; omega)
    have hf₀i : f₀.coeff i = 0 := by
      simp only [f₀, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (range (f.natDegree + 1)) i, if_neg hi]
    simp [hf0, hf₀i]

/-- Gauss's Lemma for `S[X]` (factorization): if `A * B ∈ S[X]` and `A(0) = B(0) = 1`,
    then `A ∈ S[X]` and `B ∈ S[X]`. -/
@[category API, AMS 11]
lemma gauss_mul_inS {A B : K[X]} (hAB : ∀ i, (A * B).coeff i ∈ S)
    (hA0 : A.eval 0 = 1) (hB0 : B.eval 0 = 1) :
    (∀ i, A.coeff i ∈ S) ∧ (∀ i, B.coeff i ∈ S) := by
  have hAne : A ≠ 0 := fun h => by rw [h, eval_zero] at hA0; exact zero_ne_one hA0
  have hBne : B ≠ 0 := fun h => by rw [h, eval_zero] at hB0; exact zero_ne_one hB0
  obtain ⟨cA, dA, AP, hcA, hdA, _, hAP_prim, hAP_eq⟩ := exists_primitive_eta A hAne
  obtain ⟨cB, dB, BP, hcB, hdB, _, hBP_prim, hBP_eq⟩ := exists_primitive_eta B hBne
  have hcA_eq : cA = dA * AP.coeff 0 := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hAP_eq
    rw [coeff_C_mul, coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hA0, mul_one] at h0
    exact toK_injective (by simpa [map_mul] using h0)
  have hcB_eq : cB = dB * BP.coeff 0 := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hBP_eq
    rw [coeff_C_mul, coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hB0, mul_one] at h0
    exact toK_injective (by simpa [map_mul] using h0)
  have hAP0_ne : AP.coeff 0 ≠ 0 := fun h0 => hcA (by rw [hcA_eq, h0, mul_zero])
  have hBP0_ne : BP.coeff 0 ≠ 0 := fun h0 => hcB (by rw [hcB_eq, h0, mul_zero])
  have hA_clean : C (toK (AP.coeff 0)) * A = AP.map toK := by
    have hdAK : C (toK dA) ≠ 0 := C_ne_zero.mpr (fun h => hdA (toK_injective (by simpa using h)))
    apply mul_left_cancel₀ hdAK
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hcA_eq, hAP_eq]
  have hB_clean : C (toK (BP.coeff 0)) * B = BP.map toK := by
    have hdBK : C (toK dB) ≠ 0 := C_ne_zero.mpr (fun h => hdB (toK_injective (by simpa using h)))
    apply mul_left_cancel₀ hdBK
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hcB_eq, hBP_eq]
  obtain ⟨k, F, hF⟩ := poly_inS_clear_two hAB
  have hEq_eta : C (AP.coeff 0 * BP.coeff 0) * F = C ((2 : EtaRing) ^ k) * (AP * BP) := by
    have hmap : (C (AP.coeff 0 * BP.coeff 0) * F).map toK =
        (C ((2 : EtaRing) ^ k) * (AP * BP)).map toK := by
      have hC1 : (C (AP.coeff 0 * BP.coeff 0)).map toK =
          C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) := by
        rw [Polynomial.map_C, map_mul, map_mul]
      have hC2 : (C ((2 : EtaRing) ^ k)).map toK = C ((2 : K) ^ k) := by
        rw [Polynomial.map_C, map_pow, map_ofNat]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hC1, hC2]
      calc C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) * F.map toK
          = C (toK (AP.coeff 0)) * C (toK (BP.coeff 0)) * (C ((2 : K) ^ k) * (A * B)) := by rw [hF]
        _ = C ((2 : K) ^ k) * ((C (toK (AP.coeff 0)) * A) * (C (toK (BP.coeff 0)) * B)) := by ring
        _ = C ((2 : K) ^ k) * (AP.map toK * BP.map toK) := by rw [hA_clean, hB_clean]
    refine Polynomial.ext fun i => toK_injective ?_
    have := congr_arg (fun p : K[X] => p.coeff i) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
    exact this
  have h2_prime_dvd : ∀ z : EtaRing, z = AP.coeff 0 ∨ z = BP.coeff 0 →
      ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ z → ϖ ∣ 2 := by
    intro z hz ϖ hϖ hϖz
    by_contra hnot2
    have hϖ_prod : ϖ ∣ AP.coeff 0 * BP.coeff 0 := by
      rcases hz with rfl | rfl
      · exact dvd_mul_of_dvd_left hϖz _
      · exact dvd_mul_of_dvd_right hϖz _
    obtain ⟨j, hj⟩ := gauss_prime_eta hϖ (hAP_prim ϖ hϖ) (hBP_prim ϖ hϖ)
    have hcoeff := congr_arg (fun p : EtaRing[X] => p.coeff j) hEq_eta
    simp only [coeff_C_mul] at hcoeff
    have hϖ_rhs : ϖ ∣ (2 : EtaRing) ^ k * (AP * BP).coeff j := by
      rw [← hcoeff]; exact dvd_mul_of_dvd_left hϖ_prod _
    rcases hϖ.dvd_or_dvd hϖ_rhs with h2k | hprod
    · exact hnot2 (hϖ.dvd_of_dvd_pow h2k)
    · exact hj hprod
  obtain ⟨mA, uA, huA⟩ := dvd_two_pow_of_prime_dvd_two (AP.coeff 0) hAP0_ne
    (h2_prime_dvd _ (Or.inl rfl))
  obtain ⟨mB, uB, huB⟩ := dvd_two_pow_of_prime_dvd_two (BP.coeff 0) hBP0_ne
    (h2_prime_dvd _ (Or.inr rfl))
  constructor
  · intro i
    refine ⟨mA, uA * AP.coeff i, ?_⟩
    have h1 := congr_arg (fun p : K[X] => p.coeff i) hA_clean
    simp only [coeff_C_mul, Polynomial.coeff_map] at h1
    rw [map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm uA, ← huA, map_pow, map_ofNat]
  · intro i
    refine ⟨mB, uB * BP.coeff i, ?_⟩
    have h1 := congr_arg (fun p : K[X] => p.coeff i) hB_clean
    simp only [coeff_C_mul, Polynomial.coeff_map] at h1
    rw [map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm uB, ← huB, map_pow, map_ofNat]

/-- Gauss's Lemma for `S[X]` (division): if `A * B ∈ S[X]`, `B ∈ S[X]`, and `B(0) = 1`,
    then `A ∈ S[X]`. -/
@[category API, AMS 11]
lemma gauss_div_inS {A B : K[X]} (hAB : ∀ i, (A * B).coeff i ∈ S)
    (hB : ∀ i, B.coeff i ∈ S) (hB0 : B.eval 0 = 1) :
    ∀ i, A.coeff i ∈ S := by
  by_cases hA0 : A = 0
  · intro i; rw [hA0, coeff_zero]; exact S.zero_mem
  obtain ⟨c, d, AP, hc, hd, hcop, hAP_prim, hAP_eq⟩ := exists_primitive_eta A hA0
  obtain ⟨kB, BP, hBP⟩ := poly_inS_clear_two hB
  obtain ⟨kF, F, hF⟩ := poly_inS_clear_two hAB
  have hBP0 : BP.coeff 0 = (2 : EtaRing) ^ kB := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hBP
    rw [coeff_C_mul, Polynomial.coeff_map, coeff_zero_eq_eval_zero, hB0, mul_one] at h0
    exact toK_injective (by simpa [map_pow, map_ofNat] using h0.symm)
  have hEq_eta : C (c * (2 : EtaRing) ^ kB) * F = C (d * (2 : EtaRing) ^ kF) * (AP * BP) := by
    have hmap : (C (c * (2 : EtaRing) ^ kB) * F).map toK =
        (C (d * (2 : EtaRing) ^ kF) * (AP * BP)).map toK := by
      have hC1 : (C (c * (2 : EtaRing) ^ kB)).map toK = C (toK c) * C ((2 : K) ^ kB) := by
        rw [Polynomial.map_C, map_mul, map_pow, map_ofNat, map_mul]
      have hC2 : (C (d * (2 : EtaRing) ^ kF)).map toK = C (toK d) * C ((2 : K) ^ kF) := by
        rw [Polynomial.map_C, map_mul, map_pow, map_ofNat, map_mul]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hC1, hC2]
      calc C (toK c) * C ((2 : K) ^ kB) * F.map toK
          = C (toK c) * C ((2 : K) ^ kB) * (C ((2 : K) ^ kF) * (A * B)) := by rw [hF]
        _ = C ((2 : K) ^ kF) * ((C (toK c) * A) * (C ((2 : K) ^ kB) * B)) := by ring
        _ = C ((2 : K) ^ kF) * ((C (toK d) * AP.map toK) * BP.map toK) := by rw [hAP_eq, hBP]
        _ = C (toK d) * C ((2 : K) ^ kF) * (AP.map toK * BP.map toK) := by ring
    refine Polynomial.ext fun i => toK_injective ?_
    have := congr_arg (fun p : K[X] => p.coeff i) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at this
    exact this
  have hc2 : ∀ ϖ : EtaRing, Prime ϖ → ϖ ∣ c → ϖ ∣ 2 := by
    intro ϖ hϖ hϖc
    by_contra hnot2
    have hϖBP : ∃ j, ¬ ϖ ∣ BP.coeff j := ⟨0, fun h => by
      rw [hBP0] at h; exact hnot2 (hϖ.dvd_of_dvd_pow h)⟩
    obtain ⟨j, hj⟩ := gauss_prime_eta hϖ (hAP_prim ϖ hϖ) hϖBP
    have hcoeff := congr_arg (fun p : EtaRing[X] => p.coeff j) hEq_eta
    simp only [coeff_C_mul] at hcoeff
    have hϖ_rhs : ϖ ∣ d * (2 : EtaRing) ^ kF * (AP * BP).coeff j := by
      rw [← hcoeff]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hϖc _) _
    rcases hϖ.dvd_or_dvd hϖ_rhs with hd2 | hprod
    · rcases hϖ.dvd_or_dvd hd2 with hϖd | h2k
      · exact hcop ϖ hϖ ⟨hϖc, hϖd⟩
      · exact hnot2 (hϖ.dvd_of_dvd_pow h2k)
    · exact hj hprod
  obtain ⟨m, u, hu⟩ := dvd_two_pow_of_prime_dvd_two c hc hc2
  intro i
  refine ⟨m, u * (d * AP.coeff i), ?_⟩
  have h1 := congr_arg (fun p : K[X] => p.coeff i) hAP_eq
  simp only [coeff_C_mul, Polynomial.coeff_map] at h1
  rw [map_mul, map_mul, ← h1, ← mul_assoc, ← map_mul, mul_comm u, ← hu, map_pow, map_ofNat]

/-- Ring homomorphism `ℤ[η] →+* R` for any `CommRing R` with `2 * inv2 = 1` and `s₀ ^ 2 = -7`. -/
noncomputable def evalEta {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) : EtaRing →+* R where
  toFun z := (z.a : R) + (z.b : R) * ((1 + s₀) * inv2)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_a, mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have h4 : (4 : R) * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2
    have hη : ((1 + s₀) * inv2) ^ 2 = (1 + s₀) * inv2 - 2 := by
      linear_combination inv2 ^ 2 * hs + (1 + s₀) * inv2 * h2 - 2 * h4
    linear_combination (x.b : R) * (y.b : R) * hη.symm

@[category API, AMS 11]
lemma evalEta_two {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalEta inv2 s₀ h2 hs 2 = 2 := by
  change ((2 : EtaRing).a : R) + ((2 : EtaRing).b : R) * ((1 + s₀) * inv2) = 2
  simp

noncomputable def evalSFun {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) (x : S) : R :=
  let h : inS (x : K) := x.2
  inv2 ^ (Classical.choose h) * evalEta inv2 s₀ h2 hs (Classical.choose (Classical.choose_spec h))

@[category API, AMS 11]
lemma evalSFun_spec {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    (x : S) (k : ℕ) (z : EtaRing) (hz : (2 : K) ^ k * (x : K) = toK z) :
    evalSFun inv2 s₀ h2 hs x = inv2 ^ k * evalEta inv2 s₀ h2 hs z := by
  unfold evalSFun
  set h : inS (x : K) := x.2
  set kx := Classical.choose h
  set zx := Classical.choose (Classical.choose_spec h)
  have hx : (2 : K) ^ kx * (x : K) = toK zx := Classical.choose_spec (Classical.choose_spec h)
  have hrel : (2 : EtaRing) ^ k * zx = (2 : EtaRing) ^ kx * z := by
    apply toK_injective
    simp only [map_mul, map_pow, map_ofNat, ← hx, ← hz]; ring
  have hrelR := congr_arg (evalEta inv2 s₀ h2 hs) hrel
  simp only [map_mul, map_pow, evalEta_two] at hrelR
  have hc : ∀ n : ℕ, inv2 ^ n * (2 : R) ^ n = 1 := fun n => by
    rw [← mul_pow, mul_comm inv2, h2, one_pow]
  calc inv2 ^ kx * evalEta inv2 s₀ h2 hs zx
      = inv2 ^ kx * (inv2 ^ k * (2 : R) ^ k) * evalEta inv2 s₀ h2 hs zx := by rw [hc, mul_one]
    _ = inv2 ^ kx * inv2 ^ k * ((2 : R) ^ k * evalEta inv2 s₀ h2 hs zx) := by ring
    _ = inv2 ^ kx * inv2 ^ k * ((2 : R) ^ kx * evalEta inv2 s₀ h2 hs z) := by rw [hrelR]
    _ = (inv2 ^ kx * (2 : R) ^ kx) * (inv2 ^ k * evalEta inv2 s₀ h2 hs z) := by ring
    _ = inv2 ^ k * evalEta inv2 s₀ h2 hs z := by rw [hc, one_mul]

noncomputable def evalS {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) : S →+* R where
  toFun := evalSFun inv2 s₀ h2 hs
  map_one' := by
    rw [evalSFun_spec inv2 s₀ h2 hs 1 0 1 (by simp)]
    simp
  map_zero' := by
    rw [evalSFun_spec inv2 s₀ h2 hs 0 0 0 (by simp)]
    simp
  map_add' x y := by
    obtain ⟨kx, zx, hx⟩ := x.2
    obtain ⟨ky, zy, hy⟩ := y.2
    have hxy : (2 : K) ^ (kx + ky) * ((x + y : S) : K) =
        toK ((2 : EtaRing) ^ ky * zx + (2 : EtaRing) ^ kx * zy) := by
      simp only [Subring.coe_add, map_add, map_mul, map_pow, map_ofNat]
      calc (2 : K) ^ (kx + ky) * ((x : K) + (y : K))
          = (2 : K) ^ ky * ((2 : K) ^ kx * (x : K)) + (2 : K) ^ kx * ((2 : K) ^ ky * (y : K)) := by
            rw [pow_add]; ring
        _ = (2 : K) ^ ky * toK zx + (2 : K) ^ kx * toK zy := by rw [hx, hy]
    rw [evalSFun_spec inv2 s₀ h2 hs (x + y) (kx + ky) _ hxy,
      evalSFun_spec inv2 s₀ h2 hs x kx zx hx,
      evalSFun_spec inv2 s₀ h2 hs y ky zy hy]
    simp only [map_add, map_mul, map_pow, evalEta_two]
    have hc : ∀ n : ℕ, inv2 ^ n * (2 : R) ^ n = 1 := fun n => by
      rw [← mul_pow, mul_comm inv2, h2, one_pow]
    calc inv2 ^ (kx + ky) * ((2 : R) ^ ky * evalEta inv2 s₀ h2 hs zx +
            (2 : R) ^ kx * evalEta inv2 s₀ h2 hs zy)
        = (inv2 ^ ky * (2 : R) ^ ky) * (inv2 ^ kx * evalEta inv2 s₀ h2 hs zx) +
          (inv2 ^ kx * (2 : R) ^ kx) * (inv2 ^ ky * evalEta inv2 s₀ h2 hs zy) := by
          rw [pow_add]; ring
      _ = inv2 ^ kx * evalEta inv2 s₀ h2 hs zx + inv2 ^ ky * evalEta inv2 s₀ h2 hs zy := by
          rw [hc, hc, one_mul, one_mul]
  map_mul' x y := by
    obtain ⟨kx, zx, hx⟩ := x.2
    obtain ⟨ky, zy, hy⟩ := y.2
    have hxy : (2 : K) ^ (kx + ky) * ((x * y : S) : K) = toK (zx * zy) := by
      simp only [Subring.coe_mul, map_mul]
      calc (2 : K) ^ (kx + ky) * ((x : K) * (y : K))
          = ((2 : K) ^ kx * (x : K)) * ((2 : K) ^ ky * (y : K)) := by rw [pow_add]; ring
        _ = toK zx * toK zy := by rw [hx, hy]
    rw [evalSFun_spec inv2 s₀ h2 hs (x * y) (kx + ky) _ hxy,
      evalSFun_spec inv2 s₀ h2 hs x kx zx hx,
      evalSFun_spec inv2 s₀ h2 hs y ky zy hy, map_mul, pow_add]
    ring

@[category API, AMS 11]
lemma evalS_spec {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    (x : S) (k : ℕ) (z : EtaRing) (hz : (2 : K) ^ k * (x : K) = toK z) :
    evalS inv2 s₀ h2 hs x = inv2 ^ k * evalEta inv2 s₀ h2 hs z :=
  evalSFun_spec inv2 s₀ h2 hs x k z hz

@[category API, AMS 11]
lemma evalS_s {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨Quad7.s, ⟨0, ⟨-1, 2⟩, by ext <;> simp [toK]⟩⟩ = s₀ := by
  rw [evalS_spec inv2 s₀ h2 hs _ 0 ⟨-1, 2⟩ (by ext <;> simp [toK])]
  simp only [pow_zero, one_mul, evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  linear_combination (1 + s₀) * h2

end EtaRing

/- ### Module 2: Constants, Legendre Generating Function, and Formal Jacobi ODE -/

section Module2

open EtaRing

/-- `x₁ = (15 + 3s)/16 ∈ K`. -/
def x1K : K := ⟨15 / 16, 3 / 16⟩

/-- `u₁ = (1 - 3s)/32 ∈ K`, so `x₁ = 1 - 2 u₁`. -/
def u1K : K := ⟨1 / 32, -3 / 32⟩

@[category API, AMS 11]
lemma x1K_eq : x1K = 1 - 2 * u1K := by
  ext <;> norm_num [x1K, u1K]

@[category API, AMS 11]
lemma x1K_mem_S : x1K ∈ S :=
  ⟨4, ⟨12, 6⟩, by ext <;> norm_num [x1K, toK]⟩

@[category API, AMS 11]
lemma u1K_mem_S : u1K ∈ S :=
  ⟨5, ⟨4, -6⟩, by ext <;> norm_num [u1K, toK]⟩

@[category API, AMS 11]
lemma evalS_u1K {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨u1K, u1K_mem_S⟩ = (1 - 3 * s₀) * inv2 ^ 5 := by
  rw [evalS_spec inv2 s₀ h2 hs _ 5 ⟨4, -6⟩ (by ext <;> norm_num [u1K, toK])]
  simp only [evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Int.cast_ofNat, Int.cast_neg]
  linear_combination -3 * (1 + s₀) * inv2 ^ 5 * h2

@[category API, AMS 11]
lemma evalS_x1K {R : Type*} [CommRing R] (inv2 s₀ : R)
    (h2 : (2 : R) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    evalS inv2 s₀ h2 hs ⟨x1K, x1K_mem_S⟩ = 1 - 2 * ((1 - 3 * s₀) * inv2 ^ 5) := by
  have hx : (⟨x1K, x1K_mem_S⟩ : S) = 1 - 2 * ⟨u1K, u1K_mem_S⟩ := by
    apply Subtype.ext
    change x1K = 1 - 2 * u1K
    exact x1K_eq
  rw [hx, map_sub, map_one, map_mul, map_ofNat, evalS_u1K]

/-- The Jacobi quartic polynomial `P(t) = 1 - 2 x₁ t² + t⁴ ∈ K[X]`. -/
noncomputable def P_K : K[X] := 1 - C (2 * x1K) * X ^ 2 + X ^ 4

@[category API, AMS 11]
lemma P_K_inS (i : ℕ) : P_K.coeff i ∈ S := by
  have h2S : (2 : K) ∈ S := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    exact S.add_mem S.one_mem S.one_mem
  have h2x : 2 * x1K ∈ S := S.mul_mem h2S x1K_mem_S
  simp only [P_K, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  refine S.add_mem (S.sub_mem ?_ (S.mul_mem h2x ?_)) ?_
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  · split_ifs <;> [exact S.one_mem; exact S.zero_mem]

@[category API, AMS 11]
lemma P_K_eval_zero : P_K.eval 0 = 1 := by
  simp [P_K]

@[category API, AMS 11]
lemma P_K_natDegree : P_K.natDegree = 4 := by
  have h1 : (1 - C (2 * x1K) * X ^ 2 : K[X]).natDegree < (X ^ 4 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · simp
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  rw [P_K, natDegree_add_eq_right_of_natDegree_lt h1, natDegree_X_pow]

@[category API, AMS 11]
lemma P_K_coeff_four : P_K.coeff 4 = 1 := by
  simp only [P_K, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  norm_num

/- #### Lightweight formal derivative on `PowerSeries R` -/

@[category API, AMS 11]
lemma ps_coeff_mul_eq {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

noncomputable def psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f

@[category API, AMS 11, simp] lemma coeff_psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

@[category API, AMS 11]
lemma psDeriv_zero {R : Type*} [CommRing R] : psDeriv (0 : PowerSeries R) = 0 := by
  refine PowerSeries.ext fun n => ?_; simp

@[category API, AMS 11]
lemma psDeriv_C {R : Type*} [CommRing R] (c : R) : psDeriv (PowerSeries.C c) = 0 := by
  refine PowerSeries.ext fun n => ?_; simp

@[category API, AMS 11]
lemma psDeriv_one {R : Type*} [CommRing R] : psDeriv (1 : PowerSeries R) = 0 := by
  rw [← map_one PowerSeries.C]; exact psDeriv_C 1

@[category API, AMS 11]
lemma psDeriv_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  refine PowerSeries.ext fun n => ?_; simp [mul_add]

@[category API, AMS 11]
lemma psDeriv_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    psDeriv (-f) = -psDeriv f := by
  refine PowerSeries.ext fun n => ?_; simp

@[category API, AMS 11]
lemma psDeriv_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  refine PowerSeries.ext fun n => ?_; simp [mul_sub]

@[category API, AMS 11]
lemma psDeriv_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_psDeriv, map_add, ps_coeff_mul_eq, ps_coeff_mul_eq, ps_coeff_mul_eq, Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : R) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) =
      (k : R) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
      PowerSeries.coeff k f * (((n + 1 - k : ℕ) : R) * PowerSeries.coeff (n + 1 - k) g) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hadd : (k : R) + ((n + 1 - k : ℕ) : R) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : k ≤ n + 1)]
    rw [← hadd]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [coeff_psDeriv, Nat.succ_sub_succ]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub, coeff_psDeriv]

@[category API, AMS 11]
lemma psDeriv_C_mul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psDeriv (PowerSeries.C c * f) = PowerSeries.C c * psDeriv f := by
  rw [psDeriv_mul, psDeriv_C, zero_mul, zero_add]

@[category API, AMS 11]
lemma psDeriv_pow {R : Type*} [CommRing R] (f : PowerSeries R) :
    ∀ k : ℕ, psDeriv (f ^ k) = PowerSeries.C (k : R) * f ^ (k - 1) * psDeriv f
  | 0 => by simp [psDeriv_one]
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, psDeriv_mul, psDeriv_pow f (k + 1)]
    have h1 : (k + 2 - 1 : ℕ) = k + 1 := by omega
    have h2 : (k + 1 - 1 : ℕ) = k := by omega
    rw [h1, h2]
    have hC : PowerSeries.C ((k + 2 : ℕ) : R) = PowerSeries.C ((k + 1 : ℕ) : R) + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      congr 1; push_cast; ring
    rw [hC, pow_succ]
    ring

@[category API, AMS 11]
lemma ps_rescale_C {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  refine PowerSeries.ext fun n => ?_
  cases n <;> simp

@[category API, AMS 11]
lemma ps_constantCoeff_rescale {R : Type*} [CommRing R] (a : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp

@[category API, AMS 11]
lemma psDeriv_rescale {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psDeriv (PowerSeries.rescale c f) = PowerSeries.C c * PowerSeries.rescale c (psDeriv f) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_psDeriv, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, pow_succ']
  ring

@[category API, AMS 11]
lemma psDeriv_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (f : PowerSeries R)
    (hd : psDeriv f = 0) : f = PowerSeries.C (PowerSeries.coeff 0 f) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m)]
    have h := congr_arg (PowerSeries.coeff m) hd
    simp only [coeff_psDeriv, map_zero] at h
    have hne : ((m + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (mul_eq_zero.mp h).resolve_left hne

@[category API, AMS 11]
lemma psDeriv_aeval {R : Type*} [CommRing R] (f : R[X]) (g : PowerSeries R) :
    psDeriv (Polynomial.aeval g f) = Polynomial.aeval g (Polynomial.derivative f) * psDeriv g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, psDeriv_add, hp, hq, add_mul]
  | monomial n a =>
    have hsmul : ∀ (c : R) (h : PowerSeries R), c • h = PowerSeries.C c * h := fun c h => by
      refine PowerSeries.ext fun k => ?_; simp
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Algebra.algebraMap_eq_smul_one, hsmul, mul_one]
    rw [psDeriv_C_mul, psDeriv_pow]
    cases n with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.succ_sub_one, map_mul, map_natCast]
      ring

/- #### Legendre polynomial 3-term recurrence and generating function -/

@[category API, AMS 11]
lemma nat_choose_succ_right_eq (m j : ℕ) :
    (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
  by_cases h : j ≤ m
  · have h1 := Nat.choose_mul_succ_eq m (j + 1)
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, Nat.choose_succ_succ, add_mul] at h1
    have hadd : (j + 1) + (m - j) = m + 1 := by omega
    nlinarith
  · have h1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

@[category API, AMS 11]
lemma nat_choose_succ_succ_mul (m j : ℕ) :
    (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
  by_cases h : j ≤ m
  · rw [Nat.choose_succ_succ, mul_add, nat_choose_succ_right_eq]
    have hadd : (j + 1) + (m - j) = m + 1 := by omega
    calc (j + 1) * m.choose j + (m - j) * m.choose j
        = ((j + 1) + (m - j)) * m.choose j := by ring
      _ = (m + 1) * m.choose j := by rw [hadd]
  · have h1 : (m + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

@[category API, AMS 11]
lemma rat_choose_succ_right (m j : ℕ) :
    ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) = ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := by
  by_cases h : j ≤ m
  · have hcast : ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) =
        ((m - j : ℕ) : ℚ) * (m.choose j : ℚ) := by exact_mod_cast nat_choose_succ_right_eq m j
    rw [Nat.cast_sub h] at hcast
    exact hcast
  · have h1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

@[category API, AMS 11]
lemma rat_choose_succ_left (m j : ℕ) :
    (((m + 1 : ℕ) : ℚ) - (j : ℚ)) * ((m + 1).choose j : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by
  by_cases h : j ≤ m + 1
  · have hnat : (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
      by_cases hj : j = 0
      · subst hj; simp
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hsub : m + 1 - (j' + 1) = m - j' := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add, ← nat_choose_succ_right_eq]
        have hadd : (j' + 1) + (m - j') = m + 1 := by omega
        calc (j' + 1) * m.choose (j' + 1) + (m - j') * m.choose (j' + 1)
            = ((j' + 1) + (m - j')) * m.choose (j' + 1) := by ring
          _ = (m + 1) * m.choose (j' + 1) := by rw [hadd]
    have hcast : ((m + 1 - j : ℕ) : ℚ) * ((m + 1).choose j : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub h] at hcast
    exact hcast
  · have h1 : (m + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

@[category API, AMS 11]
lemma legPoly_coeff_rat (n k : ℕ) :
    (legPoly ℚ n).coeff k =
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((n + k).choose k : ℚ) := by
  unfold legPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [if_pos hk]
  · rw [if_neg hk]
    rw [Finset.mem_range] at hk
    have h0 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

@[category API, AMS 11]
lemma legPoly_zero (R : Type*) [CommRing R] : legPoly R 0 = 1 := by
  simp [legPoly]

@[category API, AMS 11]
lemma legPoly_one (R : Type*) [CommRing R] : legPoly R 1 = 1 - C 2 * X := by
  simp only [legPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    Nat.add_zero, show (1 + 1).choose 1 = 2 from rfl, Nat.cast_ofNat, neg_one_mul, map_one,
    map_neg, map_ofNat]
  ring

@[category API, AMS 11]
lemma legPoly_recurrence_rat (n : ℕ) :
    C ((n + 2 : ℕ) : ℚ) * legPoly ℚ (n + 2) -
      C ((2 * (n + 1) + 1 : ℕ) : ℚ) * (1 - C 2 * X) * legPoly ℚ (n + 1) +
      C ((n + 1 : ℕ) : ℚ) * legPoly ℚ n = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, mul_assoc, coeff_C_mul,
    sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
  cases k with
  | zero =>
    simp only [mul_coeff_zero, coeff_X_zero, legPoly_coeff_rat,
      pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    push_cast; ring
  | succ j =>
    rw [coeff_X_mul]
    simp only [legPoly_coeff_rat]
    set m : ℕ := n + 1
    have hq_ne : ((j + 1 : ℕ) : ℚ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hq_ne
    rw [mul_zero]
    have h1a : ((j + 1 : ℕ) : ℚ) * ((m + 1).choose (j + 1) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by
      exact_mod_cast nat_choose_succ_succ_mul m j
    have h1b : ((j + 1 : ℕ) : ℚ) * ((m + 1 + (j + 1)).choose (j + 1) : ℚ) =
        ((m + j + 2 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ) := by
      have hidx : m + 1 + (j + 1) = (m + j + 1) + 1 := by omega
      rw [hidx]
      exact_mod_cast nat_choose_succ_succ_mul (m + j + 1) j
    have h1c : ((m + 1 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ) =
        ((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ) := by
      have h := rat_choose_succ_left (m + j) j
      have heq : (((m + j + 1 : ℕ) : ℚ) - (j : ℚ)) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [heq] at h; exact h
    have h2a : ((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ) =
        ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := rat_choose_succ_right m j
    have h2b : ((j + 1 : ℕ) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) =
        ((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ) := by
      have hidx : m + (j + 1) = (m + j) + 1 := by omega
      rw [hidx]
      exact_mod_cast nat_choose_succ_succ_mul (m + j) j
    have h3a : ((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ) =
        ((n : ℚ) - (j : ℚ)) * (n.choose j : ℚ) := rat_choose_succ_right n j
    have h3b : ((j + 1 : ℕ) : ℚ) * ((n + (j + 1)).choose (j + 1) : ℚ) =
        ((m : ℚ)) * ((m + j).choose j : ℚ) := by
      have hidx : n + (j + 1) = m + j := by omega
      rw [hidx]
      have h := rat_choose_succ_right (m + j) j
      have heq : ((m + j : ℕ) : ℚ) - (j : ℚ) = (m : ℚ) := by push_cast; ring
      rw [heq] at h; exact h
    have h3c : ((m : ℚ)) * (n.choose j : ℚ) = ((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ) := by
      have h := rat_choose_succ_left n j
      simpa [m] using h.symm
    have hm1 : n + 2 = m + 1 := rfl
    rw [hm1]
    have hterm1 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
          ((m + 1 + (j + 1)).choose (j + 1) : ℚ))) =
        (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
          ((m + j + 1 : ℕ) : ℚ) * (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
              ((m + 1 + (j + 1)).choose (j + 1) : ℚ)))
          = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) *
            (((j + 1 : ℕ) : ℚ) * ((m + 1).choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) *
            (((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ)) *
            (((m + j + 2 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ)) := by rw [h1a, h1b]
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
            (m.choose j : ℚ) * (((m + 1 : ℕ) : ℚ) * ((m + j + 1).choose j : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * ((m + 1 : ℕ) : ℚ) * ((m + j + 2 : ℕ) : ℚ) *
            (m.choose j : ℚ) * (((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ)) := by rw [h1c]
        _ = _ := by ring
    have hterm2 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ)) =
        (-1 : ℚ) ^ (j + 1) * ((m : ℚ) - (j : ℚ)) * ((m + j + 1 : ℕ) : ℚ) *
          (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ))
          = (-1 : ℚ) ^ (j + 1) * (((j + 1 : ℕ) : ℚ) * (m.choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ)) *
            (((m + j + 1 : ℕ) : ℚ) * ((m + j).choose j : ℚ)) := by rw [h2a, h2b]
        _ = _ := by ring
    have hterm3 : ((j + 1 : ℕ) : ℚ) ^ 2 *
        ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
          ((n + (j + 1)).choose (j + 1) : ℚ))) =
        (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) * ((m : ℚ) - (j : ℚ)) *
          (m.choose j : ℚ) * ((m + j).choose j : ℚ) := by
      calc ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
              ((n + (j + 1)).choose (j + 1) : ℚ)))
          = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * (((j + 1 : ℕ) : ℚ) * (n.choose (j + 1) : ℚ)) *
            (((j + 1 : ℕ) : ℚ) * ((n + (j + 1)).choose (j + 1) : ℚ)) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * (((n : ℚ) - (j : ℚ)) * (n.choose j : ℚ)) *
            ((m : ℚ) * ((m + j).choose j : ℚ)) := by rw [h3a, h3b]
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) *
            ((m : ℚ) * (n.choose j : ℚ)) * ((m + j).choose j : ℚ) := by ring
        _ = (-1 : ℚ) ^ (j + 1) * (m : ℚ) * ((n : ℚ) - (j : ℚ)) *
            (((m : ℚ) - (j : ℚ)) * (m.choose j : ℚ)) * ((m + j).choose j : ℚ) := by rw [h3c]
        _ = _ := by ring
    have hm_cast : (m : ℚ) = (n : ℚ) + 1 := by simp [m]
    have hpow : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by rw [pow_succ]; ring
    have hmul_goal : ((j + 1 : ℕ) : ℚ) ^ 2 *
        (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
          ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) -
        ((2 * m + 1 : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) -
            2 * ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ))) +
        (m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
          ((n + (j + 1)).choose (j + 1) : ℚ))) = 0 := by
      have hexp : ((j + 1 : ℕ) : ℚ) ^ 2 *
          (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
            ((m + 1 + (j + 1)).choose (j + 1) : ℚ)) -
          ((2 * m + 1 : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ) -
              2 * ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ))) +
          (m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
            ((n + (j + 1)).choose (j + 1) : ℚ))) =
          ((j + 1 : ℕ) : ℚ) ^ 2 *
            (((m + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℚ) *
              ((m + 1 + (j + 1)).choose (j + 1) : ℚ))) -
          ((2 * m + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) * ((m + (j + 1)).choose (j + 1) : ℚ))) +
          ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((m : ℚ) * ((-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
              ((n + (j + 1)).choose (j + 1) : ℚ))) +
          2 * ((2 * m + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) ^ 2 *
            ((-1 : ℚ) ^ j * (m.choose j : ℚ) * ((m + j).choose j : ℚ)) := by ring
      rw [hexp, hterm1, hterm2, hterm3, hpow]
      push_cast [m]
      ring
    exact hmul_goal

/-- The Legendre generating series `∑ P_n(u) z^n ∈ (ℚ[u])[[z]]`. -/
noncomputable def legSeriesQ : PowerSeries (ℚ[X]) :=
  PowerSeries.mk fun n => legPoly ℚ n

@[category API, AMS 11]
lemma legSeriesQ_sq :
    (1 - PowerSeries.C (2 * (1 - C 2 * X : ℚ[X])) * PowerSeries.X + PowerSeries.X ^ 2) *
      legSeriesQ ^ 2 = 1 := by
  set xP : ℚ[X] := 1 - C 2 * X
  set Q : PowerSeries (ℚ[X]) := 1 - PowerSeries.C (2 * xP) * PowerSeries.X + PowerSeries.X ^ 2
  have hX_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
      PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := fun f k => by
    rw [ps_coeff_mul_eq, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro b _ hb; simp [PowerSeries.coeff_X, hb]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  have hX_mul0 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := fun f => by
    rw [ps_coeff_mul_eq]; simp [PowerSeries.coeff_X]
  have hX2_mul0 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
    rw [pow_two, mul_assoc, hX_mul0]
  have hX2_mul1 : ∀ (f : PowerSeries (ℚ[X])),
      PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
    rw [pow_two, mul_assoc, hX_mul, hX_mul0]
  have hX2_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
      PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := fun f k => by
    rw [pow_two, mul_assoc, hX_mul, hX_mul]
  have hode : Q * psDeriv legSeriesQ = (PowerSeries.C xP - PowerSeries.X) * legSeriesQ := by
    refine PowerSeries.ext fun n => ?_
    simp only [Q, sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero =>
      rw [hX_mul0, hX2_mul0, hX_mul0]
      simp [coeff_psDeriv, legSeriesQ, legPoly_zero, legPoly_one, xP]
    | succ k =>
      cases k with
      | zero =>
        rw [hX_mul, hX2_mul1, hX_mul]
        simp only [coeff_psDeriv, legSeriesQ, PowerSeries.coeff_mk, add_zero]
        have hrec := legPoly_recurrence_rat 0
        have hC : ∀ a : ℕ, (C (a : ℚ) : ℚ[X]) = (a : ℚ[X]) := fun a => by rw [map_natCast]
        simp only [hC] at hrec
        have hxP : (1 - C 2 * X : ℚ[X]) = xP := rfl
        rw [hxP] at hrec
        push_cast at hrec ⊢
        linear_combination hrec
      | succ j =>
        rw [hX_mul, hX2_mul, hX_mul]
        simp only [coeff_psDeriv, legSeriesQ, PowerSeries.coeff_mk]
        have hrec := legPoly_recurrence_rat (j + 1)
        have hC : ∀ a : ℕ, (C (a : ℚ) : ℚ[X]) = (a : ℚ[X]) := fun a => by rw [map_natCast]
        simp only [hC] at hrec
        have hxP : (1 - C 2 * X : ℚ[X]) = xP := rfl
        rw [hxP] at hrec
        push_cast at hrec ⊢
        linear_combination hrec
  have hd : psDeriv (Q * legSeriesQ ^ 2) = 0 := by
    have hQ' : psDeriv Q = PowerSeries.C (-2 * xP) + PowerSeries.C 2 * PowerSeries.X := by
      have hX' : psDeriv (PowerSeries.X : PowerSeries (ℚ[X])) = 1 := by
        refine PowerSeries.ext fun n => ?_
        rw [coeff_psDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]
        cases n with
        | zero => simp
        | succ m => simp
      simp only [Q, psDeriv_add, psDeriv_sub, psDeriv_one, psDeriv_C_mul, psDeriv_pow, hX',
        Nat.cast_ofNat, mul_one, zero_sub]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← map_neg PowerSeries.C, neg_mul]
    rw [psDeriv_mul, psDeriv_pow, hQ']
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have h2 : PowerSeries.C (-2 * xP) + PowerSeries.C 2 * PowerSeries.X =
        -(PowerSeries.C 2 * (PowerSeries.C xP - PowerSeries.X)) := by
      have hmul : PowerSeries.C (-2 * xP) = -(PowerSeries.C 2 * PowerSeries.C xP) := by
        rw [← map_mul, ← map_neg]; ring_nf
      rw [hmul]; ring
    rw [h2, show PowerSeries.C ((2 : ℕ) : ℚ[X]) = PowerSeries.C (2 : ℚ[X]) by simp]
    have hfactor : -(PowerSeries.C 2 * (PowerSeries.C xP - PowerSeries.X)) * legSeriesQ ^ 2 +
        Q * (PowerSeries.C 2 * legSeriesQ * psDeriv legSeriesQ) =
        PowerSeries.C 2 * legSeriesQ *
          (Q * psDeriv legSeriesQ - (PowerSeries.C xP - PowerSeries.X) * legSeriesQ) := by
      rw [pow_two]; ring
    rw [hfactor, hode, sub_self, mul_zero]
  have h0 := psDeriv_eq_zero_iff (Q * legSeriesQ ^ 2) hd
  rw [h0]
  have hc0 : PowerSeries.coeff 0 (Q * legSeriesQ ^ 2) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Q, legSeriesQ, pow_two, legPoly_zero]
  rw [hc0, map_one]

@[category API, AMS 11]
lemma legPoly_map_intCast (R : Type*) [CommRing R] (n : ℕ) :
    (legPoly ℤ n).map (Int.castRingHom R) = legPoly R n := by
  unfold legPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- In ANY commutative ring `R`, `L_m(X) = ∑_{n=0}^m P_n(u) X^{2n}` satisfies
    `X^{2m+2} ∣ (1 - 2(1-2u)X^2 + X^4) * L_m(X)^2 - 1`. -/
@[category API, AMS 11]
lemma legPoly_sq_mod_pow {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (X ^ (2 * m + 2) : R[X]) ∣
      ((1 - C (2 * (1 - 2 * u)) * X ^ 2 + X ^ 4) *
        (∑ n ∈ Finset.range (m + 1), C ((legPoly R n).eval u) * X ^ (2 * n)) ^ 2 - 1) := by
  let sZ : ℕ → ℤ[X] := fun k => ∑ i ∈ Finset.range (k + 1), legPoly ℤ i * legPoly ℤ (k - i)
  have hsQ : ∀ k : ℕ, (sZ k).map (Int.castRingHom ℚ) = PowerSeries.coeff k (legSeriesQ ^ 2) := by
    intro k
    rw [pow_two, ps_coeff_mul_eq]
    simp only [sZ, Polynomial.map_sum, Polynomial.map_mul, legPoly_map_intCast, legSeriesQ,
      PowerSeries.coeff_mk]
  have hsZ_id : ∀ k : ℕ,
      (sZ k - (if k = 0 then 0 else C 2 * (1 - C 2 * X) * sZ (k - 1)) +
        (if k < 2 then 0 else sZ (k - 2))) = (if k = 0 then 1 else 0) := by
    have hX_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
        PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := fun f k => by
      rw [ps_coeff_mul_eq, Finset.sum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro b _ hb; simp [PowerSeries.coeff_X, hb]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    have hX_mul0 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := fun f => by
      rw [ps_coeff_mul_eq]; simp [PowerSeries.coeff_X]
    have hX2_mul0 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
      rw [pow_two, mul_assoc, hX_mul0]
    have hX2_mul1 : ∀ (f : PowerSeries (ℚ[X])),
        PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := fun f => by
      rw [pow_two, mul_assoc, hX_mul, hX_mul0]
    have hX2_mul : ∀ (f : PowerSeries (ℚ[X])) (k : ℕ),
        PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff k f := fun f k => by
      rw [pow_two, mul_assoc, hX_mul, hX_mul]
    intro k
    have hcoeff := congr_arg (PowerSeries.coeff k) legSeriesQ_sq
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul] at hcoeff
    refine Polynomial.ext fun j => ?_
    apply Int.cast_injective (α := ℚ)
    have hmap_eq : (sZ k - (if k = 0 then 0 else C 2 * (1 - C 2 * X) * sZ (k - 1)) +
        (if k < 2 then 0 else sZ (k - 2))).map (Int.castRingHom ℚ) =
        (if k = 0 then (1 : ℤ[X]) else 0).map (Int.castRingHom ℚ) := by
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.zero_lt_two, sub_zero, add_zero, Polynomial.map_one, hsQ]
        rw [hX_mul0, hX2_mul0] at hcoeff
        simpa using hcoeff
      | succ k' =>
        cases k' with
        | zero =>
          have h1lt2 : 0 + 1 < 2 := by omega
          rw [if_neg (Nat.succ_ne_zero 0), if_pos h1lt2, if_neg (Nat.succ_ne_zero 0)]
          simp only [add_zero, Nat.add_sub_cancel, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_X, Polynomial.map_zero, Polynomial.map_ofNat,
            eq_intCast, Int.cast_ofNat, hsQ]
          rw [hX_mul, hX2_mul1] at hcoeff
          simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, add_zero] at hcoeff
          have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
          rw [hC2] at hcoeff
          linear_combination hcoeff
        | succ m' =>
          have hnot2 : ¬ (m' + 1 + 1 < 2) := by omega
          rw [if_neg (Nat.succ_ne_zero _), if_neg hnot2, if_neg (Nat.succ_ne_zero _)]
          simp only [Nat.add_sub_cancel, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
            Polynomial.map_one, Polynomial.map_X, Polynomial.map_zero, Polynomial.map_ofNat,
            eq_intCast, Int.cast_ofNat, hsQ]
          rw [hX_mul, hX2_mul] at hcoeff
          simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at hcoeff
          have hsub : m' + 1 + 1 - 2 = m' := by omega
          have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
          rw [hC2] at hcoeff
          rw [hsub]
          linear_combination hcoeff
    have := congr_arg (fun p : ℚ[X] => p.coeff j) hmap_eq
    simpa [Polynomial.coeff_map] using this
  -- Evaluate the `ℤ[X]` convolution identity at `u : R`.
  let pR : ℕ → R := fun n => (legPoly R n).eval u
  let sR : ℕ → R := fun k => ∑ i ∈ Finset.range (k + 1), pR i * pR (k - i)
  have hsR_eval : ∀ k : ℕ, (sZ k).eval₂ (Int.castRingHom R) u = sR k := by
    intro k
    simp only [sZ, sR, pR, eval₂_finsetSum, eval₂_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.eval_map, ← Polynomial.eval_map, legPoly_map_intCast, legPoly_map_intCast]
  have hsR_id : ∀ k : ℕ,
      sR k - (if k = 0 then 0 else 2 * (1 - 2 * u) * sR (k - 1)) +
        (if k < 2 then 0 else sR (k - 2)) = (if k = 0 then 1 else 0) := by
    intro k
    have h := congr_arg (Polynomial.eval₂ (Int.castRingHom R) u) (hsZ_id k)
    cases k with
    | zero => simpa [hsR_eval] using h
    | succ k' =>
      cases k' with
      | zero => simpa [hsR_eval] using h
      | succ m' =>
        have hnot2 : ¬ (m' + 2 < 2) := by omega
        simpa [hnot2, hsR_eval] using h
  -- Compute coefficients of `L ^ 2` below `2 * m + 2`.
  set L : R[X] := ∑ n ∈ Finset.range (m + 1), C (pR n) * X ^ (2 * n)
  have hL_coeff : ∀ j : ℕ, L.coeff j =
      if j % 2 = 0 ∧ j / 2 ≤ m then pR (j / 2) else 0 := by
    intro j
    simp only [L, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j % 2 = 0 ∧ j / 2 ≤ m
    · rw [if_pos hj]
      rw [Finset.sum_eq_single (j / 2)]
      · rw [if_pos (by omega)]
      · intro n _ hne; rw [if_neg (by omega)]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [if_neg (by omega)]
  have hL2_coeff : ∀ r < 2 * m + 2,
      (L ^ 2).coeff r = if r % 2 = 0 then sR (r / 2) else 0 := by
    intro r hr
    rw [pow_two, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => L.coeff i * L.coeff j) r]
    by_cases hpar : r % 2 = 0
    · rw [if_pos hpar]
      set k := r / 2
      have hrk : r = 2 * k := by omega
      have hkm : k ≤ m := by omega
      -- Sum over `j ∈ range (2*k + 1)` matches `∑ i ∈ range (k + 1), pR i * pR (k - i)`.
      have hbij : ∑ j ∈ Finset.range (2 * k + 1), L.coeff j * L.coeff (2 * k - j) =
          ∑ i ∈ Finset.range (k + 1), pR i * pR (k - i) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * k + 1)) (fun j => j % 2 = 0)]
        have hodd : ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j => ¬ j % 2 = 0),
            L.coeff j * L.coeff (2 * k - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [hL_coeff j, if_neg (by tauto), zero_mul]
        rw [hodd, add_zero]
        refine Finset.sum_nbij (fun j => j / 2) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
          dsimp only at hab
          omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_range] at hi
          refine ⟨2 * i, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [hL_coeff j, hL_coeff (2 * k - j), if_pos (by omega), if_pos (by omega)]
          have hsub : (2 * k - j) / 2 = k - j / 2 := by omega
          rw [hsub]
      rw [hrk]; exact hbij
    · rw [if_neg hpar]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hL_coeff j, hL_coeff (r - j)]
      by_cases h1 : j % 2 = 0
      · have h2 : ¬ ((r - j) % 2 = 0 ∧ (r - j) / 2 ≤ m) := by omega
        rw [if_neg h2, mul_zero]
      · have h2 : ¬ (j % 2 = 0 ∧ j / 2 ≤ m) := fun h => h1 h.1
        rw [if_neg h2, zero_mul]
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  have h1 : ((1 - C (2 * (1 - 2 * u)) * X ^ 2 + X ^ 4) * L ^ 2 - 1).coeff r =
      (L ^ 2).coeff r - (if r < 2 then 0 else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) +
        (if r < 4 then 0 else (L ^ 2).coeff (r - 4)) - (if r = 0 then 1 else 0) := by
    rw [coeff_sub, add_mul, sub_mul, one_mul, coeff_add, coeff_sub, coeff_one]
    have hX2 : (C (2 * (1 - 2 * u)) * X ^ 2 * L ^ 2).coeff r =
        if r < 2 then 0 else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2) := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases hlt : r < 2
      · rw [if_neg (by omega), mul_zero, if_pos hlt]
      · rw [if_pos (by omega), if_neg hlt]
    have hX4 : (X ^ 4 * L ^ 2).coeff r = if r < 4 then 0 else (L ^ 2).coeff (r - 4) := by
      rw [coeff_X_pow_mul']
      split_ifs <;> first | rfl | omega
    rw [hX2, hX4]
  rw [h1]
  by_cases hpar : r % 2 = 0
  · set k := r / 2
    have hrk : r = 2 * k := by omega
    rw [hL2_coeff r hr, if_pos hpar]
    have hsub2 : (if r < 2 then (0 : R) else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) =
        if k = 0 then 0 else 2 * (1 - 2 * u) * sR (k - 1) := by
      by_cases hk0 : k = 0
      · rw [if_pos (by omega), if_pos hk0]
      · rw [if_neg (by omega), if_neg hk0, hL2_coeff (r - 2) (by omega), if_pos (by omega)]
        have : (r - 2) / 2 = k - 1 := by omega
        rw [this]
    have hsub4 : (if r < 4 then (0 : R) else (L ^ 2).coeff (r - 4)) =
        if k < 2 then 0 else sR (k - 2) := by
      by_cases hk2 : k < 2
      · rw [if_pos (by omega), if_pos hk2]
      · rw [if_neg (by omega), if_neg hk2, hL2_coeff (r - 4) (by omega), if_pos (by omega)]
        have : (r - 4) / 2 = k - 2 := by omega
        rw [this]
    have hr0 : (if r = 0 then (1 : R) else 0) = if k = 0 then 1 else 0 := by
      by_cases hk0 : k = 0 <;> [rw [if_pos (by omega), if_pos hk0]; rw [if_neg (by omega), if_neg hk0]]
    rw [hsub2, hsub4, hr0, hsR_id k, sub_self]
  · rw [hL2_coeff r hr, if_neg hpar]
    have h2z : (if r < 2 then (0 : R) else 2 * (1 - 2 * u) * (L ^ 2).coeff (r - 2)) = 0 := by
      split_ifs with hlt
      · rfl
      · rw [hL2_coeff (r - 2) (by omega), if_neg (by omega), mul_zero]
    have h4z : (if r < 4 then (0 : R) else (L ^ 2).coeff (r - 4)) = 0 := by
      split_ifs with hlt
      · rfl
      · rw [hL2_coeff (r - 4) (by omega), if_neg (by omega)]
    rw [h2z, h4z, if_neg (by omega)]
    ring

/- #### Formal Jacobi ODE solution `T, V : PowerSeries K` -/

noncomputable def TV : ℕ → K × K
  | 0 => (0, 1)
  | n + 1 =>
    let tNext : K := (TV n).2 / ((n + 1 : ℕ) : K)
    let T2 : (m : ℕ) → m ≤ n + 1 → K := fun m hm =>
      ∑ i : Fin (m - 1),
        (TV (i.1 + 1)).1 * (TV (m - 1 - i.1)).1
    let T4 : K :=
      ∑ j : Fin n, T2 (j.1 + 1) (by omega) * T2 (n - j.1) (by omega)
    let V2rest : K :=
      ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2
    let vNext : K := (-2 * x1K * T2 (n + 1) (le_refl _) + T4 - V2rest) / 2
    (tNext, vNext)
termination_by n => n

noncomputable def T_ps : PowerSeries K := PowerSeries.mk fun n => (TV n).1
noncomputable def V_ps : PowerSeries K := PowerSeries.mk fun n => (TV n).2

@[category API, AMS 11]
lemma TV_zero : TV 0 = (0, 1) := by rw [TV]

@[category API, AMS 11]
lemma TV_succ (n : ℕ) : (TV (n + 1)).1 = (TV n).2 / ((n + 1 : ℕ) : K) := by
  rw [TV]

@[category API, AMS 11, simp] lemma T_ps_coeff_zero : PowerSeries.coeff 0 T_ps = 0 := by
  simp [T_ps, TV_zero]

@[category API, AMS 11, simp] lemma T_ps_constantCoeff : PowerSeries.constantCoeff T_ps = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact T_ps_coeff_zero

@[category API, AMS 11, simp] lemma V_ps_coeff_zero : PowerSeries.coeff 0 V_ps = 1 := by
  simp [V_ps, TV_zero]

@[category API, AMS 11, simp] lemma V_ps_constantCoeff : PowerSeries.constantCoeff V_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact V_ps_coeff_zero

@[category API, AMS 11, simp] lemma T_ps_coeff_one : PowerSeries.coeff 1 T_ps = 1 := by
  simp [T_ps, TV_succ 0, TV_zero]

@[category API, AMS 11]
lemma psDeriv_T_ps : psDeriv T_ps = V_ps := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_psDeriv, T_ps, V_ps, PowerSeries.coeff_mk]
  rw [TV_succ n]
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact mul_div_cancel₀ _ hne

@[category API, AMS 11]
lemma V_ps_sq :
    V_ps ^ 2 = 1 - PowerSeries.C (2 * x1K) * T_ps ^ 2 + T_ps ^ 4 := by
  have hT2 : ∀ m : ℕ, PowerSeries.coeff m (T_ps ^ 2) =
      ∑ i : Fin (m - 1), (TV (i.1 + 1)).1 * (TV (m - 1 - i.1)).1 := by
    intro m
    rw [pow_two, ps_coeff_mul_eq]
    cases m with
    | zero => simp [T_ps_coeff_zero]
    | succ m' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [T_ps_coeff_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.succ_sub_succ,
        Nat.sub_zero]
      have hfn : ∑ x ∈ Finset.range m',
          PowerSeries.coeff (x + 1) T_ps * PowerSeries.coeff (m' - x) T_ps =
          ∑ x ∈ Finset.range m', (TV (x + 1)).1 * (TV (m' - x)).1 :=
        Finset.sum_congr rfl fun x _ => by simp [T_ps]
      rw [hfn]
      exact (Fin.sum_univ_eq_sum_range (fun i => (TV (i + 1)).1 * (TV (m' - i)).1) m').symm
  have hT2_zero : PowerSeries.coeff 0 (T_ps ^ 2) = 0 := by
    rw [hT2 0]; simp
  have hT4 : ∀ n : ℕ, PowerSeries.coeff (n + 1) (T_ps ^ 4) =
      ∑ j : Fin n, PowerSeries.coeff (j.1 + 1) (T_ps ^ 2) *
        PowerSeries.coeff (n - j.1) (T_ps ^ 2) := by
    intro n
    have h4 : T_ps ^ 4 = T_ps ^ 2 * T_ps ^ 2 := by ring
    rw [h4, ps_coeff_mul_eq, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [hT2_zero, zero_mul, mul_zero, add_zero, Nat.sub_self, Nat.succ_sub_succ]
    symm
    exact Fin.sum_univ_eq_sum_range
      (fun j => PowerSeries.coeff (j + 1) (T_ps ^ 2) * PowerSeries.coeff (n - j) (T_ps ^ 2)) n
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, T_ps_constantCoeff, V_ps_constantCoeff]
  | succ n =>
    rw [pow_two, ps_coeff_mul_eq, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ, V_ps_coeff_zero, one_mul, mul_one]
    have hsumV : ∑ x ∈ Finset.range n,
        PowerSeries.coeff (x + 1) V_ps * PowerSeries.coeff (n - x) V_ps =
        ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2 := by
      have hfn : ∑ x ∈ Finset.range n,
          PowerSeries.coeff (x + 1) V_ps * PowerSeries.coeff (n - x) V_ps =
          ∑ x ∈ Finset.range n, (TV (x + 1)).2 * (TV (n - x)).2 :=
        Finset.sum_congr rfl fun x _ => by simp [V_ps]
      rw [hfn]
      exact (Fin.sum_univ_eq_sum_range (fun j => (TV (j + 1)).2 * (TV (n - j)).2) n).symm
    rw [hsumV]
    simp only [map_add, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_sub,
      PowerSeries.coeff_C_mul, hT4 n]
    simp only [hT2]
    have hVn : PowerSeries.coeff (n + 1) V_ps = (TV (n + 1)).2 := by simp [V_ps]
    rw [hVn, TV]
    dsimp only
    set A : K := (-2 * x1K * (∑ i : Fin (n + 1 - 1), (TV (i.1 + 1)).1 * (TV (n + 1 - 1 - i.1)).1) +
      ∑ j : Fin n,
        (∑ i : Fin (j.1 + 1 - 1), (TV (i.1 + 1)).1 * (TV (j.1 + 1 - 1 - i.1)).1) *
        (∑ i : Fin (n - j.1 - 1), (TV (i.1 + 1)).1 * (TV (n - j.1 - 1 - i.1)).1) -
      ∑ j : Fin n, (TV (j.1 + 1)).2 * (TV (n - j.1)).2)
    have h2ne : (2 : K) ≠ 0 := by
      intro h; have := congr_arg Quad7.re h; norm_num at this
    have h2div : A / 2 + A / 2 = A := by
      calc A / 2 + A / 2 = 2 * (A / 2) := by ring
        _ = A := mul_div_cancel₀ A h2ne
    linear_combination h2div

@[category API, AMS 11]
lemma psDeriv_V_ps :
    psDeriv V_ps = -(PowerSeries.C (2 * x1K) * T_ps) + PowerSeries.C 2 * T_ps ^ 3 := by
  have h := congr_arg psDeriv V_ps_sq
  rw [psDeriv_pow, psDeriv_add, psDeriv_sub, psDeriv_one, psDeriv_C_mul, psDeriv_pow,
    psDeriv_pow, psDeriv_T_ps] at h
  simp only [Nat.cast_ofNat, zero_sub] at h
  rw [show (2 - 1 : ℕ) = 1 from rfl, show (4 - 1 : ℕ) = 3 from rfl, pow_one] at h
  have h2V : IsUnit (PowerSeries.C (2 : K) * V_ps) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, PowerSeries.constantCoeff_C,
      V_ps_constantCoeff, mul_one]
    exact isUnit_iff_ne_zero.mpr (by intro h0; have := congr_arg Quad7.re h0; norm_num at this)
  apply h2V.mul_left_cancel
  have h4 : PowerSeries.C (4 : K) = PowerSeries.C (2 : K) * PowerSeries.C (2 : K) := by
    rw [← map_mul]; norm_num
  rw [h4] at h
  linear_combination h

/-- Uniqueness of solutions to the formal Jacobi ODE in `PowerSeries K`. -/
@[category API, AMS 11]
lemma jacobi_ode_unique (γ : K) (H W : PowerSeries K)
    (hH0 : PowerSeries.coeff 0 H = 0) (hW0 : PowerSeries.coeff 0 W = 1)
    (hcurve : W ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4)
    (hderiv : psDeriv H = PowerSeries.C γ * W) :
    H = PowerSeries.rescale γ T_ps ∧ W = PowerSeries.rescale γ V_ps := by
  set Tγ := PowerSeries.rescale γ T_ps
  set Vγ := PowerSeries.rescale γ V_ps
  have hTγ0 : PowerSeries.coeff 0 Tγ = 0 := by simp [Tγ]
  have hVγ0 : PowerSeries.coeff 0 Vγ = 1 := by simp [Vγ]
  have hTγ_deriv : psDeriv Tγ = PowerSeries.C γ * Vγ := by
    rw [psDeriv_rescale, psDeriv_T_ps]
  have hVγ_sq : Vγ ^ 2 = 1 - PowerSeries.C (2 * x1K) * Tγ ^ 2 + Tγ ^ 4 := by
    have h := congr_arg (PowerSeries.rescale γ) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have hboth : ∀ n : ℕ, PowerSeries.coeff n H = PowerSeries.coeff n Tγ ∧
      PowerSeries.coeff n W = PowerSeries.coeff n Vγ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact ⟨by rw [hH0, hTγ0], by rw [hW0, hVγ0]⟩
      | succ m =>
        have hHm : PowerSeries.coeff (m + 1) H = PowerSeries.coeff (m + 1) Tγ := by
          have h1 := congr_arg (PowerSeries.coeff m) hderiv
          have h2 := congr_arg (PowerSeries.coeff m) hTγ_deriv
          simp only [coeff_psDeriv, PowerSeries.coeff_C_mul] at h1 h2
          have hWm : PowerSeries.coeff m W = PowerSeries.coeff m Vγ := (ih m (by omega)).2
          rw [hWm, ← h2] at h1
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) h1
        have hHle : ∀ j ≤ m + 1, PowerSeries.coeff j H = PowerSeries.coeff j Tγ := fun j hj => by
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact (ih j hlt).1
          · exact hHm
        have hH2 : ∀ k ≤ m + 1, PowerSeries.coeff k (H ^ 2) = PowerSeries.coeff k (Tγ ^ 2) := by
          intro k hk
          rw [pow_two, pow_two, ps_coeff_mul_eq, ps_coeff_mul_eq]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hHle i (by omega), hHle (k - i) (by omega)]
        have hH4 : PowerSeries.coeff (m + 1) (H ^ 4) = PowerSeries.coeff (m + 1) (Tγ ^ 4) := by
          have h4H : H ^ 4 = H ^ 2 * H ^ 2 := by ring
          have h4T : Tγ ^ 4 = Tγ ^ 2 * Tγ ^ 2 := by ring
          rw [h4H, h4T, ps_coeff_mul_eq, ps_coeff_mul_eq]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hH2 i (by omega), hH2 (m + 1 - i) (by omega)]
        have hWsq : PowerSeries.coeff (m + 1) (W ^ 2) = PowerSeries.coeff (m + 1) (Vγ ^ 2) := by
          rw [hcurve, hVγ_sq]
          simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
          rw [hH2 (m + 1) (le_refl _), hH4]
        rw [pow_two, pow_two, ps_coeff_mul_eq, ps_coeff_mul_eq,
          Finset.sum_range_succ', Finset.sum_range_succ,
          Finset.sum_range_succ', Finset.sum_range_succ] at hWsq
        simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ, hW0, hVγ0, one_mul, mul_one] at hWsq
        have hrest : ∑ x ∈ Finset.range m,
            PowerSeries.coeff (x + 1) W * PowerSeries.coeff (m - x) W =
            ∑ x ∈ Finset.range m,
            PowerSeries.coeff (x + 1) Vγ * PowerSeries.coeff (m - x) Vγ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          rw [(ih (x + 1) (by omega)).2, (ih (m - x) (by omega)).2]
        rw [hrest] at hWsq
        have h2W : (2 : K) * PowerSeries.coeff (m + 1) W = (2 : K) * PowerSeries.coeff (m + 1) Vγ := by
          linear_combination hWsq
        have h2ne : (2 : K) ≠ 0 := fun h => by have := congr_arg Quad7.re h; norm_num at this
        exact ⟨hHm, mul_left_cancel₀ h2ne h2W⟩
  exact ⟨PowerSeries.ext fun n => (hboth n).1, PowerSeries.ext fun n => (hboth n).2⟩

/-- Injectivity of `Polynomial.aeval T_ps : K[X] →ₐ[K] PowerSeries K`. -/
@[category API, AMS 11]
lemma aeval_T_ps_injective : Function.Injective (Polynomial.aeval T_ps : K[X] →ₐ[K] PowerSeries K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hex : ∃ n : ℕ, f.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Polynomial.ext fun n => by rw [hall n, coeff_zero])
  classical
  let k := Nat.find hex
  have hk : f.coeff k ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k, f.coeff j = 0 := fun j hj => by_contra fun h => Nat.find_min hex hj h
  have hTpow : ∀ n : ℕ, (∀ r < n, PowerSeries.coeff r (T_ps ^ n) = 0) ∧
      PowerSeries.coeff n (T_ps ^ n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      constructor
      · intro r hr
        rw [pow_succ, ps_coeff_mul_eq]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases him : i < m
        · rw [ihm.1 i him, zero_mul]
        · have hsub : r - i = 0 := by omega
          rw [hsub, T_ps_coeff_zero, mul_zero]
      · rw [pow_succ, ps_coeff_mul_eq,
          Finset.sum_range_succ, Nat.sub_self, T_ps_coeff_zero, mul_zero, add_zero,
          Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range m,
            PowerSeries.coeff i (T_ps ^ m) * PowerSeries.coeff (m + 1 - i) T_ps = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ihm.1 i (Finset.mem_range.mp hi), zero_mul]
        rw [hzero, zero_add, Nat.add_sub_cancel_left, ihm.2, T_ps_coeff_one, mul_one]
  have hcoeff : PowerSeries.coeff k (Polynomial.aeval T_ps f) = f.coeff k := by
    rw [Polynomial.aeval_eq_sum_range' (show f.natDegree < max f.natDegree k + 1 by omega)]
    rw [map_sum]
    have hterm : ∀ i : ℕ, PowerSeries.coeff k (f.coeff i • T_ps ^ i) =
        f.coeff i * PowerSeries.coeff k (T_ps ^ i) := fun i => by
      simp [smul_eq_mul]
    simp only [hterm]
    rw [Finset.sum_eq_single k]
    · rw [(hTpow k).2, mul_one]
    · intro i _ hik
      rcases lt_or_gt_of_ne hik with hil | hih
      · rw [hlt i hil, zero_mul]
      · rw [(hTpow i).1 k hih, mul_zero]
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_range]; omega
  rw [hf, map_zero] at hcoeff
  exact hk hcoeff.symm

/-- Formal Jacobi addition law for `rescale α T_ps` and `rescale β T_ps` in `PowerSeries K`. -/
@[category API, AMS 11]
lemma jacobi_add_law (α β : K) :
    let t1 := PowerSeries.rescale α T_ps
    let v1 := PowerSeries.rescale α V_ps
    let t2 := PowerSeries.rescale β T_ps
    let v2 := PowerSeries.rescale β V_ps
    let D := 1 - t1 ^ 2 * t2 ^ 2
    let N := t1 * v2 + t2 * v1
    let W := (v1 * v2 - PowerSeries.C (2 * x1K) * t1 * t2) * (1 + t1 ^ 2 * t2 ^ 2) +
      PowerSeries.C 2 * t1 * t2 * (t1 ^ 2 + t2 ^ 2)
    N = PowerSeries.rescale (α + β) T_ps * D ∧
      W = PowerSeries.rescale (α + β) V_ps * D ^ 2 := by
  intro t1 v1 t2 v2 D N W
  have ht1_0 : PowerSeries.constantCoeff t1 = 0 := by simp [t1, ps_constantCoeff_rescale]
  have hv1_0 : PowerSeries.constantCoeff v1 = 1 := by simp [v1, ps_constantCoeff_rescale]
  have ht2_0 : PowerSeries.constantCoeff t2 = 0 := by simp [t2, ps_constantCoeff_rescale]
  have hv2_0 : PowerSeries.constantCoeff v2 = 1 := by simp [v2, ps_constantCoeff_rescale]
  have hv1_sq : v1 ^ 2 = 1 - PowerSeries.C (2 * x1K) * t1 ^ 2 + t1 ^ 4 := by
    have h := congr_arg (PowerSeries.rescale α) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have hv2_sq : v2 ^ 2 = 1 - PowerSeries.C (2 * x1K) * t2 ^ 2 + t2 ^ 4 := by
    have h := congr_arg (PowerSeries.rescale β) V_ps_sq
    simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at h
    rw [← map_mul PowerSeries.C] at h
    exact h
  have ht1' : psDeriv t1 = PowerSeries.C α * v1 := by rw [psDeriv_rescale, psDeriv_T_ps]
  have ht2' : psDeriv t2 = PowerSeries.C β * v2 := by rw [psDeriv_rescale, psDeriv_T_ps]
  have hv1' : psDeriv v1 = PowerSeries.C α * (-(PowerSeries.C (2 * x1K) * t1) + PowerSeries.C 2 * t1 ^ 3) := by
    rw [psDeriv_rescale, psDeriv_V_ps]
    simp only [t1, map_add, map_neg, map_mul, map_pow, ps_rescale_C]
  have hv2' : psDeriv v2 = PowerSeries.C β * (-(PowerSeries.C (2 * x1K) * t2) + PowerSeries.C 2 * t2 ^ 3) := by
    rw [psDeriv_rescale, psDeriv_V_ps]
    simp only [t2, map_add, map_neg, map_mul, map_pow, ps_rescale_C]
  have hD0 : PowerSeries.constantCoeff D = 1 := by
    simp [D, ht1_0]
  have hDu : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hD0]
    exact isUnit_one
  obtain ⟨uD, huD⟩ := hDu
  let invD : PowerSeries K := (uD⁻¹ : (PowerSeries K)ˣ)
  have hD_inv : D * invD = 1 := by rw [← huD]; exact Units.mul_inv uD
  have hinv_D : invD * D = 1 := by rw [mul_comm, hD_inv]
  have hinv0 : PowerSeries.constantCoeff invD = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hD_inv
    simp only [map_mul, hD0, one_mul, map_one] at h0
    exact h0
  let H := N * invD
  let Vw := W * invD ^ 2
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H, N, ht1_0, ht2_0]
  have hVw0 : PowerSeries.coeff 0 Vw = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Vw, W, ht1_0, ht2_0, hv1_0, hv2_0, hinv0]
  have hcurve_num : W ^ 2 = D ^ 4 - PowerSeries.C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4 := by
    set c := PowerSeries.C (2 * x1K)
    have h2 : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
    simp only [W, D, N, h2]
    linear_combination
      (v2 ^ 2 + t2 ^ 2 * c - t2 ^ 4 - t2 ^ 4 * v1 ^ 2 - 4 * t1 * t2 ^ 3 * v1 * v2 -
        4 * t1 ^ 2 * t2 ^ 2 * v2 ^ 2 - t1 ^ 2 * t2 ^ 4 * c - t1 ^ 4 * t2 ^ 4 +
        t1 ^ 4 * t2 ^ 4 * v2 ^ 2 + t1 ^ 4 * t2 ^ 6 * c) * hv1_sq +
      (1 - 4 * t1 ^ 2 * t2 ^ 2 - 4 * t1 ^ 3 * t2 * v1 * v2 - t1 ^ 4 * v2 ^ 2 +
        3 * t1 ^ 4 * t2 ^ 2 * c - 4 * t1 ^ 6 * t2 ^ 2 + t1 ^ 8 * t2 ^ 4) * hv2_sq
  have hcurve : Vw ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by
    have h4 : invD ^ 4 * W ^ 2 = invD ^ 4 * (D ^ 4 - PowerSeries.C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4) :=
      congr_arg (invD ^ 4 * ·) hcurve_num
    calc Vw ^ 2 = invD ^ 4 * W ^ 2 := by simp only [Vw]; ring
      _ = (invD * D) ^ 4 - PowerSeries.C (2 * x1K) * (N * invD) ^ 2 * (invD * D) ^ 2 +
          (N * invD) ^ 4 := by rw [h4]; ring
      _ = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by rw [hinv_D]; simp only [H]; ring
  have hderiv_num : psDeriv N * D - N * psDeriv D = PowerSeries.C (α + β) * W := by
    have hN' : psDeriv N = psDeriv t1 * v2 + t1 * psDeriv v2 + psDeriv t2 * v1 + t2 * psDeriv v1 := by
      simp only [N, psDeriv_add, psDeriv_mul]; ring
    have hD' : psDeriv D = -(PowerSeries.C 2 * t1 * psDeriv t1 * t2 ^ 2 +
        t1 ^ 2 * (PowerSeries.C 2 * t2 * psDeriv t2)) := by
      simp only [D, psDeriv_sub, psDeriv_one, psDeriv_mul, psDeriv_pow, Nat.cast_ofNat]
      ring
    rw [hN', hD', ht1', ht2', hv1', hv2', map_add]
    have h2 : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
    simp only [W, D, N, h2]
    linear_combination
      2 * PowerSeries.C α * t1 * t2 ^ 3 * hv1_sq +
      2 * PowerSeries.C β * t1 ^ 3 * t2 * hv2_sq
  have hderiv : psDeriv H = PowerSeries.C (α + β) * Vw := by
    have hinv' : psDeriv invD = -(psDeriv D * invD ^ 2) := by
      have h0 := congr_arg psDeriv hD_inv
      rw [psDeriv_mul, psDeriv_one] at h0
      have h1 : D * (psDeriv invD + psDeriv D * invD ^ 2) = 0 := by
        calc D * (psDeriv invD + psDeriv D * invD ^ 2)
            = psDeriv D * invD + D * psDeriv invD + psDeriv D * invD * (D * invD - 1) := by ring
          _ = 0 := by rw [h0, hD_inv]; ring
      have h2 := congr_arg (invD * ·) h1
      rw [mul_zero, ← mul_assoc, hinv_D, one_mul] at h2
      linear_combination h2
    rw [show H = N * invD from rfl, psDeriv_mul, hinv']
    calc psDeriv N * invD + N * -(psDeriv D * invD ^ 2)
        = (psDeriv N * (D * invD) - N * psDeriv D * invD) * invD := by rw [hD_inv]; ring
      _ = (psDeriv N * D - N * psDeriv D) * invD ^ 2 := by ring
      _ = PowerSeries.C (α + β) * W * invD ^ 2 := by rw [hderiv_num]
      _ = PowerSeries.C (α + β) * Vw := by simp only [Vw]; ring
  obtain ⟨hHT, hWV⟩ := jacobi_ode_unique (α + β) H Vw hH0 hVw0 hcurve hderiv
  constructor
  · calc N = N * (invD * D) := by rw [hinv_D, mul_one]
      _ = H * D := by simp only [H]; ring
      _ = PowerSeries.rescale (α + β) T_ps * D := by rw [hHT]
  · calc W = W * (invD * D) ^ 2 := by rw [hinv_D, one_pow, mul_one]
      _ = Vw * D ^ 2 := by simp only [Vw]; ring
      _ = PowerSeries.rescale (α + β) V_ps * D ^ 2 := by rw [hWV]

end Module2

/- ## Module 3: Explicit CM Endomorphisms, Palindromic Duality, and Reduced `(N_π, D_π)` -/

section Module3

open Polynomial EtaRing

/- ### 3.1 Basic PowerSeries rescaling and polynomial differential/curve consequences -/

@[category API, AMS 11]
lemma algebraMap_K_ps (c : K) : algebraMap K (PowerSeries K) c = PowerSeries.C c := rfl

@[category API, AMS 11]
lemma V_ps_sq_rescale (γ : K) :
    PowerSeries.rescale γ V_ps ^ 2 =
      1 - PowerSeries.C (2 * x1K) * PowerSeries.rescale γ T_ps ^ 2 +
        PowerSeries.rescale γ T_ps ^ 4 := by
  have hr := congr_arg (PowerSeries.rescale γ) V_ps_sq
  simp only [map_pow, map_add, map_sub, map_one, map_mul, ps_rescale_C] at hr
  rw [← map_mul PowerSeries.C] at hr
  exact hr

@[category API, AMS 11]
lemma ps_rescale_mul (a b : K) (f : PowerSeries K) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (a * b) f := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_rescale, mul_pow]
  ring

@[category API, AMS 11]
lemma ps_rescale_aeval (a : K) (f : K[X]) (g : PowerSeries K) :
    PowerSeries.rescale a (Polynomial.aeval g f) =
      Polynomial.aeval (PowerSeries.rescale a g) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_K_ps, ps_rescale_C]

@[category API, AMS 11]
lemma T_ps_neg_rescale :
    PowerSeries.rescale (-1 : K) T_ps = -T_ps ∧
    PowerSeries.rescale (-1 : K) V_ps = V_ps := by
  have h0 : PowerSeries.coeff 0 (-T_ps) = 0 := by
    rw [map_neg, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [T_ps, TV_zero]
  have hv0 : PowerSeries.coeff 0 V_ps = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [V_ps, TV_zero]
  have hcurve : V_ps ^ 2 = 1 - PowerSeries.C (2 * x1K) * (-T_ps) ^ 2 + (-T_ps) ^ 4 := by
    rw [neg_sq, show (-T_ps) ^ 4 = T_ps ^ 4 by ring]
    exact V_ps_sq
  have hderiv : psDeriv (-T_ps) = PowerSeries.C (-1 : K) * V_ps := by
    rw [psDeriv_neg, psDeriv_T_ps, map_neg, map_one]; ring
  have huniq := jacobi_ode_unique (-1 : K) (-T_ps) V_ps h0 hv0 hcurve hderiv
  exact ⟨huniq.1.symm, huniq.2.symm⟩

@[category API, AMS 11]
lemma V_ps_ne_zero : V_ps ≠ 0 := by
  intro h
  have h0 := congr_arg PowerSeries.constantCoeff h
  rw [V_ps_constantCoeff, map_zero] at h0
  exact one_ne_zero h0

@[category API, AMS 11]
lemma aeval_T_ps_P_K : Polynomial.aeval T_ps P_K = V_ps ^ 2 := by
  rw [V_ps_sq]
  simp only [P_K, map_add, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, algebraMap_K_ps]

@[category API, AMS 11]
lemma aeval_T_ps_constantCoeff (f : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval T_ps f) = f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.eval_monomial]
      rfl
    | succ k =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k),
        mul_zero, map_mul, map_pow, T_ps_constantCoeff]

@[category API, AMS 11]
lemma aeval_T_ps_coeff_one (f : K[X]) :
    PowerSeries.coeff 1 (Polynomial.aeval T_ps f) = f.coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n c =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.coeff_monomial,
        algebraMap_K_ps]
      simp
    | succ k =>
      cases k with
      | zero =>
        simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial, Nat.zero_add, pow_one,
          ↓reduceIte, algebraMap_K_ps, PowerSeries.coeff_C_mul, T_ps_coeff_one, mul_one]
      | succ m =>
        have hne : ¬ (m + 1 + 1 = 1) := by omega
        simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial, hne, ↓reduceIte,
          algebraMap_K_ps, PowerSeries.coeff_C_mul]
        have hpow : PowerSeries.coeff 1 (T_ps ^ (m + 1 + 1)) = 0 := by
          rw [pow_succ, ps_coeff_mul_eq]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
            Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, T_ps_constantCoeff,
            zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero, add_zero]
        rw [hpow, mul_zero]

@[category API, AMS 11]
lemma poly_coeff_one_of_aeval_eq {γ : K} {N D : K[X]}
    (h : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hD0 : D.eval 0 = 1) :
    N.coeff 1 = γ := by
  have h1 := congr_arg (PowerSeries.coeff 1) h
  rw [aeval_T_ps_coeff_one, ps_coeff_mul_eq] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, T_ps_constantCoeff,
    PowerSeries.coeff_rescale, pow_zero, pow_one, T_ps_coeff_one, mul_one, mul_zero, zero_mul,
    aeval_T_ps_constantCoeff, hD0] at h1
  exact h1

@[category API, AMS 11]
lemma poly_diff_curve_of_aeval_eq {γ : K} {N D : K[X]}
    (h : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) :
    (Polynomial.derivative N * D - N * Polynomial.derivative D) ^ 2 * P_K =
      C (γ ^ 2) * (D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4) := by
  apply aeval_T_ps_injective
  have hd := congr_arg psDeriv h
  rw [psDeriv_aeval, psDeriv_mul, psDeriv_rescale, psDeriv_T_ps, psDeriv_aeval, psDeriv_T_ps] at hd
  have hW : Polynomial.aeval T_ps (Polynomial.derivative N * D - N * Polynomial.derivative D) * V_ps =
      PowerSeries.C γ * PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2 := by
    simp only [map_sub, map_mul]
    calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) * V_ps
        = (Polynomial.aeval T_ps (Polynomial.derivative N) * V_ps) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by ring
      _ = (PowerSeries.C γ * PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps D +
            PowerSeries.rescale γ T_ps * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps)) *
              Polynomial.aeval T_ps D -
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) *
              (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by rw [hd, h]
      _ = PowerSeries.C γ * PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2 := by ring
  have hv_sq := V_ps_sq_rescale γ
  have hW_sq := congr_arg (· ^ 2) hW
  simp only [mul_pow, map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps] at hW_sq ⊢
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
          Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) ^ 2 * V_ps ^ 2
      = (PowerSeries.C γ) ^ 2 * (PowerSeries.rescale γ V_ps) ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by
          linear_combination hW_sq
    _ = (PowerSeries.C γ) ^ 2 *
          ((Polynomial.aeval T_ps D) ^ 4 -
            PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
              (Polynomial.aeval T_ps D) ^ 2 +
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4) := by
          rw [hv_sq]; ring
    _ = (PowerSeries.C γ) ^ 2 *
          ((Polynomial.aeval T_ps D) ^ 4 -
            PowerSeries.C (2 * x1K) * (Polynomial.aeval T_ps N) ^ 2 * (Polynomial.aeval T_ps D) ^ 2 +
            (Polynomial.aeval T_ps N) ^ 4) := by rw [← h]

@[category API, AMS 11]
lemma poly_curve_of_odd_aeval {γ : K} {N D V : K[X]}
    (hN : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : V_ps * Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    P_K * V ^ 2 = D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4 := by
  apply aeval_T_ps_injective
  have hv_sq := V_ps_sq_rescale γ
  have hsq := congr_arg (· ^ 2) hV
  simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps]
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc V_ps ^ 2 * Polynomial.aeval T_ps V ^ 2
      = (V_ps * Polynomial.aeval T_ps V) ^ 2 := by ring
    _ = PowerSeries.rescale γ V_ps ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by rw [hsq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4 := by rw [hv_sq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * Polynomial.aeval T_ps N ^ 2 * Polynomial.aeval T_ps D ^ 2 +
          Polynomial.aeval T_ps N ^ 4 := by rw [← hN]

@[category API, AMS 11]
lemma poly_curve_of_even_aeval {γ : K} {N D V : K[X]}
    (hN : V_ps * Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    V ^ 2 = D ^ 4 - C (2 * x1K) * P_K * N ^ 2 * D ^ 2 + P_K ^ 2 * N ^ 4 := by
  apply aeval_T_ps_injective
  have hv_sq := V_ps_sq_rescale γ
  have hsq := congr_arg (· ^ 2) hV
  simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps]
  rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K]
  calc Polynomial.aeval T_ps V ^ 2
      = PowerSeries.rescale γ V_ps ^ 2 * (Polynomial.aeval T_ps D) ^ 4 := by rw [hsq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) ^ 4 := by rw [hv_sq]; ring
    _ = (Polynomial.aeval T_ps D) ^ 4 -
          PowerSeries.C (2 * x1K) * (V_ps * Polynomial.aeval T_ps N) ^ 2 *
            (Polynomial.aeval T_ps D) ^ 2 +
          (V_ps * Polynomial.aeval T_ps N) ^ 4 := by rw [← hN]
    _ = Polynomial.aeval T_ps D ^ 4 -
          PowerSeries.C (2 * x1K) * V_ps ^ 2 * Polynomial.aeval T_ps N ^ 2 *
            Polynomial.aeval T_ps D ^ 2 +
          (V_ps ^ 2) ^ 2 * Polynomial.aeval T_ps N ^ 4 := by ring

@[category API, AMS 11]
lemma poly_wronskian_of_odd_aeval {γ : K} {N D V : K[X]}
    (hN : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D)
    (hV : V_ps * Polynomial.aeval T_ps V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) :
    Polynomial.derivative N * D - N * Polynomial.derivative D = C γ * V := by
  apply aeval_T_ps_injective
  have hd := congr_arg psDeriv hN
  rw [psDeriv_aeval, psDeriv_mul, psDeriv_rescale, psDeriv_T_ps, psDeriv_aeval, psDeriv_T_ps] at hd
  have hmul : Polynomial.aeval T_ps (Polynomial.derivative N * D - N * Polynomial.derivative D) * V_ps =
      Polynomial.aeval T_ps (C γ * V) * V_ps := by
    simp only [map_sub, map_mul, Polynomial.aeval_C]
    have hC : algebraMap K (PowerSeries K) γ = PowerSeries.C γ := rfl
    rw [hC]
    calc (Polynomial.aeval T_ps (Polynomial.derivative N) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * Polynomial.aeval T_ps (Polynomial.derivative D)) * V_ps
        = (Polynomial.aeval T_ps (Polynomial.derivative N) * V_ps) * Polynomial.aeval T_ps D -
            Polynomial.aeval T_ps N * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by ring
      _ = (PowerSeries.C γ * PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps D +
            PowerSeries.rescale γ T_ps * (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps)) *
              Polynomial.aeval T_ps D -
            (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D) *
              (Polynomial.aeval T_ps (Polynomial.derivative D) * V_ps) := by rw [hd, hN]
      _ = PowerSeries.C γ * (PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps D) ^ 2) := by ring
      _ = PowerSeries.C γ * (V_ps * Polynomial.aeval T_ps V) := by rw [← hV]
      _ = PowerSeries.C γ * Polynomial.aeval T_ps V * V_ps := by ring
  exact mul_right_cancel₀ V_ps_ne_zero hmul

/- ### 3.2 Degree-`d` polynomial reversal `revDeg` -/

noncomputable def revDeg (d : ℕ) (f : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff (d - i)) * X ^ i

@[category API, AMS 11]
lemma revDeg_coeff (d : ℕ) (f : K[X]) (i : ℕ) :
    (revDeg d f).coeff i = if i ≤ d then f.coeff (d - i) else 0 := by
  simp only [revDeg, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ d
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]

@[category API, AMS 11]
lemma revDeg_natDegree_le (d : ℕ) (f : K[X]) : (revDeg d f).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [revDeg_coeff, if_neg (by omega)]

@[category API, AMS 11]
lemma revDeg_zero (d : ℕ) : revDeg d 0 = 0 := by
  refine Polynomial.ext fun i => ?_
  simp [revDeg_coeff]

@[category API, AMS 11]
lemma revDeg_add (d : ℕ) (f g : K[X]) : revDeg d (f + g) = revDeg d f + revDeg d g := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_add, revDeg_coeff]
  split_ifs <;> ring

@[category API, AMS 11]
lemma revDeg_neg (d : ℕ) (f : K[X]) : revDeg d (-f) = -revDeg d f := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_neg, revDeg_coeff]
  split_ifs <;> ring

@[category API, AMS 11]
lemma revDeg_sub (d : ℕ) (f g : K[X]) : revDeg d (f - g) = revDeg d f - revDeg d g := by
  rw [sub_eq_add_neg, revDeg_add, revDeg_neg, sub_eq_add_neg]

@[category API, AMS 11]
lemma revDeg_C_mul (d : ℕ) (c : K) (f : K[X]) : revDeg d (C c * f) = C c * revDeg d f := by
  refine Polynomial.ext fun i => ?_
  simp only [Polynomial.coeff_C_mul, revDeg_coeff]
  split_ifs <;> ring

@[category API, AMS 11]
lemma revDeg_sum {ι : Type*} (s : Finset ι) (d : ℕ) (F : ι → K[X]) :
    revDeg d (∑ x ∈ s, F x) = ∑ x ∈ s, revDeg d (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revDeg_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, revDeg_add, ih]

@[category API, AMS 11]
lemma revDeg_shift {m r : ℕ} {f : K[X]} (hf : f.natDegree ≤ m) :
    revDeg (m + r) f = X ^ r * revDeg m f := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hi : i ≤ m + r
  · rw [if_pos hi]
    by_cases hir : r ≤ i
    · rw [if_pos hir, revDeg_coeff, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg hir]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg hi, if_pos (by omega), revDeg_coeff, if_neg (by omega)]

@[category API, AMS 11]
lemma revDeg_mul {d1 d2 : ℕ} {f g : K[X]} (hf : f.natDegree ≤ d1) (hg : g.natDegree ≤ d2) :
    revDeg (d1 + d2) (f * g) = revDeg d1 f * revDeg d2 g := by
  refine Polynomial.ext fun m => ?_
  rw [revDeg_coeff]
  by_cases hm : m ≤ d1 + d2
  · rw [if_pos hm, Polynomial.coeff_mul, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (revDeg d1 f).coeff a * (revDeg d2 g).coeff b)]
    let P1 : ℕ → Prop := fun a => a ≤ d1 ∧ d1 + d2 - m - a ≤ d2
    let P2 : ℕ → Prop := fun b => b ≤ d1 ∧ m - b ≤ d2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d1 + d2 - m + 1)) P1]
    have h1 : ∑ a ∈ (Finset.range (d1 + d2 - m + 1)).filter (fun a => ¬ P1 a),
        f.coeff a * g.coeff (d1 + d2 - m - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d1
      · have ha2 : d2 < d1 + d2 - m - a := by simp only [P1] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), zero_mul]
    rw [h1, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) P2]
    have h2 : ∑ b ∈ (Finset.range (m + 1)).filter (fun b => ¬ P2 b),
        (revDeg d1 f).coeff b * (revDeg d2 g).coeff (m - b) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_filter] at hb
      rw [revDeg_coeff, revDeg_coeff]
      by_cases hb1 : b ≤ d1
      · have hb2 : ¬ (m - b ≤ d2) := by simp only [P2] at hb; omega
        rw [if_pos hb1, if_neg hb2, mul_zero]
      · rw [if_neg hb1, zero_mul]
    rw [h2, add_zero]
    refine Finset.sum_nbij (fun a => d1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, P1, P2] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P1] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P2] at hb
      refine ⟨d1 - b, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, P1]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, P1] at ha
      rw [revDeg_coeff, revDeg_coeff, if_pos (by omega), if_pos (by omega)]
      have heq1 : d1 - (d1 - a) = a := by omega
      have heq2 : d2 - (m - (d1 - a)) = d1 + d2 - m - a := by omega
      rw [heq1, heq2]
  · rw [if_neg hm]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_mul_le)
        (by have := revDeg_natDegree_le d1 f; have := revDeg_natDegree_le d2 g; omega))

@[category API, AMS 11]
lemma revDeg_pow {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d) :
    ∀ n : ℕ, revDeg (n * d) (f ^ n) = (revDeg d f) ^ n
  | 0 => by
    refine Polynomial.ext fun i => ?_
    cases i <;> simp [revDeg_coeff, Polynomial.coeff_one]
  | n + 1 => by
    rw [show (n + 1) * d = n * d + d by ring, pow_succ, pow_succ]
    have hfn : (f ^ n).natDegree ≤ n * d :=
      le_trans (Polynomial.natDegree_pow_le) (Nat.mul_le_mul_left n hf)
    rw [revDeg_mul hfn hf, revDeg_pow hf n]

@[category API, AMS 11]
lemma revDeg_revDeg {d : ℕ} {f : K[X]} (hf : f.natDegree ≤ d) :
    revDeg d (revDeg d f) = f := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  by_cases hi : i ≤ d
  · rw [if_pos hi, revDeg_coeff, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

@[category API, AMS 11]
lemma revDeg_succ_eq_X_mul {d : ℕ} {f g : K[X]} (hf : f.natDegree ≤ d + 1)
    (h : revDeg (d + 1) f = X * g) :
    f.natDegree ≤ d ∧ revDeg d f = g := by
  have hdeg : f.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = d + 1
    · subst hn1
      have h0 := congr_arg (fun p : K[X] => p.coeff 0) h
      rw [revDeg_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_X_mul_zero] at h0
      exact h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨hdeg, ?_⟩
  refine Polynomial.ext fun i => ?_
  have h1 := congr_arg (fun p : K[X] => p.coeff (i + 1)) h
  rw [revDeg_coeff, Polynomial.coeff_X_mul] at h1
  rw [revDeg_coeff]
  by_cases hi : i ≤ d
  · rw [if_pos hi]
    rw [if_pos (by omega)] at h1
    simpa [show d + 1 - (i + 1) = d - i by omega] using h1
  · rw [if_neg hi]
    rw [if_neg (by omega)] at h1
    exact h1

@[category API, AMS 11]
lemma revDeg_P_K : revDeg 4 P_K = P_K := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hP : ∀ k : ℕ, P_K.coeff k =
      if k = 0 then 1 else if k = 2 then -(2 * x1K) else if k = 4 then 1 else 0 := by
    intro k
    simp only [P_K, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 4
  · rw [if_pos hi, hP, hP]
    interval_cases i <;> simp
  · rw [if_neg hi, hP]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    simp [h0, h2, h4]

@[category API, AMS 11]
lemma revDeg_wronskian {d : ℕ} (hd : 1 ≤ d) {f g : K[X]} {eps : K}
    (heps : eps ^ 2 = 1) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hrev : revDeg d f = C eps * g) :
    (Polynomial.derivative f * g - f * Polynomial.derivative g).natDegree ≤ 2 * d - 2 ∧
    revDeg (2 * d - 2) (Polynomial.derivative f * g - f * Polynomial.derivative g) =
      Polynomial.derivative f * g - f * Polynomial.derivative g := by
  have hrev_g : revDeg d g = C eps * f := by
    have h := congr_arg (revDeg d) hrev
    rw [revDeg_revDeg hf, revDeg_C_mul] at h
    calc revDeg d g = C (eps ^ 2) * revDeg d g := by rw [heps, map_one, one_mul]
      _ = C eps * (C eps * revDeg d g) := by rw [map_pow, pow_two]; ring
      _ = C eps * f := by rw [← h]
  have hf_rev : ∀ j ≤ d, f.coeff (d - j) = eps * g.coeff j := by
    intro j hj
    have h := congr_arg (fun p : K[X] => p.coeff j) hrev
    rw [revDeg_coeff, if_pos hj, Polynomial.coeff_C_mul] at h
    exact h
  have hg_rev : ∀ j ≤ d, g.coeff (d - j) = eps * f.coeff j := by
    intro j hj
    have h := congr_arg (fun p : K[X] => p.coeff j) hrev_g
    rw [revDeg_coeff, if_pos hj, Polynomial.coeff_C_mul] at h
    exact h
  set W := Polynomial.derivative f * g - f * Polynomial.derivative g
  have hW_coeff : ∀ m : ℕ, W.coeff m =
      ∑ a ∈ Finset.range (m + 2),
        ((a : K) - ((m + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m + 1 - a) := by
    intro m
    simp only [W, Polynomial.coeff_sub, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Polynomial.derivative f).coeff i * g.coeff j)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i * (Polynomial.derivative g).coeff j)]
    have hsum1 : ∑ i ∈ Finset.range (m + 1), (Polynomial.derivative f).coeff i * g.coeff (m - i) =
        ∑ a ∈ Finset.range (m + 2), (a : K) * f.coeff a * g.coeff (m + 1 - a) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_derivative]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]; push_cast; ring
    have hsum2 : ∑ i ∈ Finset.range (m + 1), f.coeff i * (Polynomial.derivative g).coeff (m - i) =
        ∑ a ∈ Finset.range (m + 2), ((m + 1 - a : ℕ) : K) * f.coeff a * g.coeff (m + 1 - a) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_derivative]
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hdeg : W.natDegree ≤ 2 * d - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hW_coeff]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    by_cases ha1 : a ≤ d
    · by_cases ha2 : m + 1 - a ≤ d
      · have h_eq : a = m + 1 - a := by omega
        rw [← h_eq, sub_self, zero_mul, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
  refine ⟨hdeg, ?_⟩
  refine Polynomial.ext fun m => ?_
  rw [revDeg_coeff]
  by_cases hm : m ≤ 2 * d - 2
  · rw [if_pos hm, hW_coeff, hW_coeff]
    set m' := 2 * d - 2 - m
    let Q1 : ℕ → Prop := fun a => a ≤ d ∧ m' + 1 - a ≤ d
    let Q2 : ℕ → Prop := fun a => a ≤ d ∧ m + 1 - a ≤ d
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m' + 2)) Q1]
    have hq1 : ∑ a ∈ (Finset.range (m' + 2)).filter (fun a => ¬ Q1 a),
        ((a : K) - ((m' + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m' + 1 - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d
      · have ha2 : d < m' + 1 - a := by simp only [Q1] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
    rw [hq1, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 2)) Q2]
    have hq2 : ∑ a ∈ (Finset.range (m + 2)).filter (fun a => ¬ Q2 a),
        ((a : K) - ((m + 1 - a : ℕ) : K)) * f.coeff a * g.coeff (m + 1 - a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter] at ha
      by_cases ha1 : a ≤ d
      · have ha2 : d < m + 1 - a := by simp only [Q2] at ha; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, zero_mul]
    rw [hq2, add_zero]
    refine Finset.sum_nbij (fun a => d - (m' + 1 - a)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Q1, Q2] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q1] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q2] at hb
      refine ⟨d - (m + 1 - b), ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Q1]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, Q1] at ha
      set b := d - (m' + 1 - a)
      have hb_le : b ≤ d := by omega
      have hmb_eq : m + 1 - b = d - a := by omega
      have ha_eq : a = d - (m + 1 - b) := by omega
      have hma_eq : m' + 1 - a = d - b := by omega
      rw [hmb_eq, hma_eq]
      have h1 : f.coeff a = eps * g.coeff (d - a) := by
        have := hf_rev (d - a) (by omega)
        rw [show d - (d - a) = a by omega] at this
        exact this
      have h2 : g.coeff (d - b) = eps * f.coeff b := hg_rev b hb_le
      rw [h1, h2]
      have hcast1 : ((d - b : ℕ) : K) = (d : K) - (b : K) := Nat.cast_sub hb_le
      have hcast2 : ((d - a : ℕ) : K) = (d : K) - (a : K) := Nat.cast_sub ha.2.1
      rw [hcast1, hcast2]
      calc ((a : K) - ((d : K) - (b : K))) * (eps * g.coeff (d - a)) * (eps * f.coeff b)
          = (eps ^ 2) * (((b : K) - ((d : K) - (a : K))) * f.coeff b * g.coeff (d - a)) := by ring
        _ = ((b : K) - ((d : K) - (a : K))) * f.coeff b * g.coeff (d - a) := by rw [heps, one_mul]
  · rw [if_neg hm]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/- ### 3.3 Homogeneous evaluation `homEval` -/

noncomputable def homEval (f N D : K[X]) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * N ^ i * D ^ (d - i)

@[category API, AMS 11]
lemma homEval_inS {f N D : K[X]} {d : ℕ}
    (hf : ∀ i, f.coeff i ∈ S) (hN : ∀ i, N.coeff i ∈ S) (hD : ∀ i, D.coeff i ∈ S) :
    ∀ i, (homEval f N D d).coeff i ∈ S := by
  intro i
  rw [homEval, Polynomial.finsetSum_coeff]
  refine S.sum_mem fun j _ => ?_
  have h1 : ∀ k, (C (f.coeff j) * N ^ j * D ^ (d - j)).coeff k ∈ S :=
    polyInS_mul (polyInS_mul (fun k => by
      rw [Polynomial.coeff_C]; split_ifs; exact hf j; exact S.zero_mem)
      (polyInS_pow hN j)) (polyInS_pow hD (d - j))
  exact h1 i

@[category API, AMS 11]
lemma homEval_eval_zero {f N D : K[X]} {d : ℕ} (hN0 : N.eval 0 = 0) (hD0 : D.eval 0 = 1) :
    (homEval f N D d).eval 0 = f.eval 0 := by
  simp only [homEval, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, hN0, hD0, one_pow, mul_one]
  rw [Finset.sum_eq_single 0]
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · intro j _ hj; rw [zero_pow hj, mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))

@[category API, AMS 11]
lemma homEval_natDegree_le {f N D : K[X]} {d k : ℕ}
    (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ k) :
    (homEval f N D d).natDegree ≤ d * k := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  calc (C (f.coeff i) * N ^ i * D ^ (d - i)).natDegree
      ≤ (C (f.coeff i) * N ^ i).natDegree + (D ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((C (f.coeff i)).natDegree + (N ^ i).natDegree) + (D ^ (d - i)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (0 + i * N.natDegree) + (d - i) * D.natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
          Polynomial.natDegree_pow_le
    _ ≤ i * k + (d - i) * k := by
        simp only [zero_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left i hN) (Nat.mul_le_mul_left (d - i) hD)
    _ = d * k := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]

@[category API, AMS 11]
lemma homEval_add (f g N D : K[X]) (d : ℕ) :
    homEval (f + g) N D d = homEval f N D d + homEval g N D d := by
  simp only [homEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

@[category API, AMS 11]
lemma homEval_C_mul (c : K) (f N D : K[X]) (d : ℕ) :
    homEval (C c * f) N D d = C c * homEval f N D d := by
  simp only [homEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

@[category API, AMS 11]
lemma homEval_one (N D : K[X]) (d : ℕ) : homEval 1 N D d = D ^ d := by
  rw [homEval, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_one, hi]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos d))

@[category API, AMS 11]
lemma homEval_mul {f g N D : K[X]} {d1 d2 : ℕ}
    (hf : f.natDegree ≤ d1) (hg : g.natDegree ≤ d2) :
    homEval (f * g) N D (d1 + d2) = homEval f N D d1 * homEval g N D d2 := by
  rw [homEval, homEval, homEval, Finset.sum_mul]
  conv_rhs => arg 2; ext i; rw [Finset.mul_sum]
  have h1 : ∀ n ∈ Finset.range (d1 + d2 + 1),
      C ((f * g).coeff n) * N ^ n * D ^ (d1 + d2 - n) =
        ∑ i ∈ Finset.range (d1 + 1), ∑ j ∈ Finset.range (d2 + 1),
          if i + j = n then
            C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff j) * N ^ j * D ^ (d2 - j))
          else 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    have hinner : ∀ i ∈ Finset.range (d1 + 1),
        ∑ j ∈ Finset.range (d2 + 1),
          (if i + j = n then
            C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff j) * N ^ j * D ^ (d2 - j))
          else 0) =
        if i ≤ n ∧ n - i ≤ d2 then
          C (f.coeff i * g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n)
        else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hcond : i ≤ n ∧ n - i ≤ d2
      · rw [if_pos hcond, Finset.sum_eq_single (n - i)]
        · rw [if_pos (by omega), map_mul]
          have hNp : N ^ i * N ^ (n - i) = N ^ n := by rw [← pow_add]; congr 1; omega
          have hDp : D ^ (d1 - i) * D ^ (d2 - (n - i)) = D ^ (d1 + d2 - n) := by
            rw [← pow_add]; congr 1; omega
          calc C (f.coeff i) * N ^ i * D ^ (d1 - i) * (C (g.coeff (n - i)) * N ^ (n - i) * D ^ (d2 - (n - i)))
              = C (f.coeff i) * C (g.coeff (n - i)) * (N ^ i * N ^ (n - i)) *
                  (D ^ (d1 - i) * D ^ (d2 - (n - i))) := by ring
            _ = C (f.coeff i) * C (g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n) := by rw [hNp, hDp]
        · intro j _ hne; rw [if_neg (by omega)]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    let Q : ℕ → Prop := fun i => i ≤ d1 ∧ n - i ≤ d2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Q]
    have hz1 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ Q i),
        C (f.coeff i * g.coeff (n - i)) * N ^ n * D ^ (d1 + d2 - n) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      by_cases h1i : i ≤ d1
      · have h2i : d2 < n - i := by simp only [Q] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (by omega), mul_zero, map_zero, zero_mul, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega), zero_mul, map_zero, zero_mul, zero_mul]
    rw [hz1, add_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Q]
    omega
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.sum_eq_single (i + j)]
  · rw [if_pos rfl]
  · intro n _ hne; rw [if_neg (Ne.symm hne)]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

@[category API, AMS 11]
lemma homEval_aeval {f N D : K[X]} {d : ℕ} {h : PowerSeries K}
    (hf : f.natDegree ≤ d)
    (hND : Polynomial.aeval T_ps N = h * Polynomial.aeval T_ps D) :
    Polynomial.aeval T_ps (homEval f N D d) =
      Polynomial.aeval h f * (Polynomial.aeval T_ps D) ^ d := by
  have hf_sum : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' f (d + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
  have haev := congr_arg (Polynomial.aeval h) hf_sum
  rw [haev]
  simp only [homEval, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hND, mul_pow]
  have hpow : (Polynomial.aeval T_ps D) ^ i * (Polynomial.aeval T_ps D) ^ (d - i) =
      (Polynomial.aeval T_ps D) ^ d := by
    rw [← pow_add]; congr 1; omega
  calc algebraMap K (PowerSeries K) (f.coeff i) *
        (h ^ i * (Polynomial.aeval T_ps D) ^ i) * (Polynomial.aeval T_ps D) ^ (d - i)
      = algebraMap K (PowerSeries K) (f.coeff i) * h ^ i *
          ((Polynomial.aeval T_ps D) ^ i * (Polynomial.aeval T_ps D) ^ (d - i)) := by ring
    _ = algebraMap K (PowerSeries K) (f.coeff i) * h ^ i * (Polynomial.aeval T_ps D) ^ d := by
        rw [hpow]

@[category API, AMS 11]
lemma homEval_revDeg {f N D : K[X]} {d k : ℕ} {eps : K}
    (heps : eps ^ 2 = 1) (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ k)
    (hrevN : revDeg k N = C eps * D) :
    revDeg (d * k) (homEval f N D d) = C (eps ^ d) * homEval (revDeg d f) N D d := by
  have hrevD : revDeg k D = C eps * N := by
    have h := congr_arg (revDeg k) hrevN
    rw [revDeg_revDeg hN, revDeg_C_mul] at h
    calc revDeg k D = C (eps ^ 2) * revDeg k D := by rw [heps, map_one, one_mul]
      _ = C eps * (C eps * revDeg k D) := by rw [map_pow, pow_two]; ring
      _ = C eps * N := by rw [← h]
  rw [homEval, revDeg_sum, homEval, Finset.mul_sum]
  refine Finset.sum_nbij (fun i => d - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨d - j, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_range]; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc, revDeg_C_mul]
    have hdk : d * k = i * k + (d - i) * k := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have hNi : (N ^ i).natDegree ≤ i * k :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left i hN)
    have hDi : (D ^ (d - i)).natDegree ≤ (d - i) * k :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (d - i) hD)
    rw [hdk, revDeg_mul hNi hDi, revDeg_pow hN i, revDeg_pow hD (d - i), hrevN, hrevD]
    rw [revDeg_coeff, if_pos (by omega), show d - (d - i) = i by omega]
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
    have heps_mul : C (eps ^ i) * C (eps ^ (d - i)) = C (eps ^ d) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
    calc C (f.coeff i) * (C (eps ^ i) * D ^ i * (C (eps ^ (d - i)) * N ^ (d - i)))
        = (C (eps ^ i) * C (eps ^ (d - i))) * (C (f.coeff i) * N ^ (d - i) * D ^ i) := by ring
      _ = C (eps ^ d) * (C (f.coeff i) * N ^ (d - i) * D ^ i) := by rw [heps_mul]

@[category API, AMS 11]
lemma homEval_natDegree_exact {f N D : K[X]} {d k : ℕ}
    (hf : f.natDegree = d) (hf_ne : f ≠ 0)
    (hN : N.natDegree = k) (hD : D.natDegree < k) :
    (homEval f N D d).natDegree = d * k := by
  have hk_pos : 0 < k := by omega
  have hN_ne : N ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  rw [homEval, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  set rest := ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - i)
  set top := C (f.coeff d) * N ^ d
  have htop_deg : top.natDegree = d * k := by
    rw [Polynomial.natDegree_C_mul hlead_ne, Polynomial.natDegree_pow, hN]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [rest, Finset.range_zero, Finset.sum_empty, zero_add]
    exact htop_deg
  · have hrest_lt : rest.natDegree < d * k := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      have hle : (Finset.range d).fold max 0
          (Polynomial.natDegree ∘ fun i => C (f.coeff i) * N ^ i * D ^ (d - i)) ≤ d * k - 1 := by
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i hi => ?_⟩
        rw [Finset.mem_range] at hi
        dsimp only [Function.comp_apply]
        calc (C (f.coeff i) * N ^ i * D ^ (d - i)).natDegree
            ≤ (C (f.coeff i) * N ^ i).natDegree + (D ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C (f.coeff i)).natDegree + (N ^ i).natDegree) + (D ^ (d - i)).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (0 + i * k) + (d - i) * (k - 1) := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add
                (Nat.add_le_add_left (le_trans Polynomial.natDegree_pow_le (by rw [hN])) _)
                (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ (by omega)))
          _ ≤ d * k - 1 := by
              have h1 : i * k + (d - i) * (k - 1) + (d - i) = d * k := by
                calc i * k + (d - i) * (k - 1) + (d - i)
                    = i * k + (d - i) * ((k - 1) + 1) := by ring
                  _ = i * k + (d - i) * k := by rw [Nat.sub_add_cancel hk_pos]
                  _ = (i + (d - i)) * k := by rw [Nat.add_mul]
                  _ = d * k := by rw [Nat.add_sub_of_le (by omega)]
              omega
      have hdk_pos : 0 < d * k := Nat.mul_pos (by omega) hk_pos
      omega
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
    exact htop_deg

@[category API, AMS 11]
lemma homEval_coprime {f g N D : K[X]} {d : ℕ}
    (hfg : IsCoprime f g) (hND : IsCoprime N D)
    (hf : f.natDegree = d) (hf_ne : f ≠ 0) (hg : g.natDegree ≤ d) :
    IsCoprime (homEval f N D d) (homEval g N D d) := by
  classical
  set Nc := homEval f N D d
  set Dc := homEval g N D d
  set G := EuclideanDomain.gcd Nc Dc
  have hG_unit : IsUnit G := by
    by_contra hnot
    have hG_ne0 : G ≠ 0 := by
      intro h0
      have hNc0 : Nc = 0 := by
        have h1 : G ∣ Nc := EuclideanDomain.gcd_dvd_left Nc Dc
        rw [h0, zero_dvd_iff] at h1
        exact h1
      have hDc0 : Dc = 0 := by
        have h1 : G ∣ Dc := EuclideanDomain.gcd_dvd_right Nc Dc
        rw [h0, zero_dvd_iff] at h1
        exact h1
      obtain ⟨A, B, hAB⟩ := hfg
      set e := max A.natDegree B.natDegree
      have hbez : homEval A N D e * Nc + homEval B N D e * Dc = D ^ (e + d) := by
        rw [← homEval_mul (le_max_left _ _) (le_of_eq hf),
          ← homEval_mul (le_max_right _ _) hg, ← homEval_add, hAB, homEval_one]
      rw [hNc0, hDc0, mul_zero, mul_zero, add_zero] at hbez
      have hD0 : D = 0 := eq_zero_of_pow_eq_zero hbez.symm
      rw [hD0] at hND
      -- If D = 0 and IsCoprime N 0, then IsUnit N, and Nc = C (f.coeff d) * N^d ≠ 0!
      have htop : Nc = C (f.coeff d) * N ^ d := by
        simp only [Nc, homEval, hD0, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hzero : ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * (0 : K[X]) ^ (d - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [zero_pow (by omega), mul_zero]
        rw [hzero, zero_add]
      rw [htop] at hNc0
      have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      have hN_ne0 : N ≠ 0 := by
        intro hN0
        rw [hN0] at hND
        obtain ⟨u, v, huv⟩ := hND
        simp at huv
      have hne : C (f.coeff d) * N ^ d ≠ 0 :=
        mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero]) (pow_ne_zero d hN_ne0)
      exact hne hNc0
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot hG_ne0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_Nc : q ∣ Nc := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left Nc Dc)
    have hq_Dc : q ∣ Dc := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right Nc Dc)
    obtain ⟨A, B, hAB⟩ := hfg
    set e := max A.natDegree B.natDegree
    have hbez : homEval A N D e * Nc + homEval B N D e * Dc = D ^ (e + d) := by
      rw [← homEval_mul (le_max_left _ _) (le_of_eq hf),
        ← homEval_mul (le_max_right _ _) hg, ← homEval_add, hAB, homEval_one]
    have hq_Dpow : q ∣ D ^ (e + d) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hq_Nc _) (dvd_mul_of_dvd_right hq_Dc _)
    have hq_D : q ∣ D := hq_prime.dvd_of_dvd_pow hq_Dpow
    have hNc_split : Nc = C (f.coeff d) * N ^ d +
        D * ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - 1 - i) := by
      rw [show Nc = homEval f N D d from rfl, homEval, Finset.sum_range_succ, Nat.sub_self,
        pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : D * D ^ (d - 1 - i) = D ^ (d - i) := by
        rw [← pow_succ']; congr 1; omega
      calc C (f.coeff i) * N ^ i * D ^ (d - i)
          = C (f.coeff i) * N ^ i * (D * D ^ (d - 1 - i)) := by rw [hpow]
        _ = D * (C (f.coeff i) * N ^ i * D ^ (d - 1 - i)) := by ring
    have hq_top : q ∣ C (f.coeff d) * N ^ d := by
      have h1 : C (f.coeff d) * N ^ d =
          Nc - D * ∑ i ∈ Finset.range d, C (f.coeff i) * N ^ i * D ^ (d - 1 - i) := by
        linear_combination -hNc_split
      rw [h1]
      exact dvd_sub hq_Nc (dvd_mul_of_dvd_left hq_D _)
    have hlead_ne : f.coeff d ≠ 0 := by rw [← hf]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hq_Npow : q ∣ N ^ d := by
      obtain ⟨r, hr⟩ := hq_top
      refine ⟨C (f.coeff d)⁻¹ * r, ?_⟩
      calc N ^ d = C (f.coeff d)⁻¹ * (C (f.coeff d) * N ^ d) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlead_ne, map_one, one_mul]
        _ = C (f.coeff d)⁻¹ * (q * r) := by rw [hr]
        _ = q * (C (f.coeff d)⁻¹ * r) := by ring
    have hq_N : q ∣ N := hq_prime.dvd_of_dvd_pow hq_Npow
    obtain ⟨U, V, hUV⟩ := hND
    have hq_one : q ∣ 1 := by
      rw [← hUV]
      exact dvd_add (dvd_mul_of_dvd_right hq_N _) (dvd_mul_of_dvd_right hq_D _)
    exact hq_prime.not_isUnit (isUnit_of_dvd_one hq_one)
  obtain ⟨u, hu⟩ := hG_unit
  refine ⟨C (1 : K) * (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA Nc Dc,
    C (1 : K) * (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB Nc Dc, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab Nc Dc
  calc C (1 : K) * ↑u⁻¹ * EuclideanDomain.gcdA Nc Dc * Nc +
        C (1 : K) * ↑u⁻¹ * EuclideanDomain.gcdB Nc Dc * Dc
      = ↑u⁻¹ * (Nc * EuclideanDomain.gcdA Nc Dc + Dc * EuclideanDomain.gcdB Nc Dc) := by
          rw [map_one, one_mul]; ring
    _ = ↑u⁻¹ * G := by rw [← hbez]
    _ = ↑u⁻¹ * ↑u := by rw [hu]
    _ = 1 := Units.inv_mul u

/- ### 3.4 Explicit CM endomorphism `[s]` (`s^2 = -7`) -/

noncomputable def N_s : K[X] :=
  C Quad7.s * X - C Quad7.s * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7

noncomputable def D_s : K[X] :=
  1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + C Quad7.s * X ^ 4 - C Quad7.s * X ^ 6

noncomputable def V_s : K[X] :=
  1 + C (⟨1 / 2, 1 / 2⟩ : K) * X ^ 2 + C (⟨6, -5⟩ : K) * X ^ 4 +
    C (⟨-21 / 2, 23 / 2⟩ : K) * X ^ 6 + C (⟨6, -5⟩ : K) * X ^ 8 +
    C (⟨1 / 2, 1 / 2⟩ : K) * X ^ 10 + X ^ 12

@[category API, AMS 11]
lemma quad7_half_mem_S (a b : ℤ) : (⟨(a : ℚ) / 2, (b : ℚ) / 2⟩ : K) ∈ S := by
  refine ⟨1, ⟨a - b, 2 * b⟩, ?_⟩
  ext <;> simp [toK] <;> ring

@[category API, AMS 11]
lemma N_s_inS (i : ℕ) : N_s.coeff i ∈ S := by
  have hs : (Quad7.s : K) ∈ S := by
    have h : (Quad7.s : K) = toK ⟨-1, 2⟩ := by ext <;> simp [toK, Quad7.s]
    rw [h]; exact toK_mem_S _
  have hc5 : (⟨7 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 7 1
  simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  refine S.sub_mem (S.add_mem (S.sub_mem ?_ ?_) ?_) ?_
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc5, S.zero_mem]
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]

@[category API, AMS 11]
lemma D_s_inS (i : ℕ) : D_s.coeff i ∈ S := by
  have hs : (Quad7.s : K) ∈ S := by
    have h : (Quad7.s : K) = toK ⟨-1, 2⟩ := by ext <;> simp [toK, Quad7.s]
    rw [h]; exact toK_mem_S _
  have hc2 : (⟨7 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 7 1
  simp only [D_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine S.sub_mem (S.add_mem (S.sub_mem ?_ ?_) ?_) ?_
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hs, S.zero_mem]

@[category API, AMS 11]
lemma V_s_inS (i : ℕ) : V_s.coeff i ∈ S := by
  have hc2 : (⟨1 / 2, 1 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S 1 1
  have hc4 : (⟨6, -5⟩ : K) ∈ S := by
    have h : (⟨6, -5⟩ : K) = toK ⟨11, -10⟩ := by ext <;> simp [toK] <;> ring
    rw [h]; exact toK_mem_S _
  have hc6 : (⟨-21 / 2, 23 / 2⟩ : K) ∈ S := by simpa using quad7_half_mem_S (-21) 23
  simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc4, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc6, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc4, S.zero_mem]
  · split_ifs <;> simp only [mul_one, mul_zero, hc2, S.zero_mem]
  · split_ifs <;> simp only [S.one_mem, S.zero_mem]

@[category API, AMS 11]
lemma N_s_eval_zero : N_s.eval 0 = 0 := by simp [N_s]
@[category API, AMS 11]
lemma D_s_eval_zero : D_s.eval 0 = 1 := by simp [D_s]
@[category API, AMS 11]
lemma V_s_eval_zero : V_s.eval 0 = 1 := by simp [V_s]

@[category API, AMS 11]
lemma N_s_natDegree_le : N_s.natDegree ≤ 7 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have h1 : 1 ≠ n := by omega
  have h3 : n ≠ 3 := by omega
  have h5 : n ≠ 5 := by omega
  have h7 : n ≠ 7 := by omega
  simp [h1, h3, h5, h7]

@[category API, AMS 11]
lemma D_s_natDegree_le : D_s.natDegree ≤ 6 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [D_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  have h6 : n ≠ 6 := by omega
  simp [h0, h2, h4, h6]

@[category API, AMS 11]
lemma V_s_natDegree_le : V_s.natDegree ≤ 12 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have h0 : n ≠ 0 := by omega
  have h2 : n ≠ 2 := by omega
  have h4 : n ≠ 4 := by omega
  have h6 : n ≠ 6 := by omega
  have h8 : n ≠ 8 := by omega
  have h10 : n ≠ 10 := by omega
  have h12 : n ≠ 12 := by omega
  simp [h0, h2, h4, h6, h8, h10, h12]

@[category API, AMS 11]
lemma revDeg_N_s : revDeg 7 N_s = C (-1 : K) * D_s := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hN : ∀ k : ℕ, N_s.coeff k =
      if k = 1 then Quad7.s else if k = 3 then -Quad7.s
      else if k = 5 then ⟨7 / 2, 1 / 2⟩ else if k = 7 then -1 else 0 := by
    intro k
    simp only [N_s, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  have hD : ∀ k : ℕ, (C (-1 : K) * D_s).coeff k =
      if k = 0 then -1 else if k = 2 then ⟨7 / 2, 1 / 2⟩
      else if k = 4 then -Quad7.s else if k = 6 then Quad7.s else 0 := by
    intro k
    simp only [D_s, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 7
  · rw [if_pos hi, hN, hD]
    interval_cases i <;> simp
  · rw [if_neg hi, hD]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    have h6 : i ≠ 6 := by omega
    simp [h0, h2, h4, h6]

@[category API, AMS 11]
lemma revDeg_V_s : revDeg 12 V_s = V_s := by
  refine Polynomial.ext fun i => ?_
  rw [revDeg_coeff]
  have hV : ∀ k : ℕ, V_s.coeff k =
      if k = 0 then 1 else if k = 2 then ⟨1 / 2, 1 / 2⟩
      else if k = 4 then ⟨6, -5⟩ else if k = 6 then ⟨-21 / 2, 23 / 2⟩
      else if k = 8 then ⟨6, -5⟩ else if k = 10 then ⟨1 / 2, 1 / 2⟩
      else if k = 12 then 1 else 0 := by
    intro k
    simp only [V_s, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | omega | ring
  by_cases hi : i ≤ 12
  · rw [if_pos hi, hV, hV]
    interval_cases i <;> simp
  · rw [if_neg hi, hV]
    have h0 : i ≠ 0 := by omega
    have h2 : i ≠ 2 := by omega
    have h4 : i ≠ 4 := by omega
    have h6 : i ≠ 6 := by omega
    have h8 : i ≠ 8 := by omega
    have h10 : i ≠ 10 := by omega
    have h12 : i ≠ 12 := by omega
    simp [h0, h2, h4, h6, h8, h10, h12]

def ofBaseHom : ℚ →+* K where
  toFun := Quad7.ofBase
  map_one' := by ext <;> simp [Quad7.ofBase]
  map_mul' := fun a b => by ext <;> simp [Quad7.ofBase]
  map_zero' := by ext <;> simp [Quad7.ofBase]
  map_add' := fun a b => by ext <;> simp [Quad7.ofBase]

@[category API, AMS 11]
lemma mapQ_C (a : ℚ) : Polynomial.mapRingHom ofBaseHom (C a) = C (Quad7.ofBase a) := by
  change (C a).map ofBaseHom = C (ofBaseHom a)
  exact Polynomial.map_C ofBaseHom

@[category API, AMS 11]
lemma mapQ_X : Polynomial.mapRingHom ofBaseHom X = X := by
  change (X : ℚ[X]).map ofBaseHom = X
  exact Polynomial.map_X ofBaseHom

@[category API, AMS 11]
lemma nat_mul_C_rat (n : ℕ) (q : ℚ) (m : ℕ) (h : (n : ℚ) * q = m) :
    (n : ℚ[X]) * C q = (m : ℚ[X]) := by
  rw [← map_natCast C n, ← map_mul, h, map_natCast]

@[category API, AMS 11]
lemma C_quad7_split (a b : ℚ) :
    C (⟨a, b⟩ : K) = C (Quad7.ofBase a) + C (Quad7.ofBase b) * C Quad7.s := by
  rw [← map_mul, ← map_add]
  congr 1
  ext <;> simp [Quad7.ofBase, Quad7.s]

@[category API, AMS 11]
lemma poly_quad7_mul {a b c d cs : K[X]} (hcs : cs ^ 2 = -7) :
    (a + b * cs) * (c + d * cs) = (a * c - 7 * b * d) + (a * d + b * c) * cs := by
  linear_combination b * d * hcs

@[category API, AMS 11]
lemma poly_quad7_sq {a b cs : K[X]} (hcs : cs ^ 2 = -7) :
    (a + b * cs) ^ 2 = (a ^ 2 - 7 * b ^ 2) + (2 * a * b) * cs := by
  linear_combination b ^ 2 * hcs

@[category API, AMS 11]
lemma N_s_curve_eq :
    P_K * V_s ^ 2 = D_s ^ 4 - C (2 * x1K) * N_s ^ 2 * D_s ^ 2 + N_s ^ 4 := by
  set cs : K[X] := C Quad7.s
  have hcs : cs ^ 2 = -7 := by
    rw [show cs ^ 2 = C (Quad7.s ^ 2) from (map_pow C _ 2).symm, Quad7.s_sq]
    change C (⟨-7, 0⟩ : K) = -7
    have h : (⟨-7, 0⟩ : K) = (-7 : K) := by ext <;> simp
    rw [h, map_neg, map_ofNat]
  let mapQ : ℚ[X] →+* K[X] := Polynomial.mapRingHom ofBaseHom
  have hmapC : ∀ a b : ℚ, C (⟨a, b⟩ : K) = mapQ (C a) + mapQ (C b) * cs := fun a b => by
    rw [C_quad7_split, ← mapQ_C, ← mapQ_C]
  have hmapQ_X : mapQ X = X := mapQ_X
  have hP : P_K = mapQ (1 - C (15 / 8) * X ^ 2 + X ^ 4) + mapQ (-(C (3 / 8) * X ^ 2)) * cs := by
    have hx : (2 * x1K : K) = ⟨15 / 8, 3 / 8⟩ := by ext <;> simp [x1K] <;> norm_num
    simp only [P_K, hx, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hc2x : C (2 * x1K) = mapQ (C (15 / 8)) + mapQ (C (3 / 8)) * cs := by
    have hx : (2 * x1K : K) = ⟨15 / 8, 3 / 8⟩ := by ext <;> simp [x1K] <;> norm_num
    rw [hx, hmapC]
  have hN : N_s = mapQ (C (7 / 2) * X ^ 5 - X ^ 7) + mapQ (X - X ^ 3 + C (1 / 2) * X ^ 5) * cs := by
    change cs * X - cs * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_mul, map_pow, hmapQ_X]
    ring
  have hD : D_s = mapQ (1 - C (7 / 2) * X ^ 2) + mapQ (-(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6) * cs := by
    change 1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + cs * X ^ 4 - cs * X ^ 6 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hV : V_s =
      mapQ (1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
        C (1 / 2) * X ^ 10 + X ^ 12) +
      mapQ (C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
        C (1 / 2) * X ^ 10) * cs := by
    simp only [V_s, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have hm21 : mapQ (C (-21 / 2 : ℚ)) = -mapQ (C (21 / 2)) := by rw [neg_div, map_neg, map_neg]
    rw [hm21]
    ring
  set P0 : ℚ[X] := 1 - C (15 / 8) * X ^ 2 + X ^ 4
  set P1 : ℚ[X] := -(C (3 / 8) * X ^ 2)
  set N0 : ℚ[X] := C (7 / 2) * X ^ 5 - X ^ 7
  set N1 : ℚ[X] := X - X ^ 3 + C (1 / 2) * X ^ 5
  set D0 : ℚ[X] := 1 - C (7 / 2) * X ^ 2
  set D1 : ℚ[X] := -(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6
  set V0 : ℚ[X] := 1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
    C (1 / 2) * X ^ 10 + X ^ 12
  set V1 : ℚ[X] := C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
    C (1 / 2) * X ^ 10
  have hV2 : V_s ^ 2 = mapQ (V0 ^ 2 - 7 * V1 ^ 2) + mapQ (2 * V0 * V1) * cs := by
    rw [hV, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hPV2 : P_K * V_s ^ 2 =
      mapQ (P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1)) +
      mapQ (P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2)) * cs := by
    rw [hP, hV2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hN2 : N_s ^ 2 = mapQ (N0 ^ 2 - 7 * N1 ^ 2) + mapQ (2 * N0 * N1) * cs := by
    rw [hN, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hD2 : D_s ^ 2 = mapQ (D0 ^ 2 - 7 * D1 ^ 2) + mapQ (2 * D0 * D1) * cs := by
    rw [hD, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  set N20 := N0 ^ 2 - 7 * N1 ^ 2
  set N21 := 2 * N0 * N1
  set D20 := D0 ^ 2 - 7 * D1 ^ 2
  set D21 := 2 * D0 * D1
  have hN4 : N_s ^ 4 = mapQ (N20 ^ 2 - 7 * N21 ^ 2) + mapQ (2 * N20 * N21) * cs := by
    rw [show N_s ^ 4 = (N_s ^ 2) ^ 2 by ring, hN2, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hD4 : D_s ^ 4 = mapQ (D20 ^ 2 - 7 * D21 ^ 2) + mapQ (2 * D20 * D21) * cs := by
    rw [show D_s ^ 4 = (D_s ^ 2) ^ 2 by ring, hD2, poly_quad7_sq hcs]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hN2D2 : N_s ^ 2 * D_s ^ 2 =
      mapQ (N20 * D20 - 7 * N21 * D21) + mapQ (N20 * D21 + N21 * D20) * cs := by
    rw [hN2, hD2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  have hcN2D2 : C (2 * x1K) * N_s ^ 2 * D_s ^ 2 =
      mapQ (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
      mapQ (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) * cs := by
    rw [mul_assoc, hc2x, hN2D2, poly_quad7_mul hcs]
    simp only [map_add, map_sub, map_mul, map_ofNat]
  rw [hPV2, hD4, hcN2D2, hN4]
  have h8c15 : (8 : ℚ[X]) * C (15 / 8 : ℚ) = 15 := nat_mul_C_rat 8 (15 / 8) 15 (by norm_num)
  have h8c3 : (8 : ℚ[X]) * C (3 / 8 : ℚ) = 3 := nat_mul_C_rat 8 (3 / 8) 3 (by norm_num)
  have h2c7 : (2 : ℚ[X]) * C (7 / 2 : ℚ) = 7 := nat_mul_C_rat 2 (7 / 2) 7 (by norm_num)
  have h2c1 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := nat_mul_C_rat 2 (1 / 2) 1 (by norm_num)
  have h2c6 : (2 : ℚ[X]) * C (6 : ℚ) = 12 := nat_mul_C_rat 2 6 12 (by norm_num)
  have h2c21 : (2 : ℚ[X]) * C (21 / 2 : ℚ) = 21 := nat_mul_C_rat 2 (21 / 2) 21 (by norm_num)
  have h2c5 : (2 : ℚ[X]) * C (5 : ℚ) = 10 := nat_mul_C_rat 2 5 10 (by norm_num)
  have h2c23 : (2 : ℚ[X]) * C (23 / 2 : ℚ) = 23 := nat_mul_C_rat 2 (23 / 2) 23 (by norm_num)
  have h8P0 : (8 : ℚ[X]) * P0 = 8 - 15 * X ^ 2 + 8 * X ^ 4 := by
    simp only [P0, mul_add, mul_sub, mul_one, ← mul_assoc, h8c15]
  have h8P1 : (8 : ℚ[X]) * P1 = -(3 * X ^ 2) := by
    simp only [P1, mul_neg, ← mul_assoc, h8c3]
  have h2N0 : (2 : ℚ[X]) * N0 = 7 * X ^ 5 - 2 * X ^ 7 := by
    simp only [N0, mul_sub, ← mul_assoc, h2c7]
  have h2N1 : (2 : ℚ[X]) * N1 = 2 * X - 2 * X ^ 3 + X ^ 5 := by
    simp only [N1, mul_add, mul_sub, ← mul_assoc, h2c1, one_mul]
  have h2D0 : (2 : ℚ[X]) * D0 = 2 - 7 * X ^ 2 := by
    simp only [D0, mul_sub, mul_one, ← mul_assoc, h2c7]
  have h2D1 : (2 : ℚ[X]) * D1 = -X ^ 2 + 2 * X ^ 4 - 2 * X ^ 6 := by
    simp only [D1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c1, one_mul]
  have h2V0 : (2 : ℚ[X]) * V0 =
      2 + X ^ 2 + 12 * X ^ 4 - 21 * X ^ 6 + 12 * X ^ 8 + X ^ 10 + 2 * X ^ 12 := by
    simp only [V0, mul_add, mul_sub, mul_one, ← mul_assoc, h2c1, h2c6, h2c21, one_mul]
  have h2V1 : (2 : ℚ[X]) * V1 = X ^ 2 - 10 * X ^ 4 + 23 * X ^ 6 - 10 * X ^ 8 + X ^ 10 := by
    simp only [V1, mul_add, mul_sub, ← mul_assoc, h2c1, h2c5, h2c23, one_mul]
  have h128_ne : (128 : ℚ[X]) ≠ 0 := by
    rw [← map_ofNat C 128, Ne, Polynomial.C_eq_zero]; norm_num
  have hreal : P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1) =
      (D20 ^ 2 - 7 * D21 ^ 2) -
        (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
        (N20 ^ 2 - 7 * N21 ^ 2) := by
    apply mul_left_cancel₀ h128_ne
    have h4N20 : (4 : ℚ[X]) * N20 = (2 * N0) ^ 2 - 7 * (2 * N1) ^ 2 := by simp only [N20]; ring
    have h4N21 : (4 : ℚ[X]) * N21 = 2 * (2 * N0) * (2 * N1) := by simp only [N21]; ring
    have h4D20 : (4 : ℚ[X]) * D20 = (2 * D0) ^ 2 - 7 * (2 * D1) ^ 2 := by simp only [D20]; ring
    have h4D21 : (4 : ℚ[X]) * D21 = 2 * (2 * D0) * (2 * D1) := by simp only [D21]; ring
    have hL : 128 * (P0 * (V0 ^ 2 - 7 * V1 ^ 2) - 7 * P1 * (2 * V0 * V1)) =
        4 * ((8 * P0) * ((2 * V0) ^ 2 - 7 * (2 * V1) ^ 2) - 7 * (8 * P1) * (2 * (2 * V0) * (2 * V1))) := by ring
    have hR : 128 * ((D20 ^ 2 - 7 * D21 ^ 2) -
          (C (15 / 8) * (N20 * D20 - 7 * N21 * D21) - 7 * C (3 / 8) * (N20 * D21 + N21 * D20)) +
          (N20 ^ 2 - 7 * N21 ^ 2)) =
        8 * ((4 * D20) ^ 2 - 7 * (4 * D21) ^ 2) -
          ((8 * C (15 / 8)) * ((4 * N20) * (4 * D20) - 7 * (4 * N21) * (4 * D21)) -
            7 * (8 * C (3 / 8)) * ((4 * N20) * (4 * D21) + (4 * N21) * (4 * D20))) +
          8 * ((4 * N20) ^ 2 - 7 * (4 * N21) ^ 2) := by ring
    rw [hL, hR, h4N20, h4N21, h4D20, h4D21, h8P0, h8P1, h2N0, h2N1, h2D0, h2D1, h2V0, h2V1, h8c15, h8c3]
    ring
  have himag : P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2) =
      2 * D20 * D21 -
        (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) +
        2 * N20 * N21 := by
    apply mul_left_cancel₀ h128_ne
    have h4N20 : (4 : ℚ[X]) * N20 = (2 * N0) ^ 2 - 7 * (2 * N1) ^ 2 := by simp only [N20]; ring
    have h4N21 : (4 : ℚ[X]) * N21 = 2 * (2 * N0) * (2 * N1) := by simp only [N21]; ring
    have h4D20 : (4 : ℚ[X]) * D20 = (2 * D0) ^ 2 - 7 * (2 * D1) ^ 2 := by simp only [D20]; ring
    have h4D21 : (4 : ℚ[X]) * D21 = 2 * (2 * D0) * (2 * D1) := by simp only [D21]; ring
    have hL : 128 * (P0 * (2 * V0 * V1) + P1 * (V0 ^ 2 - 7 * V1 ^ 2)) =
        4 * ((8 * P0) * (2 * (2 * V0) * (2 * V1)) + (8 * P1) * ((2 * V0) ^ 2 - 7 * (2 * V1) ^ 2)) := by ring
    have hR : 128 * (2 * D20 * D21 -
          (C (15 / 8) * (N20 * D21 + N21 * D20) + C (3 / 8) * (N20 * D20 - 7 * N21 * D21)) +
          2 * N20 * N21) =
        8 * (2 * (4 * D20) * (4 * D21)) -
          ((8 * C (15 / 8)) * ((4 * N20) * (4 * D21) + (4 * N21) * (4 * D20)) +
            (8 * C (3 / 8)) * ((4 * N20) * (4 * D20) - 7 * (4 * N21) * (4 * D21))) +
          8 * (2 * (4 * N20) * (4 * N21)) := by ring
    rw [hL, hR, h4N20, h4N21, h4D20, h4D21, h8P0, h8P1, h2N0, h2N1, h2D0, h2D1, h2V0, h2V1, h8c15, h8c3]
    ring
  rw [hreal, himag]
  simp only [map_add, map_sub]
  ring

@[category API, AMS 11]
lemma N_s_deriv_eq :
    Polynomial.derivative N_s * D_s - N_s * Polynomial.derivative D_s = C Quad7.s * V_s := by
  set cs : K[X] := C Quad7.s
  have hcs : cs ^ 2 = -7 := by
    rw [show cs ^ 2 = C (Quad7.s ^ 2) from (map_pow C _ 2).symm, Quad7.s_sq]
    change C (⟨-7, 0⟩ : K) = -7
    have h : (⟨-7, 0⟩ : K) = (-7 : K) := by ext <;> simp
    rw [h, map_neg, map_ofNat]
  let mapQ : ℚ[X] →+* K[X] := Polynomial.mapRingHom ofBaseHom
  have hmapC : ∀ a b : ℚ, C (⟨a, b⟩ : K) = mapQ (C a) + mapQ (C b) * cs := fun a b => by
    rw [C_quad7_split, ← mapQ_C, ← mapQ_C]
  have hmapQ_X : mapQ X = X := mapQ_X
  have hN' : Polynomial.derivative N_s =
      cs - C (3 : K) * cs * X ^ 2 +
        C (⟨35 / 2, 5 / 2⟩ : K) * X ^ 4 - C (7 : K) * X ^ 6 := by
    have h5 : (5 : K) * (⟨7 / 2, 1 / 2⟩ : K) = ⟨35 / 2, 5 / 2⟩ := by ext <;> simp <;> norm_num
    simp only [N_s, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat]
    have h5' : C (⟨7 / 2, 1 / 2⟩ : K) * (C (5 : K) * X ^ 4) = C (⟨35 / 2, 5 / 2⟩ : K) * X ^ 4 := by
      rw [← mul_assoc, mul_comm (C _), ← map_mul, h5]
    change cs * 1 - cs * (C 3 * X ^ 2) + C (⟨7 / 2, 1 / 2⟩ : K) * (C 5 * X ^ 4) - C 7 * X ^ 6 = _
    rw [h5']; ring
  have hD' : Polynomial.derivative D_s =
      -(C (⟨7, 1⟩ : K) * X) + C (4 : K) * cs * X ^ 3 - C (6 : K) * cs * X ^ 5 := by
    have h2 : (2 : K) * (⟨7 / 2, 1 / 2⟩ : K) = ⟨7, 1⟩ := by
      ext
      · simp; norm_num
      · simp
    simp only [D_s, Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat]
    have h2' : C (⟨7 / 2, 1 / 2⟩ : K) * (C (2 : K) * X ^ 1) = C (⟨7, 1⟩ : K) * X := by
      rw [← mul_assoc, mul_comm (C _), ← map_mul, h2, pow_one]
    change 0 - C (⟨7 / 2, 1 / 2⟩ : K) * (C 2 * X ^ 1) + cs * (C 4 * X ^ 3) - cs * (C 6 * X ^ 5) = _
    rw [h2']; ring
  have hN_sp : N_s = mapQ (C (7 / 2) * X ^ 5 - X ^ 7) + mapQ (X - X ^ 3 + C (1 / 2) * X ^ 5) * cs := by
    change cs * X - cs * X ^ 3 + C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 5 - X ^ 7 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_mul, map_pow, hmapQ_X]
    ring
  have hD_sp : D_s = mapQ (1 - C (7 / 2) * X ^ 2) + mapQ (-(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6) * cs := by
    change 1 - C (⟨7 / 2, 1 / 2⟩ : K) * X ^ 2 + cs * X ^ 4 - cs * X ^ 6 = _
    rw [hmapC]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    ring
  have hN'_sp : Polynomial.derivative N_s =
      mapQ (C (35 / 2) * X ^ 4 - C 7 * X ^ 6) + mapQ (1 - C 3 * X ^ 2 + C (5 / 2) * X ^ 4) * cs := by
    rw [hN', hmapC (35 / 2) (5 / 2)]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hmapQ_X]
    have h3 : mapQ (C (3 : ℚ)) = C (3 : K) := by rw [mapQ_C]; rfl
    have h7 : mapQ (C (7 : ℚ)) = C (7 : K) := by rw [mapQ_C]; rfl
    rw [h3, h7]; ring
  have hD'_sp : Polynomial.derivative D_s =
      mapQ (-(C 7 * X)) + mapQ (-X + C 4 * X ^ 3 - C 6 * X ^ 5) * cs := by
    rw [hD', hmapC 7 1]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have h4 : mapQ (C (4 : ℚ)) = C (4 : K) := by rw [mapQ_C]; rfl
    have h6 : mapQ (C (6 : ℚ)) = C (6 : K) := by rw [mapQ_C]; rfl
    rw [h4, h6]; ring
  have hV_sp : V_s =
      mapQ (1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
        C (1 / 2) * X ^ 10 + X ^ 12) +
      mapQ (C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
        C (1 / 2) * X ^ 10) * cs := by
    simp only [V_s, hmapC, map_add, map_sub, map_neg, map_mul, map_pow, map_one, hmapQ_X]
    have hm21 : mapQ (C (-21 / 2 : ℚ)) = -mapQ (C (21 / 2)) := by rw [neg_div, map_neg, map_neg]
    rw [hm21]; ring
  set N0 : ℚ[X] := C (7 / 2) * X ^ 5 - X ^ 7
  set N1 : ℚ[X] := X - X ^ 3 + C (1 / 2) * X ^ 5
  set D0 : ℚ[X] := 1 - C (7 / 2) * X ^ 2
  set D1 : ℚ[X] := -(C (1 / 2) * X ^ 2) + X ^ 4 - X ^ 6
  set Np0 : ℚ[X] := C (35 / 2) * X ^ 4 - C 7 * X ^ 6
  set Np1 : ℚ[X] := 1 - C 3 * X ^ 2 + C (5 / 2) * X ^ 4
  set Dp0 : ℚ[X] := -(C 7 * X)
  set Dp1 : ℚ[X] := -X + C 4 * X ^ 3 - C 6 * X ^ 5
  set V0 : ℚ[X] := 1 + C (1 / 2) * X ^ 2 + C 6 * X ^ 4 - C (21 / 2) * X ^ 6 + C 6 * X ^ 8 +
    C (1 / 2) * X ^ 10 + X ^ 12
  set V1 : ℚ[X] := C (1 / 2) * X ^ 2 - C 5 * X ^ 4 + C (23 / 2) * X ^ 6 - C 5 * X ^ 8 +
    C (1 / 2) * X ^ 10
  rw [hN'_sp, hD'_sp, hD_sp, hN_sp, hV_sp]
  change (mapQ Np0 + mapQ Np1 * cs) * (mapQ D0 + mapQ D1 * cs) -
      (mapQ N0 + mapQ N1 * cs) * (mapQ Dp0 + mapQ Dp1 * cs) =
    cs * (mapQ V0 + mapQ V1 * cs)
  rw [poly_quad7_mul hcs, poly_quad7_mul hcs]
  have hrhs : cs * (mapQ V0 + mapQ V1 * cs) = mapQ (-7 * V1) + mapQ V0 * cs := by
    simp only [map_mul, map_neg, map_ofNat]
    linear_combination mapQ V1 * hcs
  rw [hrhs]
  have h2c7 : (2 : ℚ[X]) * C (7 / 2 : ℚ) = 7 := nat_mul_C_rat 2 (7 / 2) 7 (by norm_num)
  have h2c1 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := nat_mul_C_rat 2 (1 / 2) 1 (by norm_num)
  have h2c35 : (2 : ℚ[X]) * C (35 / 2 : ℚ) = 35 := nat_mul_C_rat 2 (35 / 2) 35 (by norm_num)
  have h2c7i : (2 : ℚ[X]) * C (7 : ℚ) = 14 := nat_mul_C_rat 2 7 14 (by norm_num)
  have h2c3i : (2 : ℚ[X]) * C (3 : ℚ) = 6 := nat_mul_C_rat 2 3 6 (by norm_num)
  have h2c5h : (2 : ℚ[X]) * C (5 / 2 : ℚ) = 5 := nat_mul_C_rat 2 (5 / 2) 5 (by norm_num)
  have h2c4i : (2 : ℚ[X]) * C (4 : ℚ) = 8 := nat_mul_C_rat 2 4 8 (by norm_num)
  have h2c6i : (2 : ℚ[X]) * C (6 : ℚ) = 12 := nat_mul_C_rat 2 6 12 (by norm_num)
  have h2c21 : (2 : ℚ[X]) * C (21 / 2 : ℚ) = 21 := nat_mul_C_rat 2 (21 / 2) 21 (by norm_num)
  have h2c5i : (2 : ℚ[X]) * C (5 : ℚ) = 10 := nat_mul_C_rat 2 5 10 (by norm_num)
  have h2c23 : (2 : ℚ[X]) * C (23 / 2 : ℚ) = 23 := nat_mul_C_rat 2 (23 / 2) 23 (by norm_num)
  have h2N0 : (2 : ℚ[X]) * N0 = 7 * X ^ 5 - 2 * X ^ 7 := by
    simp only [N0, mul_sub, ← mul_assoc, h2c7]
  have h2N1 : (2 : ℚ[X]) * N1 = 2 * X - 2 * X ^ 3 + X ^ 5 := by
    simp only [N1, mul_add, mul_sub, ← mul_assoc, h2c1, one_mul]
  have h2D0 : (2 : ℚ[X]) * D0 = 2 - 7 * X ^ 2 := by
    simp only [D0, mul_sub, mul_one, ← mul_assoc, h2c7]
  have h2D1 : (2 : ℚ[X]) * D1 = -X ^ 2 + 2 * X ^ 4 - 2 * X ^ 6 := by
    simp only [D1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c1, one_mul]
  have h2Np0 : (2 : ℚ[X]) * Np0 = 35 * X ^ 4 - 14 * X ^ 6 := by
    simp only [Np0, mul_sub, ← mul_assoc, h2c35, h2c7i]
  have h2Np1 : (2 : ℚ[X]) * Np1 = 2 - 6 * X ^ 2 + 5 * X ^ 4 := by
    simp only [Np1, mul_add, mul_sub, mul_one, ← mul_assoc, h2c3i, h2c5h]
  have h2Dp0 : (2 : ℚ[X]) * Dp0 = -(14 * X) := by
    simp only [Dp0, mul_neg, ← mul_assoc, h2c7i]
  have h2Dp1 : (2 : ℚ[X]) * Dp1 = -(2 * X) + 8 * X ^ 3 - 12 * X ^ 5 := by
    simp only [Dp1, mul_add, mul_sub, mul_neg, ← mul_assoc, h2c4i, h2c6i]
  have h2V0 : (2 : ℚ[X]) * V0 =
      2 + X ^ 2 + 12 * X ^ 4 - 21 * X ^ 6 + 12 * X ^ 8 + X ^ 10 + 2 * X ^ 12 := by
    simp only [V0, mul_add, mul_sub, mul_one, ← mul_assoc, h2c1, h2c6i, h2c21, one_mul]
  have h2V1 : (2 : ℚ[X]) * V1 = X ^ 2 - 10 * X ^ 4 + 23 * X ^ 6 - 10 * X ^ 8 + X ^ 10 := by
    simp only [V1, mul_add, mul_sub, ← mul_assoc, h2c1, h2c5i, h2c23, one_mul]
  have h4_ne : (4 : ℚ[X]) ≠ 0 := by rw [← map_ofNat C 4, Ne, Polynomial.C_eq_zero]; norm_num
  have hreal : (Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1) = -7 * V1 := by
    apply mul_left_cancel₀ h4_ne
    have hL : 4 * ((Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1)) =
        ((2 * Np0) * (2 * D0) - 7 * (2 * Np1) * (2 * D1)) -
          ((2 * N0) * (2 * Dp0) - 7 * (2 * N1) * (2 * Dp1)) := by ring
    have hR : 4 * (-7 * V1) = -14 * (2 * V1) := by ring
    rw [hL, hR, h2Np0, h2Np1, h2D0, h2D1, h2N0, h2N1, h2Dp0, h2Dp1, h2V1]
    ring
  have himag : (Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0) = V0 := by
    apply mul_left_cancel₀ h4_ne
    have hL : 4 * ((Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0)) =
        ((2 * Np0) * (2 * D1) + (2 * Np1) * (2 * D0)) -
          ((2 * N0) * (2 * Dp1) + (2 * N1) * (2 * Dp0)) := by ring
    have hR : 4 * V0 = 2 * (2 * V0) := by ring
    rw [hL, hR, h2Np0, h2Np1, h2D0, h2D1, h2N0, h2N1, h2Dp0, h2Dp1, h2V0]
    ring
  have hsub1 : mapQ Np0 * mapQ D0 - 7 * mapQ Np1 * mapQ D1 -
      (mapQ N0 * mapQ Dp0 - 7 * mapQ N1 * mapQ Dp1) =
      mapQ ((Np0 * D0 - 7 * Np1 * D1) - (N0 * Dp0 - 7 * N1 * Dp1)) := by
    simp only [map_sub, map_mul, map_ofNat]
  have hsub2 : mapQ Np0 * mapQ D1 + mapQ Np1 * mapQ D0 -
      (mapQ N0 * mapQ Dp1 + mapQ N1 * mapQ Dp0) =
      mapQ ((Np0 * D1 + Np1 * D0) - (N0 * Dp1 + N1 * Dp0)) := by
    simp only [map_sub, map_add, map_mul]
  rw [← hreal, ← himag]
  linear_combination hsub1 + cs * hsub2

@[category API, AMS 11]
lemma N_s_aeval :
    Polynomial.aeval T_ps N_s = PowerSeries.rescale Quad7.s T_ps * Polynomial.aeval T_ps D_s ∧
    V_ps * Polynomial.aeval T_ps V_s =
      PowerSeries.rescale Quad7.s V_ps * (Polynomial.aeval T_ps D_s) ^ 2 := by
  set Ds := Polynomial.aeval T_ps D_s
  set Ns := Polynomial.aeval T_ps N_s
  set Vs := Polynomial.aeval T_ps V_s
  have hDs0 : PowerSeries.constantCoeff Ds = 1 := by rw [aeval_T_ps_constantCoeff, D_s_eval_zero]
  have hDu : IsUnit Ds := by rw [PowerSeries.isUnit_iff_constantCoeff, hDs0]; exact isUnit_one
  obtain ⟨uD, huD⟩ := hDu
  let invD : PowerSeries K := (uD⁻¹ : (PowerSeries K)ˣ)
  have hD_inv : Ds * invD = 1 := by rw [← huD]; exact Units.mul_inv uD
  have hinv_D : invD * Ds = 1 := by rw [mul_comm, hD_inv]
  have hinv0 : PowerSeries.constantCoeff invD = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hD_inv
    simp only [map_mul, hDs0, one_mul, map_one] at h0; exact h0
  let H := Ns * invD
  let W := V_ps * Vs * invD ^ 2
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H, Ns, aeval_T_ps_constantCoeff, N_s_eval_zero]
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [W, Vs, V_ps_constantCoeff, aeval_T_ps_constantCoeff, V_s_eval_zero, hinv0]
  have hcurve_num : V_ps ^ 2 * Vs ^ 2 =
      Ds ^ 4 - PowerSeries.C (2 * x1K) * Ns ^ 2 * Ds ^ 2 + Ns ^ 4 := by
    have h := congr_arg (Polynomial.aeval T_ps) N_s_curve_eq
    simp only [map_mul, map_pow, map_add, map_sub, Polynomial.aeval_C, algebraMap_K_ps] at h
    rw [aeval_T_ps_P_K, ← map_mul PowerSeries.C (2 : K) x1K] at h
    exact h
  have hcurve : W ^ 2 = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by
    have h4 := congr_arg (invD ^ 4 * ·) hcurve_num
    calc W ^ 2 = invD ^ 4 * (V_ps ^ 2 * Vs ^ 2) := by simp only [W]; ring
      _ = (invD * Ds) ^ 4 - PowerSeries.C (2 * x1K) * (Ns * invD) ^ 2 * (invD * Ds) ^ 2 +
            (Ns * invD) ^ 4 := by rw [h4]; ring
      _ = 1 - PowerSeries.C (2 * x1K) * H ^ 2 + H ^ 4 := by rw [hinv_D]; simp only [H]; ring
  have hderiv : psDeriv H = PowerSeries.C Quad7.s * W := by
    have hinv' : psDeriv invD = -(psDeriv Ds * invD ^ 2) := by
      have h0 := congr_arg psDeriv hD_inv
      rw [psDeriv_mul, psDeriv_one] at h0
      have h1 : Ds * (psDeriv invD + psDeriv Ds * invD ^ 2) = 0 := by
        calc Ds * (psDeriv invD + psDeriv Ds * invD ^ 2)
            = psDeriv Ds * invD + Ds * psDeriv invD + psDeriv Ds * invD * (Ds * invD - 1) := by ring
          _ = 0 := by rw [h0, hD_inv]; ring
      have h2 := congr_arg (invD * ·) h1
      rw [mul_zero, ← mul_assoc, hinv_D, one_mul] at h2
      linear_combination h2
    have hND' : psDeriv Ns * Ds - Ns * psDeriv Ds = PowerSeries.C Quad7.s * V_ps * Vs := by
      have h := congr_arg (Polynomial.aeval T_ps) N_s_deriv_eq
      simp only [map_sub, map_mul, Polynomial.aeval_C] at h
      have hC : algebraMap K (PowerSeries K) Quad7.s = PowerSeries.C Quad7.s := rfl
      rw [hC] at h
      simp only [Ns, Ds, psDeriv_aeval, psDeriv_T_ps]
      calc Polynomial.aeval T_ps (Polynomial.derivative N_s) * V_ps * Ds -
            Ns * (Polynomial.aeval T_ps (Polynomial.derivative D_s) * V_ps)
          = (Polynomial.aeval T_ps (Polynomial.derivative N_s) * Ds -
              Ns * Polynomial.aeval T_ps (Polynomial.derivative D_s)) * V_ps := by ring
        _ = PowerSeries.C Quad7.s * Vs * V_ps := by rw [h]
        _ = PowerSeries.C Quad7.s * V_ps * Vs := by ring
    rw [show H = Ns * invD from rfl, psDeriv_mul, hinv']
    calc psDeriv Ns * invD + Ns * -(psDeriv Ds * invD ^ 2)
        = (psDeriv Ns * (Ds * invD) - Ns * psDeriv Ds * invD) * invD := by rw [hD_inv]; ring
      _ = (psDeriv Ns * Ds - Ns * psDeriv Ds) * invD ^ 2 := by ring
      _ = PowerSeries.C Quad7.s * W := by rw [hND']; simp only [W]; ring
  obtain ⟨hHT, hWV⟩ := jacobi_ode_unique Quad7.s H W hH0 hW0 hcurve hderiv
  constructor
  · calc Ns = Ns * (invD * Ds) := by rw [hinv_D, mul_one]
      _ = H * Ds := by simp only [H]; ring
      _ = PowerSeries.rescale Quad7.s T_ps * Ds := by rw [hHT]
  · calc V_ps * Vs = (V_ps * Vs) * (invD * Ds) ^ 2 := by rw [hinv_D, one_pow, mul_one]
      _ = W * Ds ^ 2 := by simp only [W]; ring
      _ = PowerSeries.rescale Quad7.s V_ps * Ds ^ 2 := by rw [hWV]

/- ### 3.5 `JPoint`, `ValidJPoint`, Doubling, Addition, 1D Ladder, and Composition with `[s]` -/

structure JPoint where
  typ : Bool
  N : K[X]
  D : K[X]
  V : K[X]

structure ValidJPoint (γ : K) (d : ℕ) (eps : K) (pt : JPoint) : Prop where
  heps : eps ^ 2 = 1
  hN_inS : ∀ i, pt.N.coeff i ∈ S
  hD_inS : ∀ i, pt.D.coeff i ∈ S
  hV_inS : ∀ i, pt.V.coeff i ∈ S
  hN0 : pt.N.eval 0 = 0
  hD0 : pt.D.eval 0 = 1
  hV0 : pt.V.eval 0 = 1
  hdeg : if pt.typ then
      4 ≤ d ∧ Even d ∧ pt.D.natDegree ≤ d ∧ pt.N.natDegree ≤ d - 2 ∧ pt.V.natDegree ≤ 2 * d
    else
      1 ≤ d ∧ pt.N.natDegree ≤ d ∧ pt.D.natDegree ≤ d - 1 ∧ pt.V.natDegree ≤ 2 * d - 2
  hrev : if pt.typ then
      revDeg d pt.D = C eps * pt.D ∧ revDeg (d - 2) pt.N = C (-eps) * pt.N ∧ revDeg (2 * d) pt.V = pt.V
    else
      revDeg d pt.N = C eps * pt.D ∧ revDeg d pt.D = C eps * pt.N ∧ revDeg (2 * d - 2) pt.V = pt.V
  heval : if pt.typ then
      V_ps * Polynomial.aeval T_ps pt.N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D ∧
      Polynomial.aeval T_ps pt.V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps pt.D) ^ 2
    else
      Polynomial.aeval T_ps pt.N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D ∧
      V_ps * Polynomial.aeval T_ps pt.V = PowerSeries.rescale γ V_ps * (Polynomial.aeval T_ps pt.D) ^ 2

noncomputable def pt1 : JPoint := ⟨false, X, 1, 1⟩

@[category API, AMS 11]
lemma valid_pt1 : ValidJPoint 1 1 1 pt1 where
  heps := by ring
  hN_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_X]; split_ifs; exact S.one_mem; exact S.zero_mem
  hD_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem
  hV_inS := fun i => by
    rw [pt1]; dsimp only; rw [Polynomial.coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem
  hN0 := by simp [pt1]
  hD0 := by simp [pt1]
  hV0 := by simp [pt1]
  hdeg := by simp [pt1]
  hrev := by
    simp only [pt1, Bool.false_eq_true, ↓reduceIte, map_one, one_mul, Nat.mul_one, Nat.sub_self]
    refine ⟨?_, ?_, ?_⟩
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_one]
      cases i with | zero => simp | succ k => simp [Polynomial.coeff_X]
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_X]
      cases i with
      | zero => simp [Polynomial.coeff_one]
      | succ k => cases k with | zero => simp [Polynomial.coeff_one] | succ m => simp [show ¬(m + 2 ≤ 1) by omega]
    · refine Polynomial.ext fun i => ?_; rw [revDeg_coeff, Polynomial.coeff_one]
      cases i <;> simp [Polynomial.coeff_one]
  heval := by simp [pt1, PowerSeries.rescale_one]

noncomputable def ptS : JPoint := ⟨false, N_s, D_s, V_s⟩

@[category API, AMS 11]
lemma valid_ptS : ValidJPoint Quad7.s 7 (-1) ptS where
  heps := by ring
  hN_inS := N_s_inS
  hD_inS := D_s_inS
  hV_inS := V_s_inS
  hN0 := N_s_eval_zero
  hD0 := D_s_eval_zero
  hV0 := V_s_eval_zero
  hdeg := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, N_s_natDegree_le, D_s_natDegree_le, V_s_natDegree_le⟩
  hrev := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    have hrevD : revDeg 7 D_s = C (-1 : K) * N_s := by
      have h := congr_arg (revDeg 7) revDeg_N_s
      rw [revDeg_revDeg N_s_natDegree_le, revDeg_C_mul] at h
      calc revDeg 7 D_s = C (-1 : K) * (C (-1 : K) * revDeg 7 D_s) := by
              rw [← mul_assoc, ← map_mul]; simp
        _ = C (-1 : K) * N_s := by rw [← h]
    exact ⟨revDeg_N_s, hrevD, revDeg_V_s⟩
  heval := by
    simp only [ptS, Bool.false_eq_true, ↓reduceIte]
    exact N_s_aeval

noncomputable def negJPoint (pt : JPoint) : JPoint := ⟨pt.typ, -pt.N, pt.D, pt.V⟩

@[category API, AMS 11]
lemma valid_negJPoint {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (-γ) d (if pt.typ then eps else -eps) (negJPoint pt) := by
  have hresT : PowerSeries.rescale (-γ) T_ps = -PowerSeries.rescale γ T_ps := by
    rw [show -γ = γ * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.1, map_neg]
  have hresV : PowerSeries.rescale (-γ) V_ps = PowerSeries.rescale γ V_ps := by
    rw [show -γ = γ * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.2]
  cases htyp : pt.typ
  · have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination h.heps,
      polyInS_neg h.hN_inS, h.hD_inS, h.hV_inS,
      by simp [negJPoint, h.hN0], h.hD0, h.hV0, ?_, ?_, ?_⟩
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, Polynomial.natDegree_neg]
      exact hdeg
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, revDeg_neg, map_neg, neg_mul,
        mul_neg, neg_neg]
      exact ⟨by rw [hrev.1], by rw [hrev.2.1], hrev.2.2⟩
    · simp only [negJPoint, htyp, Bool.false_eq_true, ↓reduceIte, map_neg, hresT, hresV, neg_mul]
      exact ⟨by rw [heval.1], heval.2⟩
  · have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    refine ⟨h.heps, polyInS_neg h.hN_inS, h.hD_inS, h.hV_inS,
      by simp [negJPoint, h.hN0], h.hD0, h.hV0, ?_, ?_, ?_⟩
    · simp only [negJPoint, htyp, ↓reduceIte, Polynomial.natDegree_neg]
      exact hdeg
    · simp only [negJPoint, htyp, ↓reduceIte, revDeg_neg, mul_neg]
      exact ⟨hrev.1, by rw [hrev.2.1], hrev.2.2⟩
    · simp only [negJPoint, htyp, ↓reduceIte, map_neg, mul_neg, hresT, hresV, neg_mul]
      exact ⟨by rw [heval.1], heval.2⟩

noncomputable def dblJPoint (pt : JPoint) : JPoint :=
  if pt.typ then
    ⟨true,
      C 2 * pt.N * pt.V * pt.D,
      pt.D ^ 4 - P_K ^ 2 * pt.N ^ 4,
      (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4) +
        C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4⟩
  else
    ⟨true,
      C 2 * pt.N * pt.V * pt.D,
      pt.D ^ 4 - pt.N ^ 4,
      (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + pt.N ^ 4) +
        C 4 * pt.N ^ 4 * pt.D ^ 4⟩

@[category API, AMS 11]
lemma polyInS_C {c : K} (hc : c ∈ S) : ∀ i, (C c : K[X]).coeff i ∈ S := by
  intro i; rw [Polynomial.coeff_C]; split_ifs; exact hc; exact S.zero_mem

@[category API, AMS 11]
lemma valid_dblJPoint {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (2 * γ) (4 * d) (if pt.typ then 1 else -1) (dblJPoint pt) := by
  have h2S : (2 : K) ∈ S := by rw [show (2 : K) = 1 + 1 by norm_num]; exact S.add_mem S.one_mem S.one_mem
  have h4S : (4 : K) ∈ S := by rw [show (4 : K) = 2 * 2 by norm_num]; exact S.mul_mem h2S h2S
  have h2xS : (2 * x1K : K) ∈ S := S.mul_mem h2S x1K_mem_S
  have hadd := jacobi_add_law γ γ
  have h2γ : γ + γ = 2 * γ := by ring
  rw [h2γ] at hadd
  cases htyp : pt.typ
  · -- Odd → Even
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd1, hNd, hDd, hVd⟩ := hdeg
    obtain ⟨hrevN, hrevD, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hDd' : pt.D.natDegree ≤ d := by omega
    have hdbl : dblJPoint pt =
        ⟨true, C 2 * pt.N * pt.V * pt.D, pt.D ^ 4 - pt.N ^ 4,
          (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + pt.N ^ 4) +
            C 4 * pt.N ^ 4 * pt.D ^ 4⟩ := by simp [dblJPoint, htyp]
    rw [hdbl]
    refine ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h.hN_inS) h.hV_inS) h.hD_inS
    · exact polyInS_sub (polyInS_pow h.hD_inS 4) (polyInS_pow h.hN_inS 4)
    · exact polyInS_add
        (polyInS_mul
          (polyInS_sub (polyInS_mul P_K_inS (polyInS_pow h.hV_inS 2))
            (polyInS_mul (polyInS_mul (polyInS_C h2xS) (polyInS_pow h.hN_inS 2))
              (polyInS_pow h.hD_inS 2)))
          (polyInS_add (polyInS_pow h.hD_inS 4) (polyInS_pow h.hN_inS 4)))
        (polyInS_mul (polyInS_mul (polyInS_C h4S) (polyInS_pow h.hN_inS 4))
          (polyInS_pow h.hD_inS 4))
    · simp [h.hN0]
    · simp [h.hD0, h.hN0]
    · simp [P_K_eval_zero, h.hV0, h.hN0, h.hD0]
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨2 * d, by omega⟩, ?_, ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
          (le_trans Polynomial.natDegree_pow_le (by omega))
          (le_trans Polynomial.natDegree_pow_le (by omega)))
      · calc (C 2 * pt.N * pt.V * pt.D).natDegree
            ≤ (C 2 * pt.N * pt.V).natDegree + pt.D.natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C 2 * pt.N).natDegree + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (((C (2 : K)).natDegree + pt.N.natDegree) + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
          _ ≤ 4 * d - 2 := by rw [Polynomial.natDegree_C]; omega
      · have hPV2_deg : (P_K * pt.V ^ 2).natDegree ≤ 4 * d := by
          calc (P_K * pt.V ^ 2).natDegree
              ≤ P_K.natDegree + (pt.V ^ 2).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 4 + 2 * pt.V.natDegree := by rw [P_K_natDegree]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
            _ ≤ 4 * d := by omega
        have hND2_deg : (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          calc (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree
              ≤ (C (2 * x1K) * pt.N ^ 2).natDegree + (pt.D ^ 2).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((C (2 * x1K)).natDegree + (pt.N ^ 2).natDegree) + (pt.D ^ 2).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 2 * pt.N.natDegree) + 2 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
                  Polynomial.natDegree_pow_le
            _ ≤ 4 * d := by omega
        have hsum4_deg : (pt.D ^ 4 + pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega))
            (le_trans Polynomial.natDegree_pow_le (by omega)))
        have h4ND_deg : (C 4 * pt.N ^ 4 * pt.D ^ 4).natDegree ≤ 8 * d := by
          calc (C 4 * pt.N ^ 4 * pt.D ^ 4).natDegree
              ≤ (C 4 * pt.N ^ 4).natDegree + (pt.D ^ 4).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((C (4 : K)).natDegree + (pt.N ^ 4).natDegree) + (pt.D ^ 4).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 4 * pt.N.natDegree) + 4 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
                  Polynomial.natDegree_pow_le
            _ ≤ 8 * d := by omega
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by
            have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPV2_deg hND2_deg); omega))
          (by omega))
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
      have he4 : eps ^ 4 = 1 := by calc eps ^ 4 = (eps ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h.heps, one_pow]
      have he2 : eps ^ 2 = 1 := h.heps
      refine ⟨?_, ?_, ?_⟩
      · rw [revDeg_sub, revDeg_pow hDd' 4, revDeg_pow hNd 4, hrevD, hrevN, mul_pow, mul_pow,
          ← map_pow, he4, map_one, one_mul, map_neg, map_one]
        ring
      · rw [show 4 * d - 2 = (d + (2 * d - 2)) + d by omega, mul_assoc (C 2), mul_assoc (C 2),
          revDeg_C_mul]
        have hNV_deg : (pt.N * pt.V).natDegree ≤ d + (2 * d - 2) :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        rw [revDeg_mul hNV_deg hDd', revDeg_mul hNd hVd,
          hrevN, hrevV, hrevD, map_one, one_mul]
        calc C 2 * (C eps * pt.D * pt.V * (C eps * pt.N))
            = C (eps ^ 2) * (C 2 * (pt.N * pt.V * pt.D)) := by rw [map_pow]; ring
          _ = C 2 * (pt.N * pt.V * pt.D) := by rw [he2, map_one, one_mul]
      · have hPV2_rev : revDeg (4 * d) (P_K * pt.V ^ 2) = P_K * pt.V ^ 2 := by
          rw [show 4 * d = 4 + 2 * (2 * d - 2) by omega]
          rw [revDeg_mul (le_of_eq P_K_natDegree)
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hVd))]
          rw [revDeg_P_K, revDeg_pow hVd 2, hrevV]
        have hND2_rev : revDeg (4 * d) (C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2) =
            C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2 := by
          rw [mul_assoc, revDeg_C_mul, show 4 * d = 2 * d + 2 * d by omega]
          rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hNd))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hDd'))]
          rw [revDeg_pow hNd 2, revDeg_pow hDd' 2, hrevN, hrevD, mul_pow, mul_pow, ← map_pow, he2,
            map_one, one_mul]
          ring
        have hsum4_rev : revDeg (4 * d) (pt.D ^ 4 + pt.N ^ 4) = pt.D ^ 4 + pt.N ^ 4 := by
          rw [revDeg_add, revDeg_pow hDd' 4, revDeg_pow hNd 4, hrevD, hrevN, mul_pow, mul_pow,
            ← map_pow, he4, map_one]
          ring
        have h4ND_rev : revDeg (8 * d) (C 4 * pt.N ^ 4 * pt.D ^ 4) = C 4 * pt.N ^ 4 * pt.D ^ 4 := by
          rw [mul_assoc, revDeg_C_mul, show 8 * d = 4 * d + 4 * d by omega]
          rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hNd))
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hDd'))]
          rw [revDeg_pow hNd 4, revDeg_pow hDd' 4, hrevN, hrevD, mul_pow, mul_pow, ← map_pow, he4,
            map_one, one_mul]
          ring
        have hL_deg : (P_K * pt.V ^ 2 - C (2 * x1K) * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le
              (by rw [P_K_natDegree]; have := Polynomial.natDegree_pow_le (p := pt.V) (n := 2); omega)
          · exact le_trans Polynomial.natDegree_mul_le (by
              have h1 := Polynomial.natDegree_mul_le (p := C (2 * x1K)) (q := pt.N ^ 2)
              have h2 := Polynomial.natDegree_pow_le (p := pt.N) (n := 2)
              have h3 := Polynomial.natDegree_pow_le (p := pt.D) (n := 2)
              rw [Polynomial.natDegree_C] at h1; omega)
        have hR_deg : (pt.D ^ 4 + pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega))
            (le_trans Polynomial.natDegree_pow_le (by omega)))
        rw [show 2 * (4 * d) = 8 * d by omega, revDeg_add, h4ND_rev,
          show 8 * d = 4 * d + 4 * d by omega, revDeg_mul hL_deg hR_deg, revDeg_sub,
          hPV2_rev, hND2_rev, hsum4_rev]
    · simp only [↓reduceIte]
      set t1 := PowerSeries.rescale γ T_ps
      set v1 := PowerSeries.rescale γ V_ps
      set aN := Polynomial.aeval T_ps pt.N
      set aD := Polynomial.aeval T_ps pt.D
      set aV := Polynomial.aeval T_ps pt.V
      have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by
        rw [map_ofNat]
      have hC4 : algebraMap K (PowerSeries K) (4 : K) = (4 : PowerSeries K) := by
        rw [map_ofNat]
      have hC2x : algebraMap K (PowerSeries K) (2 * x1K) = PowerSeries.C (2 * x1K) := rfl
      have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      constructor
      · simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, hC2]
        calc V_ps * (2 * aN * aV * aD)
            = (2 * (t1 * aD) * (v1 * aD ^ 2)) * aD := by rw [← hevalN, ← hevalV]; ring
          _ = (t1 * v1 + t1 * v1) * aD ^ 4 := by ring
          _ = (PowerSeries.rescale (2 * γ) T_ps * (1 - t1 ^ 2 * t1 ^ 2)) * aD ^ 4 := by rw [hadd.1]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (t1 * aD) ^ 4) := by ring
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - aN ^ 4) := by rw [← hevalN]
      · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC4, algebraMap_K_ps, aeval_T_ps_P_K]
        rw [← map_mul PowerSeries.C (2 : K) x1K]
        calc (V_ps ^ 2 * aV ^ 2 - PowerSeries.C (2 * x1K) * aN ^ 2 * aD ^ 2) * (aD ^ 4 + aN ^ 4) +
              4 * aN ^ 4 * aD ^ 4
            = ((V_ps * aV) ^ 2 - PowerSeries.C (2 * x1K) * aN ^ 2 * aD ^ 2) * (aD ^ 4 + aN ^ 4) +
                4 * aN ^ 4 * aD ^ 4 := by ring
          _ = ((v1 * aD ^ 2) ^ 2 - PowerSeries.C (2 * x1K) * (t1 * aD) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (t1 * aD) ^ 4) + 4 * (t1 * aD) ^ 4 * aD ^ 4 := by rw [hevalV, hevalN]
          _ = ((v1 * v1 - PowerSeries.C (2 * x1K) * t1 * t1) * (1 + t1 ^ 2 * t1 ^ 2) +
                PowerSeries.C 2 * t1 * t1 * (t1 ^ 2 + t1 ^ 2)) * aD ^ 8 := by rw [h2ps]; ring
          _ = (PowerSeries.rescale (2 * γ) V_ps * (1 - t1 ^ 2 * t1 ^ 2) ^ 2) * aD ^ 8 := by
                rw [hadd.2]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (t1 * aD) ^ 4) ^ 2 := by ring
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - aN ^ 4) ^ 2 := by rw [← hevalN]
  · -- Even → Even
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd4, hdEven, hDd, hNd, hVd⟩ := hdeg
    obtain ⟨hrevD, hrevN, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hdbl : dblJPoint pt =
        ⟨true, C 2 * pt.N * pt.V * pt.D, pt.D ^ 4 - P_K ^ 2 * pt.N ^ 4,
          (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) * (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4) +
            C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4⟩ := by simp [dblJPoint, htyp]
    rw [hdbl]
    have hPN2_deg : (P_K * pt.N ^ 2).natDegree ≤ 2 * d := by
      calc (P_K * pt.N ^ 2).natDegree
          ≤ P_K.natDegree + (pt.N ^ 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 4 + 2 * pt.N.natDegree := by rw [P_K_natDegree]; exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
        _ ≤ 2 * d := by omega
    have hP2N4_deg : (P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d := by
      calc (P_K ^ 2 * pt.N ^ 4).natDegree
          ≤ (P_K ^ 2).natDegree + (pt.N ^ 4).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 * P_K.natDegree + 4 * pt.N.natDegree :=
            Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
        _ ≤ 4 * d := by rw [P_K_natDegree]; omega
    refine ⟨by simp only [↓reduceIte]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h.hN_inS) h.hV_inS) h.hD_inS
    · exact polyInS_sub (polyInS_pow h.hD_inS 4)
        (polyInS_mul (polyInS_pow P_K_inS 2) (polyInS_pow h.hN_inS 4))
    · exact polyInS_add
        (polyInS_mul
          (polyInS_sub (polyInS_pow h.hV_inS 2)
            (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2xS) P_K_inS)
              (polyInS_pow h.hN_inS 2)) (polyInS_pow h.hD_inS 2)))
          (polyInS_add (polyInS_pow h.hD_inS 4)
            (polyInS_mul (polyInS_pow P_K_inS 2) (polyInS_pow h.hN_inS 4))))
        (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h4S) (polyInS_pow P_K_inS 2))
          (polyInS_pow h.hN_inS 4)) (polyInS_pow h.hD_inS 4))
    · simp [h.hN0]
    · simp [h.hD0, h.hN0]
    · simp [P_K_eval_zero, h.hV0, h.hN0, h.hD0]
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨2 * d, by omega⟩, ?_, ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
          (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
      · calc (C 2 * pt.N * pt.V * pt.D).natDegree
            ≤ (C 2 * pt.N * pt.V).natDegree + pt.D.natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((C 2 * pt.N).natDegree + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ ≤ (((C (2 : K)).natDegree + pt.N.natDegree) + pt.V.natDegree) + pt.D.natDegree :=
              Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
          _ ≤ 4 * d - 2 := by rw [Polynomial.natDegree_C]; omega
      · have hV2_deg : (pt.V ^ 2).natDegree ≤ 4 * d :=
          le_trans Polynomial.natDegree_pow_le (by omega)
        have hPND_deg : (C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2 by ring]
          calc (C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2).natDegree
              ≤ (C (2 * x1K) * (P_K * pt.N ^ 2)).natDegree + (pt.D ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((C (2 * x1K)).natDegree + (P_K * pt.N ^ 2).natDegree) + (pt.D ^ 2).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 2 * d) + 2 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left hPN2_deg _) Polynomial.natDegree_pow_le
            _ ≤ 4 * d := by omega
        have hsum4_deg : (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
        have h4PND_deg : (C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4).natDegree ≤ 8 * d := by
          rw [show C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 =
            C 4 * (P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4 by ring]
          calc (C 4 * (P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4).natDegree
              ≤ (C 4 * (P_K ^ 2 * pt.N ^ 4)).natDegree + (pt.D ^ 4).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((C (4 : K)).natDegree + (P_K ^ 2 * pt.N ^ 4).natDegree) + (pt.D ^ 4).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (0 + 4 * d) + 4 * pt.D.natDegree := by
                rw [Polynomial.natDegree_C]
                exact Nat.add_le_add (Nat.add_le_add_left hP2N4_deg _) Polynomial.natDegree_pow_le
            _ ≤ 8 * d := by omega
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by
            have := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hV2_deg hPND_deg); omega))
          (by omega))
    · simp only [↓reduceIte]
      have he4 : eps ^ 4 = 1 := by calc eps ^ 4 = (eps ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h.heps, one_pow]
      have he2 : eps ^ 2 = 1 := h.heps
      have hP2N4_rev : revDeg (4 * d) (P_K ^ 2 * pt.N ^ 4) = P_K ^ 2 * pt.N ^ 4 := by
        rw [show 4 * d = 2 * 4 + 4 * (d - 2) by omega]
        rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (by rw [P_K_natDegree]))
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hNd))]
        rw [revDeg_pow (le_of_eq P_K_natDegree) 2, revDeg_P_K, revDeg_pow hNd 4, hrevN, mul_pow,
          ← map_pow, show (-eps) ^ 4 = eps ^ 4 by ring, he4, map_one, one_mul]
      have hD4_rev : revDeg (4 * d) (pt.D ^ 4) = pt.D ^ 4 := by
        rw [revDeg_pow hDd 4, hrevD, mul_pow, ← map_pow, he4, map_one, one_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [revDeg_sub, hD4_rev, hP2N4_rev, map_one, one_mul]
      · rw [show 4 * d - 2 = ((d - 2) + 2 * d) + d by omega, mul_assoc (C 2), mul_assoc (C 2),
          revDeg_C_mul]
        have hNV_deg : (pt.N * pt.V).natDegree ≤ (d - 2) + 2 * d :=
          le_trans Polynomial.natDegree_mul_le (by omega)
        rw [revDeg_mul hNV_deg hDd, revDeg_mul hNd hVd, hrevN, hrevV, hrevD]
        calc C 2 * (C (-eps) * pt.N * pt.V * (C eps * pt.D))
            = -(C (eps ^ 2) * (C 2 * (pt.N * pt.V * pt.D))) := by rw [map_neg, map_pow]; ring
          _ = C (-1) * (C 2 * (pt.N * pt.V * pt.D)) := by rw [he2, map_neg, map_one]; ring
      · have hV2_rev : revDeg (4 * d) (pt.V ^ 2) = pt.V ^ 2 := by
          rw [show 4 * d = 2 * (2 * d) by omega, revDeg_pow hVd 2, hrevV]
        have hPN2_rev : revDeg (2 * d) (P_K * pt.N ^ 2) = P_K * pt.N ^ 2 := by
          rw [show 2 * d = 4 + 2 * (d - 2) by omega]
          rw [revDeg_mul (le_of_eq P_K_natDegree)
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hNd))]
          rw [revDeg_P_K, revDeg_pow hNd 2, hrevN, mul_pow, ← map_pow, neg_sq, he2, map_one, one_mul]
        have hPND_rev : revDeg (4 * d) (C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2) =
            C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 := by
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * ((P_K * pt.N ^ 2) * pt.D ^ 2) by ring, revDeg_C_mul]
          rw [show 4 * d = 2 * d + 2 * d by omega,
            revDeg_mul hPN2_deg (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hDd)),
            hPN2_rev, revDeg_pow hDd 2, hrevD, mul_pow, ← map_pow, he2, map_one, one_mul]
        have h4PND_rev : revDeg (8 * d) (C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4) =
            C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 := by
          rw [show C 4 * P_K ^ 2 * pt.N ^ 4 * pt.D ^ 4 =
            C 4 * ((P_K ^ 2 * pt.N ^ 4) * pt.D ^ 4) by ring, revDeg_C_mul]
          rw [show 8 * d = 4 * d + 4 * d by omega,
            revDeg_mul hP2N4_deg (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 4 hDd)),
            hP2N4_rev, hD4_rev]
        have hL_deg : (pt.V ^ 2 - C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2).natDegree ≤ 4 * d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) ?_)
          rw [show C (2 * x1K) * P_K * pt.N ^ 2 * pt.D ^ 2 =
            C (2 * x1K) * (P_K * pt.N ^ 2) * pt.D ^ 2 by ring]
          have h1 := Polynomial.natDegree_mul_le (p := C (2 * x1K) * (P_K * pt.N ^ 2)) (q := pt.D ^ 2)
          have h2 := Polynomial.natDegree_mul_le (p := C (2 * x1K)) (q := P_K * pt.N ^ 2)
          have h3 := Polynomial.natDegree_pow_le (p := pt.D) (n := 2)
          rw [Polynomial.natDegree_C] at h2; omega
        have hR_deg : (pt.D ^ 4 + P_K ^ 2 * pt.N ^ 4).natDegree ≤ 4 * d :=
          le_trans (Polynomial.natDegree_add_le _ _) (max_le
            (le_trans Polynomial.natDegree_pow_le (by omega)) hP2N4_deg)
        rw [show 2 * (4 * d) = 8 * d by omega, revDeg_add, h4PND_rev,
          show 8 * d = 4 * d + 4 * d by omega, revDeg_mul hL_deg hR_deg, revDeg_sub, revDeg_add,
          hV2_rev, hPND_rev, hD4_rev, hP2N4_rev]
    · simp only [↓reduceIte]
      set t1 := PowerSeries.rescale γ T_ps
      set v1 := PowerSeries.rescale γ V_ps
      set aN := Polynomial.aeval T_ps pt.N
      set aD := Polynomial.aeval T_ps pt.D
      set aV := Polynomial.aeval T_ps pt.V
      have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      have hC4 : algebraMap K (PowerSeries K) (4 : K) = (4 : PowerSeries K) := by rw [map_ofNat]
      have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
      constructor
      · simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, hC2, aeval_T_ps_P_K]
        calc V_ps * (2 * aN * aV * aD)
            = 2 * (V_ps * aN) * aV * aD := by ring
          _ = (t1 * v1 + t1 * v1) * aD ^ 4 := by rw [hevalN, hevalV]; ring
          _ = (PowerSeries.rescale (2 * γ) T_ps * (1 - t1 ^ 2 * t1 ^ 2)) * aD ^ 4 := by rw [hadd.1]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (t1 * aD) ^ 4) := by ring
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (V_ps * aN) ^ 4) := by rw [← hevalN]
          _ = PowerSeries.rescale (2 * γ) T_ps * (aD ^ 4 - (V_ps ^ 2) ^ 2 * aN ^ 4) := by ring
      · simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC4, algebraMap_K_ps, aeval_T_ps_P_K]
        rw [← map_mul PowerSeries.C (2 : K) x1K]
        calc (aV ^ 2 - PowerSeries.C (2 * x1K) * V_ps ^ 2 * aN ^ 2 * aD ^ 2) *
                (aD ^ 4 + (V_ps ^ 2) ^ 2 * aN ^ 4) +
              4 * (V_ps ^ 2) ^ 2 * aN ^ 4 * aD ^ 4
            = (aV ^ 2 - PowerSeries.C (2 * x1K) * (V_ps * aN) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (V_ps * aN) ^ 4) + 4 * (V_ps * aN) ^ 4 * aD ^ 4 := by ring
          _ = ((v1 * aD ^ 2) ^ 2 - PowerSeries.C (2 * x1K) * (t1 * aD) ^ 2 * aD ^ 2) *
                (aD ^ 4 + (t1 * aD) ^ 4) + 4 * (t1 * aD) ^ 4 * aD ^ 4 := by rw [hevalV, hevalN]
          _ = ((v1 * v1 - PowerSeries.C (2 * x1K) * t1 * t1) * (1 + t1 ^ 2 * t1 ^ 2) +
                PowerSeries.C 2 * t1 * t1 * (t1 ^ 2 + t1 ^ 2)) * aD ^ 8 := by rw [h2ps]; ring
          _ = (PowerSeries.rescale (2 * γ) V_ps * (1 - t1 ^ 2 * t1 ^ 2) ^ 2) * aD ^ 8 := by
                rw [hadd.2]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (t1 * aD) ^ 4) ^ 2 := by ring
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (V_ps * aN) ^ 4) ^ 2 := by rw [← hevalN]
          _ = PowerSeries.rescale (2 * γ) V_ps * (aD ^ 4 - (V_ps ^ 2) ^ 2 * aN ^ 4) ^ 2 := by ring

/-- Mixed addition of an odd `JPoint` and an even `JPoint` (unreduced). -/
noncomputable def addMixed (p1 p2 : JPoint) : JPoint :=
  ⟨false,
    p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D,
    p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2,
    (p1.V * p2.V - C (2 * x1K) * p1.N * p2.N * p1.D * p2.D) *
      (p1.D ^ 2 * p2.D ^ 2 + P_K * p1.N ^ 2 * p2.N ^ 2) +
    C 2 * p1.N * p2.N * p1.D * p2.D * (p1.N ^ 2 * p2.D ^ 2 + P_K * p2.N ^ 2 * p1.D ^ 2)⟩

@[category API, AMS 11]
lemma addMixed_props {γ1 γ2 : K} {d1 d2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint}
    (h1 : ValidJPoint γ1 d1 eps1 p1) (h2 : ValidJPoint γ2 d2 eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true) :
    let q := addMixed p1 p2
    let M := 2 * (d1 + d2)
    let Ndiff := p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D
    (∀ i, q.N.coeff i ∈ S) ∧ (∀ i, q.D.coeff i ∈ S) ∧ (∀ i, q.V.coeff i ∈ S) ∧
    q.N.eval 0 = 0 ∧ q.D.eval 0 = 1 ∧ q.V.eval 0 = 1 ∧
    q.N.natDegree ≤ M ∧ q.D.natDegree ≤ M ∧
    revDeg M q.N = Ndiff ∧
    revDeg M q.N * q.N = revDeg M q.D * q.D ∧
    Polynomial.aeval T_ps q.N = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps q.D ∧
    V_ps * Polynomial.aeval T_ps q.V =
      PowerSeries.rescale (γ1 + γ2) V_ps * (Polynomial.aeval T_ps q.D) ^ 2 ∧
    Polynomial.aeval T_ps Ndiff = PowerSeries.rescale (γ1 - γ2) T_ps * Polynomial.aeval T_ps q.D := by
  intro q M Ndiff
  have hdeg1 := h1.hdeg; have hrev1 := h1.hrev; have heval1 := h1.heval
  simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hdeg1 hrev1 heval1
  obtain ⟨hd1, hN1d, hD1d, hV1d⟩ := hdeg1
  obtain ⟨hrevN1, hrevD1, hrevV1⟩ := hrev1
  obtain ⟨hevalN1, hevalV1⟩ := heval1
  have hD1d' : p1.D.natDegree ≤ d1 := by omega
  have hdeg2 := h2.hdeg; have hrev2 := h2.hrev; have heval2 := h2.heval
  simp only [ht2, ↓reduceIte] at hdeg2 hrev2 heval2
  obtain ⟨hd2, _, hD2d, hN2d, hV2d⟩ := hdeg2
  obtain ⟨hrevD2, hrevN2, hrevV2⟩ := hrev2
  obtain ⟨hevalN2, hevalV2⟩ := heval2
  have h2S : (2 : K) ∈ S := by rw [show (2 : K) = 1 + 1 by norm_num]; exact S.add_mem S.one_mem S.one_mem
  have h2xS : (2 * x1K : K) ∈ S := S.mul_mem h2S x1K_mem_S
  have hqN_inS : ∀ i, q.N.coeff i ∈ S :=
    polyInS_add (polyInS_mul (polyInS_mul h1.hN_inS h2.hV_inS) h1.hD_inS)
      (polyInS_mul (polyInS_mul (polyInS_mul P_K_inS h2.hN_inS) h1.hV_inS) h2.hD_inS)
  have hqD_inS : ∀ i, q.D.coeff i ∈ S :=
    polyInS_sub (polyInS_mul (polyInS_pow h1.hD_inS 2) (polyInS_pow h2.hD_inS 2))
      (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h1.hN_inS 2)) (polyInS_pow h2.hN_inS 2))
  have hqV_inS : ∀ i, q.V.coeff i ∈ S :=
    polyInS_add
      (polyInS_mul
        (polyInS_sub (polyInS_mul h1.hV_inS h2.hV_inS)
          (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2xS) h1.hN_inS) h2.hN_inS)
            h1.hD_inS) h2.hD_inS))
        (polyInS_add (polyInS_mul (polyInS_pow h1.hD_inS 2) (polyInS_pow h2.hD_inS 2))
          (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h1.hN_inS 2)) (polyInS_pow h2.hN_inS 2))))
      (polyInS_mul
        (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_mul (polyInS_C h2S) h1.hN_inS) h2.hN_inS)
          h1.hD_inS) h2.hD_inS)
        (polyInS_add (polyInS_mul (polyInS_pow h1.hN_inS 2) (polyInS_pow h2.hD_inS 2))
          (polyInS_mul (polyInS_mul P_K_inS (polyInS_pow h2.hN_inS 2)) (polyInS_pow h1.hD_inS 2))))
  -- Degree bounds for terms
  have hT1_deg : (p1.N * p2.V * p1.D).natDegree ≤ M := by
    calc (p1.N * p2.V * p1.D).natDegree
        ≤ (p1.N * p2.V).natDegree + p1.D.natDegree := Polynomial.natDegree_mul_le
      _ ≤ (p1.N.natDegree + p2.V.natDegree) + p1.D.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ M := by omega
  have hT2_deg : (P_K * p2.N * p1.V * p2.D).natDegree ≤ M := by
    calc (P_K * p2.N * p1.V * p2.D).natDegree
        ≤ (P_K * p2.N * p1.V).natDegree + p2.D.natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((P_K * p2.N).natDegree + p1.V.natDegree) + p2.D.natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ ((P_K.natDegree + p2.N.natDegree) + p1.V.natDegree) + p2.D.natDegree :=
          Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
      _ ≤ M := by rw [P_K_natDegree]; omega
  have hD12_deg : (p1.D ^ 2 * p2.D ^ 2).natDegree ≤ M := by
    calc (p1.D ^ 2 * p2.D ^ 2).natDegree
        ≤ (p1.D ^ 2).natDegree + (p2.D ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 * p1.D.natDegree + 2 * p2.D.natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  have hPN12_deg : (P_K * p1.N ^ 2 * p2.N ^ 2).natDegree ≤ M := by
    calc (P_K * p1.N ^ 2 * p2.N ^ 2).natDegree
        ≤ (P_K * p1.N ^ 2).natDegree + (p2.N ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (P_K.natDegree + (p1.N ^ 2).natDegree) + (p2.N ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (4 + 2 * p1.N.natDegree) + 2 * p2.N.natDegree := by
          rw [P_K_natDegree]
          exact Nat.add_le_add (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
            Polynomial.natDegree_pow_le
      _ ≤ M := by omega
  -- `revDeg M` computations
  have hrev_T1 : revDeg M (p1.N * p2.V * p1.D) = p1.N * p2.V * p1.D := by
    rw [show M = (d1 + 2 * d2) + d1 by omega]
    rw [revDeg_mul (le_trans Polynomial.natDegree_mul_le (by omega)) hD1d',
      revDeg_mul hN1d hV2d, hrevN1, hrevV2, hrevD1]
    calc C eps1 * p1.D * p2.V * (C eps1 * p1.N)
        = C (eps1 ^ 2) * (p1.N * p2.V * p1.D) := by rw [map_pow]; ring
      _ = p1.N * p2.V * p1.D := by rw [h1.heps, map_one, one_mul]
  have hrev_T2 : revDeg M (P_K * p2.N * p1.V * p2.D) = -(P_K * p2.N * p1.V * p2.D) := by
    rw [show M = ((4 + (d2 - 2)) + (2 * d1 - 2)) + d2 by omega]
    have hPN2 : (P_K * p2.N).natDegree ≤ 4 + (d2 - 2) :=
      le_trans Polynomial.natDegree_mul_le (by rw [P_K_natDegree]; omega)
    have hPN2V1 : (P_K * p2.N * p1.V).natDegree ≤ (4 + (d2 - 2)) + (2 * d1 - 2) :=
      le_trans Polynomial.natDegree_mul_le (by omega)
    rw [revDeg_mul hPN2V1 hD2d, revDeg_mul hPN2 hV1d, revDeg_mul (le_of_eq P_K_natDegree) hN2d,
      revDeg_P_K, hrevN2, hrevV1, hrevD2]
    calc P_K * (C (-eps2) * p2.N) * p1.V * (C eps2 * p2.D)
        = -(C (eps2 ^ 2) * (P_K * p2.N * p1.V * p2.D)) := by rw [map_neg, map_pow]; ring
      _ = -(P_K * p2.N * p1.V * p2.D) := by rw [h2.heps, map_one, one_mul]
  have hrev_qN : revDeg M q.N = Ndiff := by
    change revDeg M (p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D) = _
    rw [revDeg_add, hrev_T1, hrev_T2]; ring
  have hrev_qD : revDeg M q.D = p1.N ^ 2 * p2.D ^ 2 - P_K * p1.D ^ 2 * p2.N ^ 2 := by
    change revDeg M (p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2) = _
    rw [revDeg_sub]
    have h1r : revDeg M (p1.D ^ 2 * p2.D ^ 2) = p1.N ^ 2 * p2.D ^ 2 := by
      rw [show M = 2 * d1 + 2 * d2 by omega]
      rw [revDeg_mul (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hD1d'))
        (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hD2d)),
        revDeg_pow hD1d' 2, revDeg_pow hD2d 2, hrevD1, hrevD2, mul_pow, mul_pow, ← map_pow,
        ← map_pow, h1.heps, h2.heps, map_one]
      ring
    have h2r : revDeg M (P_K * p1.N ^ 2 * p2.N ^ 2) = P_K * p1.D ^ 2 * p2.N ^ 2 := by
      rw [show M = (4 + 2 * d1) + 2 * (d2 - 2) by omega]
      have hPN1 : (P_K * p1.N ^ 2).natDegree ≤ 4 + 2 * d1 :=
        le_trans Polynomial.natDegree_mul_le (by
          rw [P_K_natDegree]; exact Nat.add_le_add_left
            (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN1d)) _)
      rw [revDeg_mul hPN1 (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN2d)),
        revDeg_mul (le_of_eq P_K_natDegree)
          (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 2 hN1d)),
        revDeg_P_K, revDeg_pow hN1d 2, revDeg_pow hN2d 2, hrevN1, hrevN2, mul_pow, mul_pow,
        ← map_pow, ← map_pow, neg_sq, h1.heps, h2.heps, map_one]
      ring
    rw [h1r, h2r]
  -- Curve equations for p1 and p2 yield `revDeg M q.N * q.N = revDeg M q.D * q.D` in 2 lines!
  have hcurve1 := poly_curve_of_odd_aeval hevalN1 hevalV1
  have hcurve2 := poly_curve_of_even_aeval hevalN2 hevalV2
  have hpal : revDeg M q.N * q.N = revDeg M q.D * q.D := by
    rw [hrev_qN, hrev_qD]
    change (p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D) *
        (p1.N * p2.V * p1.D + P_K * p2.N * p1.V * p2.D) =
      (p1.N ^ 2 * p2.D ^ 2 - P_K * p1.D ^ 2 * p2.N ^ 2) *
        (p1.D ^ 2 * p2.D ^ 2 - P_K * p1.N ^ 2 * p2.N ^ 2)
    linear_combination p1.N ^ 2 * p1.D ^ 2 * hcurve2 - P_K * p2.N ^ 2 * p2.D ^ 2 * hcurve1
  -- PowerSeries evaluations via `jacobi_add_law`
  have hadd_pos := jacobi_add_law γ1 γ2
  have hadd_neg := jacobi_add_law γ1 (-γ2)
  have hresT2_neg : PowerSeries.rescale (-γ2) T_ps = -PowerSeries.rescale γ2 T_ps := by
    rw [show -γ2 = γ2 * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.1, map_neg]
  have hresV2_neg : PowerSeries.rescale (-γ2) V_ps = PowerSeries.rescale γ2 V_ps := by
    rw [show -γ2 = γ2 * (-1) by ring, ← ps_rescale_mul, T_ps_neg_rescale.2]
  set t1 := PowerSeries.rescale γ1 T_ps
  set v1 := PowerSeries.rescale γ1 V_ps
  set t2 := PowerSeries.rescale γ2 T_ps
  set v2 := PowerSeries.rescale γ2 V_ps
  set aN1 := Polynomial.aeval T_ps p1.N
  set aD1 := Polynomial.aeval T_ps p1.D
  set aV1 := Polynomial.aeval T_ps p1.V
  set aN2 := Polynomial.aeval T_ps p2.N
  set aD2 := Polynomial.aeval T_ps p2.D
  set aV2 := Polynomial.aeval T_ps p2.V
  have hC2 : algebraMap K (PowerSeries K) (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
  have hC2x : algebraMap K (PowerSeries K) (2 * x1K) = PowerSeries.C (2 * x1K) := rfl
  have h2ps : PowerSeries.C (2 : K) = (2 : PowerSeries K) := by rw [map_ofNat]
  have haeval_qN : Polynomial.aeval T_ps q.N =
      PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps q.D := by
    simp only [q, addMixed, map_add, map_sub, map_mul, map_pow, aeval_T_ps_P_K]
    calc aN1 * aV2 * aD1 + V_ps ^ 2 * aN2 * aV1 * aD2
        = aN1 * aV2 * aD1 + (V_ps * aN2) * (V_ps * aV1) * aD2 := by ring
      _ = (t1 * aD1) * (v2 * aD2 ^ 2) * aD1 + (t2 * aD2) * (v1 * aD1 ^ 2) * aD2 := by
            rw [hevalN1, hevalV2, hevalN2, hevalV1]
      _ = (t1 * v2 + t2 * v1) * (aD1 ^ 2 * aD2 ^ 2) := by ring
      _ = (PowerSeries.rescale (γ1 + γ2) T_ps * (1 - t1 ^ 2 * t2 ^ 2)) * (aD1 ^ 2 * aD2 ^ 2) := by
            rw [hadd_pos.1]
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) := by ring
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) := by ring
  have haeval_qV : V_ps * Polynomial.aeval T_ps q.V =
      PowerSeries.rescale (γ1 + γ2) V_ps * (Polynomial.aeval T_ps q.D) ^ 2 := by
    simp only [q, addMixed, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, hC2, algebraMap_K_ps,
      aeval_T_ps_P_K]
    rw [show (2 : PowerSeries K) * PowerSeries.C x1K = PowerSeries.C (2 * x1K) by rw [map_mul, map_ofNat]]
    calc V_ps * ((aV1 * aV2 - PowerSeries.C (2 * x1K) * aN1 * aN2 * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) +
          2 * aN1 * aN2 * aD1 * aD2 * (aN1 ^ 2 * aD2 ^ 2 + V_ps ^ 2 * aN2 ^ 2 * aD1 ^ 2))
        = ((V_ps * aV1) * aV2 - PowerSeries.C (2 * x1K) * aN1 * (V_ps * aN2) * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + aN1 ^ 2 * (V_ps * aN2) ^ 2) +
          2 * aN1 * (V_ps * aN2) * aD1 * aD2 *
            (aN1 ^ 2 * aD2 ^ 2 + (V_ps * aN2) ^ 2 * aD1 ^ 2) := by ring
      _ = ((v1 * aD1 ^ 2) * (v2 * aD2 ^ 2) -
            PowerSeries.C (2 * x1K) * (t1 * aD1) * (t2 * aD2) * aD1 * aD2) *
            (aD1 ^ 2 * aD2 ^ 2 + (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) +
          2 * (t1 * aD1) * (t2 * aD2) * aD1 * aD2 *
            ((t1 * aD1) ^ 2 * aD2 ^ 2 + (t2 * aD2) ^ 2 * aD1 ^ 2) := by
            rw [hevalV1, hevalV2, hevalN1, hevalN2]
      _ = ((v1 * v2 - PowerSeries.C (2 * x1K) * t1 * t2) * (1 + t1 ^ 2 * t2 ^ 2) +
            PowerSeries.C 2 * t1 * t2 * (t1 ^ 2 + t2 ^ 2)) * (aD1 ^ 4 * aD2 ^ 4) := by
            rw [h2ps]; ring
      _ = (PowerSeries.rescale (γ1 + γ2) V_ps * (1 - t1 ^ 2 * t2 ^ 2) ^ 2) * (aD1 ^ 4 * aD2 ^ 4) := by
            rw [hadd_pos.2]
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) ^ 2 := by ring
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) ^ 2 := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + γ2) V_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) ^ 2 := by ring
  have haeval_Ndiff : Polynomial.aeval T_ps Ndiff =
      PowerSeries.rescale (γ1 - γ2) T_ps * Polynomial.aeval T_ps q.D := by
    simp only [Ndiff, q, addMixed, map_sub, map_mul, map_pow, aeval_T_ps_P_K]
    rw [show γ1 - γ2 = γ1 + -γ2 from sub_eq_add_neg γ1 γ2]
    calc aN1 * aV2 * aD1 - V_ps ^ 2 * aN2 * aV1 * aD2
        = aN1 * aV2 * aD1 - (V_ps * aN2) * (V_ps * aV1) * aD2 := by ring
      _ = (t1 * aD1) * (v2 * aD2 ^ 2) * aD1 - (t2 * aD2) * (v1 * aD1 ^ 2) * aD2 := by
            rw [hevalN1, hevalV2, hevalN2, hevalV1]
      _ = (t1 * PowerSeries.rescale (-γ2) V_ps + PowerSeries.rescale (-γ2) T_ps * v1) *
            (aD1 ^ 2 * aD2 ^ 2) := by rw [hresV2_neg, hresT2_neg]; ring
      _ = (PowerSeries.rescale (γ1 + -γ2) T_ps *
            (1 - t1 ^ 2 * PowerSeries.rescale (-γ2) T_ps ^ 2)) * (aD1 ^ 2 * aD2 ^ 2) := by
            rw [hadd_neg.1]
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - (t1 * aD1) ^ 2 * (t2 * aD2) ^ 2) := by
            rw [hresT2_neg, neg_sq]; ring
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - aN1 ^ 2 * (V_ps * aN2) ^ 2) := by rw [← hevalN1, ← hevalN2]
      _ = PowerSeries.rescale (γ1 + -γ2) T_ps *
            (aD1 ^ 2 * aD2 ^ 2 - V_ps ^ 2 * aN1 ^ 2 * aN2 ^ 2) := by ring
  refine ⟨hqN_inS, hqD_inS, hqV_inS, ?_, ?_, ?_,
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hT1_deg hT2_deg),
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hD12_deg hPN12_deg),
    hrev_qN, hpal, haeval_qN, haeval_qV, haeval_Ndiff⟩
  · simp [q, addMixed, h1.hN0, h2.hN0]
  · simp [q, addMixed, h1.hD0, h2.hD0, h1.hN0]
  · simp [q, addMixed, h1.hV0, h2.hV0, h1.hN0, h1.hD0, h2.hD0]

/-- Exact odd-point step `addDiff1`: when `|k1 - k2| = 1`, `addMixed` is ALREADY reduced! -/
@[category API, AMS 11]
lemma valid_addDiff1 {k1 k2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint} {δ : K}
    (h1 : ValidJPoint (k1 : K) (k1 ^ 2) eps1 p1)
    (h2 : ValidJPoint (k2 : K) (k2 ^ 2) eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true)
    (hδ : δ ^ 2 = 1) (hdiff : (k1 : K) - (k2 : K) = δ)
    (hsum_pos : 1 ≤ k1 + k2) (hdeg_id : 2 * (k1 ^ 2 + k2 ^ 2) = (k1 + k2) ^ 2 + 1) :
    ValidJPoint ((k1 + k2 : ℕ) : K) ((k1 + k2) ^ 2) δ (addMixed p1 p2) := by
  have hp := addMixed_props h1 h2 ht1 ht2
  obtain ⟨hNinS, hDinS, hVinS, hN0, hD0, hV0, hNdegM, hDdegM, hrevN_M, _, hevalN, hevalV, hevalDiff⟩ := hp
  set q := addMixed p1 p2
  set k := k1 + k2
  have hk_cast : ((k : ℕ) : K) = (k1 : K) + (k2 : K) := Nat.cast_add k1 k2
  rw [hk_cast]
  have hres_δ : PowerSeries.rescale δ T_ps = PowerSeries.C δ * T_ps := by
    have hcases : δ = 1 ∨ δ = -1 := sq_eq_one_iff.mp hδ
    rcases hcases with rfl | rfl
    · simp [PowerSeries.rescale_one]
    · simp [T_ps_neg_rescale.1]
  have hNdiff_eq : p1.N * p2.V * p1.D - P_K * p2.N * p1.V * p2.D = C δ * X * q.D := by
    apply aeval_T_ps_injective
    rw [hevalDiff, hdiff, hres_δ]
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  rw [hdeg_id] at hNdegM hDdegM hrevN_M
  rw [hNdiff_eq, show C δ * X * q.D = X * (C δ * q.D) by ring] at hrevN_M
  obtain ⟨hNdeg, hrevN⟩ := revDeg_succ_eq_X_mul hNdegM hrevN_M
  have hDdeg : q.D.natDegree ≤ k ^ 2 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = k ^ 2
    · subst hn1
      have hc := congr_arg (fun p : K[X] => p.coeff (k ^ 2)) hrevN
      rw [revDeg_coeff, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_C_mul] at hc
      rw [Polynomial.coeff_zero_eq_eval_zero, hN0] at hc
      have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hδ; exact zero_ne_one hδ
      exact (mul_eq_zero.mp hc.symm).resolve_left hδ_ne
    · by_cases hn2 : n = k ^ 2 + 1
      · -- Wait: `hDdegM : q.D.natDegree ≤ k^2 + 1`, check `coeff (k^2 + 1)` from `revDeg_Ndiff`?
        -- Actually `D.natDegree ≤ k^2` because `revDeg (k^2) q.N = C δ * q.D` has `natDegree ≤ k^2`!
        have hDle : q.D.natDegree ≤ k ^ 2 := by
          have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hδ; exact zero_ne_one hδ
          have h1 := revDeg_natDegree_le (k ^ 2) q.N
          rw [hrevN, Polynomial.natDegree_C_mul hδ_ne] at h1
          exact h1
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hDdeg' : q.D.natDegree ≤ k ^ 2 := by omega
  have hrevD : revDeg (k ^ 2) q.D = C δ * q.N := by
    have h := congr_arg (revDeg (k ^ 2)) hrevN
    rw [revDeg_revDeg hNdeg, revDeg_C_mul] at h
    calc revDeg (k ^ 2) q.D = C (δ ^ 2) * revDeg (k ^ 2) q.D := by rw [hδ, map_one, one_mul]
      _ = C δ * (C δ * revDeg (k ^ 2) q.D) := by rw [map_pow, pow_two]; ring
      _ = C δ * q.N := by rw [← h]
  -- Now get `q.V.natDegree ≤ 2 * k^2 - 2` and `revDeg (2*k^2 - 2) q.V = q.V` via `revDeg_wronskian`!
  have hW_eq : Polynomial.derivative q.N * q.D - q.N * Polynomial.derivative q.D =
      C ((k1 : K) + (k2 : K)) * q.V := poly_wronskian_of_odd_aeval hevalN hevalV
  have hk_ne : ((k1 : K) + (k2 : K)) ≠ 0 := by
    rw [← hk_cast, Nat.cast_ne_zero]; omega
  have hk2_pos : 1 ≤ k ^ 2 := by nlinarith
  obtain ⟨hW_deg, hW_rev⟩ := revDeg_wronskian hk2_pos hδ hNdeg hDdeg' hrevN
  rw [hW_eq, Polynomial.natDegree_C_mul hk_ne] at hW_deg
  rw [hW_eq, revDeg_C_mul] at hW_rev
  have hV_rev : revDeg (2 * k ^ 2 - 2) q.V = q.V :=
    mul_left_cancel₀ (by rwa [Ne, Polynomial.C_eq_zero]) hW_rev
  refine ⟨hδ, hNinS, hDinS, hVinS, hN0, hD0, hV0, ?_, ?_, ?_⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hk2_pos, hNdeg, hDdeg, hW_deg⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrevN, hrevD, hV_rev⟩
  · simp only [q, addMixed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hevalN, hevalV⟩

/-- Every positive integer `k ≥ 1` has a valid `JPoint` of degree `k^2` and parity `k % 2 == 0`. -/
@[category API, AMS 11]
lemma exists_validJPoint_nat : ∀ k : ℕ, 1 ≤ k →
    ∃ (eps : K) (pt : JPoint), pt.typ = (k % 2 == 0) ∧ ValidJPoint (k : K) (k ^ 2) eps pt := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, pt1, rfl, by simpa using valid_pt1⟩
    · by_cases heven : k % 2 = 0
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        obtain ⟨eps, pt, htyp, hval⟩ := ih m hmk hm1
        have hk2m : k = 2 * m := by omega
        refine ⟨if pt.typ then 1 else -1, dblJPoint pt, ?_, ?_⟩
        · simp [dblJPoint, heven]; cases pt.typ <;> rfl
        · have h1 : (k : K) = 2 * (m : K) := by rw [hk2m]; push_cast; ring
          have h2 : k ^ 2 = 4 * m ^ 2 := by rw [hk2m]; ring
          rw [h1, h2]
          exact valid_dblJPoint hval
      · set m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        have hm1k : m + 1 < k := by omega
        obtain ⟨eps1, pt_m, htyp1, hval1⟩ := ih m hmk hm1
        obtain ⟨eps2, pt_m1, htyp2, hval2⟩ := ih (m + 1) hm1k (by omega)
        have hk2m1 : k = m + (m + 1) := by omega
        by_cases hm_even : m % 2 = 0
        · -- `m` even (`typ = true`), `m + 1` odd (`typ = false`)
          have ht_m : pt_m.typ = true := by rw [htyp1]; simp [hm_even]
          have ht_m1 : pt_m1.typ = false := by
            rw [htyp2]; simp only [beq_eq_false_iff_ne]; omega
          refine ⟨1, addMixed pt_m1 pt_m, ?_, ?_⟩
          · simp [addMixed, heven]
          · have hk_eq : k = (m + 1) + m := by omega
            rw [hk_eq]
            exact valid_addDiff1 hval2 hval1 ht_m1 ht_m (by ring) (by push_cast; ring) (by omega) (by ring)
        · -- `m` odd (`typ = false`), `m + 1` even (`typ = true`)
          have ht_m : pt_m.typ = false := by
            rw [htyp1]; simp only [beq_eq_false_iff_ne]; exact hm_even
          have ht_m1 : pt_m1.typ = true := by
            have hev : (m + 1) % 2 = 0 := by omega
            rw [htyp2]; simp [hev]
          refine ⟨-1, addMixed pt_m pt_m1, ?_, ?_⟩
          · simp [addMixed, heven]
          · rw [hk2m1]
            exact valid_addDiff1 hval1 hval2 ht_m ht_m1 (by ring) (by push_cast; ring) (by omega) (by ring)

/-- Compose a `JPoint` with `[s]` (`γ ↦ γ * s`, `d ↦ 7 * d`). -/
noncomputable def composeWithS (d : ℕ) (pt : JPoint) : JPoint :=
  if pt.typ then
    ⟨true,
      homEval pt.N N_s D_s (d - 2) * V_s,
      homEval pt.D N_s D_s d,
      homEval pt.V N_s D_s (2 * d)⟩
  else
    ⟨false,
      homEval pt.N N_s D_s d,
      homEval pt.D N_s D_s d,
      homEval pt.V N_s D_s (2 * d - 2) * V_s⟩

@[category API, AMS 11]
lemma valid_composeWithS {γ : K} {d : ℕ} {eps : K} {pt : JPoint} (h : ValidJPoint γ d eps pt) :
    ValidJPoint (γ * Quad7.s) (7 * d) (if pt.typ then eps else (-1 : K) ^ d * eps)
      (composeWithS d pt) := by
  have hrevNs : revDeg 7 N_s = C (-1 : K) * D_s := revDeg_N_s
  have hDs7 : D_s.natDegree ≤ 7 := le_trans D_s_natDegree_le (by omega)
  have hresT : PowerSeries.rescale Quad7.s (PowerSeries.rescale γ T_ps) =
      PowerSeries.rescale (γ * Quad7.s) T_ps := by
    rw [ps_rescale_mul, mul_comm]
  have hresV : PowerSeries.rescale Quad7.s (PowerSeries.rescale γ V_ps) =
      PowerSeries.rescale (γ * Quad7.s) V_ps := by
    rw [ps_rescale_mul, mul_comm]
  cases htyp : pt.typ
  · -- Odd `pt`
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, Bool.false_eq_true, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd1, hNd, hDd, hVd⟩ := hdeg
    obtain ⟨hrevN, hrevD, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    have hDd' : pt.D.natDegree ≤ d := by omega
    have hcomp : composeWithS d pt =
        ⟨false, homEval pt.N N_s D_s d, homEval pt.D N_s D_s d,
          homEval pt.V N_s D_s (2 * d - 2) * V_s⟩ := by simp [composeWithS, htyp]
    rw [hcomp]
    have heps' : ((-1 : K) ^ d * eps) ^ 2 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, neg_sq, one_pow, one_pow, one_mul, h.heps]
    have hN0' : (homEval pt.N N_s D_s d).eval 0 = 0 := by
      rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hN0]
    have hD0' : (homEval pt.D N_s D_s d).eval 0 = 1 := by
      rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hD0]
    have hV0' : (homEval pt.V N_s D_s (2 * d - 2) * V_s).eval 0 = 1 := by
      rw [Polynomial.eval_mul, homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hV0, V_s_eval_zero,
        mul_one]
    have hrevN' : revDeg (7 * d) (homEval pt.N N_s D_s d) =
        C ((-1 : K) ^ d * eps) * homEval pt.D N_s D_s d := by
      rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevN,
        homEval_C_mul, ← mul_assoc, ← map_mul]
    have hrevD' : revDeg (7 * d) (homEval pt.D N_s D_s d) =
        C ((-1 : K) ^ d * eps) * homEval pt.N N_s D_s d := by
      rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevD,
        homEval_C_mul, ← mul_assoc, ← map_mul]
    have hNdeg' : (homEval pt.N N_s D_s d).natDegree ≤ 7 * d := by
      rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7
    have hDdeg' : (homEval pt.D N_s D_s d).natDegree ≤ 7 * d - 1 := by
      have hle : (homEval pt.D N_s D_s d).natDegree ≤ 7 * d := by
        rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      by_cases hne : n = 7 * d
      · subst hne
        have hc := congr_arg (fun p : K[X] => p.coeff (7 * d)) hrevN'
        rw [revDeg_coeff, if_pos (le_refl _), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hN0',
          Polynomial.coeff_C_mul] at hc
        have hunit : (-1 : K) ^ d * eps ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero] at heps'; exact zero_ne_one heps'
        exact (mul_eq_zero.mp hc.symm).resolve_left hunit
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hVdeg' : (homEval pt.V N_s D_s (2 * d - 2) * V_s).natDegree ≤ 2 * (7 * d) - 2 := by
      calc (homEval pt.V N_s D_s (2 * d - 2) * V_s).natDegree
          ≤ (homEval pt.V N_s D_s (2 * d - 2)).natDegree + V_s.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (2 * d - 2) * 7 + 12 := Nat.add_le_add (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le
        _ = 2 * (7 * d) - 2 := by omega
    have hrevV' : revDeg (2 * (7 * d) - 2) (homEval pt.V N_s D_s (2 * d - 2) * V_s) =
        homEval pt.V N_s D_s (2 * d - 2) * V_s := by
      rw [show 2 * (7 * d) - 2 = (2 * d - 2) * 7 + 12 by omega]
      rw [revDeg_mul (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le,
        homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hrevV, revDeg_V_s]
      have hpow1 : (-1 : K) ^ (2 * d - 2) = 1 := by
        rw [show 2 * d - 2 = 2 * (d - 1) by omega, pow_mul, neg_sq, one_pow, one_pow]
      rw [hpow1, map_one, one_mul]
    refine ⟨heps', homEval_inS h.hN_inS N_s_inS D_s_inS, homEval_inS h.hD_inS N_s_inS D_s_inS,
      polyInS_mul (homEval_inS h.hV_inS N_s_inS D_s_inS) V_s_inS, hN0', hD0', hV0', ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hNdeg', hDdeg', hVdeg'⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hrevN', hrevD', hrevV'⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [homEval_aeval hNd N_s_aeval.1, homEval_aeval hDd' N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval, hevalN, map_mul, hresT]
        ring
      · rw [map_mul, homEval_aeval hVd N_s_aeval.1, homEval_aeval hDd' N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval]
        calc V_ps * (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
              Polynomial.aeval T_ps D_s ^ (2 * d - 2) * Polynomial.aeval T_ps V_s)
            = (V_ps * Polynomial.aeval T_ps V_s) *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
                Polynomial.aeval T_ps D_s ^ (2 * d - 2) := by ring
          _ = PowerSeries.rescale Quad7.s V_ps * Polynomial.aeval T_ps D_s ^ 2 *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.V) *
                Polynomial.aeval T_ps D_s ^ (2 * d - 2) := by rw [N_s_aeval.2]
          _ = PowerSeries.rescale Quad7.s (V_ps * Polynomial.aeval T_ps pt.V) *
                (Polynomial.aeval T_ps D_s ^ 2 * Polynomial.aeval T_ps D_s ^ (2 * d - 2)) := by
                rw [map_mul]; ring
          _ = PowerSeries.rescale Quad7.s (PowerSeries.rescale γ V_ps * Polynomial.aeval T_ps pt.D ^ 2) *
                Polynomial.aeval T_ps D_s ^ (2 * d) := by
                rw [hevalV, ← pow_add, show 2 + (2 * d - 2) = 2 * d by omega]
          _ = PowerSeries.rescale (γ * Quad7.s) V_ps *
                (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.D) *
                  Polynomial.aeval T_ps D_s ^ d) ^ 2 := by
                rw [map_mul, map_pow, hresV, mul_pow, ← pow_mul, mul_comm d 2]; ring
  · -- Even `pt`
    have hdeg := h.hdeg; have hrev := h.hrev; have heval := h.heval
    simp only [htyp, ↓reduceIte] at hdeg hrev heval
    obtain ⟨hd4, hdEven, hDd, hNd, hVd⟩ := hdeg
    obtain ⟨hrevD, hrevN, hrevV⟩ := hrev
    obtain ⟨hevalN, hevalV⟩ := heval
    obtain ⟨m, hm⟩ := hdEven
    have hcomp : composeWithS d pt =
        ⟨true, homEval pt.N N_s D_s (d - 2) * V_s, homEval pt.D N_s D_s d,
          homEval pt.V N_s D_s (2 * d)⟩ := by simp [composeWithS, htyp]
    rw [hcomp]
    have hpow_d : (-1 : K) ^ d = 1 := by rw [hm, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]
    have hpow_d2 : (-1 : K) ^ (d - 2) = 1 := by
      rw [show d - 2 = 2 * (m - 1) by omega, pow_mul, neg_sq, one_pow, one_pow]
    have hpow_2d : (-1 : K) ^ (2 * d) = 1 := by rw [pow_mul, neg_sq, one_pow, one_pow]
    refine ⟨h.heps,
      polyInS_mul (homEval_inS h.hN_inS N_s_inS D_s_inS) V_s_inS,
      homEval_inS h.hD_inS N_s_inS D_s_inS,
      homEval_inS h.hV_inS N_s_inS D_s_inS,
      by rw [Polynomial.eval_mul, homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hN0, zero_mul],
      by rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hD0],
      by rw [homEval_eval_zero N_s_eval_zero D_s_eval_zero, h.hV0],
      ?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      refine ⟨by omega, ⟨7 * m, by omega⟩,
        by rw [mul_comm 7 d]; exact homEval_natDegree_le N_s_natDegree_le hDs7,
        ?_,
        by rw [show 2 * (7 * d) = (2 * d) * 7 by omega]; exact homEval_natDegree_le N_s_natDegree_le hDs7⟩
      calc (homEval pt.N N_s D_s (d - 2) * V_s).natDegree
          ≤ (homEval pt.N N_s D_s (d - 2)).natDegree + V_s.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 2) * 7 + 12 := Nat.add_le_add (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le
        _ = 7 * d - 2 := by omega
    · simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_comm 7 d, homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_d, map_one,
          one_mul, hrevD, homEval_C_mul]
      · rw [show 7 * d - 2 = (d - 2) * 7 + 12 by omega,
          revDeg_mul (homEval_natDegree_le N_s_natDegree_le hDs7) V_s_natDegree_le,
          homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_d2, map_one, one_mul,
          hrevN, homEval_C_mul, revDeg_V_s, mul_assoc]
      · rw [show 2 * (7 * d) = (2 * d) * 7 by omega,
          homEval_revDeg (by ring) N_s_natDegree_le hDs7 hrevNs, hpow_2d, map_one, one_mul, hrevV]
    · simp only [↓reduceIte]
      constructor
      · rw [map_mul, homEval_aeval hNd N_s_aeval.1, homEval_aeval hDd N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval]
        calc V_ps * (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.N) *
              Polynomial.aeval T_ps D_s ^ (d - 2) * Polynomial.aeval T_ps V_s)
            = (V_ps * Polynomial.aeval T_ps V_s) *
                PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.N) *
                Polynomial.aeval T_ps D_s ^ (d - 2) := by ring
          _ = PowerSeries.rescale Quad7.s (V_ps * Polynomial.aeval T_ps pt.N) *
                (Polynomial.aeval T_ps D_s ^ 2 * Polynomial.aeval T_ps D_s ^ (d - 2)) := by
                rw [N_s_aeval.2, map_mul]; ring
          _ = PowerSeries.rescale Quad7.s (PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps pt.D) *
                Polynomial.aeval T_ps D_s ^ d := by
                rw [hevalN, ← pow_add, show 2 + (d - 2) = d by omega]
          _ = PowerSeries.rescale (γ * Quad7.s) T_ps *
                (PowerSeries.rescale Quad7.s (Polynomial.aeval T_ps pt.D) *
                  Polynomial.aeval T_ps D_s ^ d) := by rw [map_mul, hresT]; ring
      · rw [homEval_aeval hVd N_s_aeval.1, homEval_aeval hDd N_s_aeval.1,
          ← ps_rescale_aeval, ← ps_rescale_aeval, hevalV, map_mul, map_pow, hresV]
        rw [mul_pow, ← pow_mul, mul_comm d 2]; ring

/- ### 3.6 Reduction to Coprime Palindromic `(N, D)` in `S[X]` and Degree Product Bound -/

/-- A reduced endomorphism `(N, D)` for `γ ∈ S` on the Jacobi quartic `C_1`. -/
structure ReducedEndo (γ : K) where
  N : K[X]
  D : K[X]
  hcop : IsCoprime N D
  hN_inS : ∀ i, N.coeff i ∈ S
  hD_inS : ∀ i, D.coeff i ∈ S
  hN0 : N.eval 0 = 0
  hD0 : D.eval 0 = 1
  hN1 : N.coeff 1 = γ
  hdeg_lt : D.natDegree < N.natDegree
  hlc_sq : N.leadingCoeff ^ 2 = 1
  haeval : Polynomial.aeval T_ps N = PowerSeries.rescale γ T_ps * Polynomial.aeval T_ps D
  hdiff : (Polynomial.derivative N * D - N * Polynomial.derivative D) ^ 2 * P_K =
    C (γ ^ 2) * (D ^ 4 - C (2 * x1K) * N ^ 2 * D ^ 2 + N ^ 4)

@[category API, AMS 11]
lemma reduce_from_addMixed {γ1 γ2 : K} {d1 d2 : ℕ} {eps1 eps2 : K} {p1 p2 : JPoint}
    (h1 : ValidJPoint γ1 d1 eps1 p1) (h2 : ValidJPoint γ2 d2 eps2 p2)
    (ht1 : p1.typ = false) (ht2 : p2.typ = true)
    (hγ_ne : γ1 + γ2 ≠ 0) :
    Nonempty (ReducedEndo (γ1 + γ2)) := by
  classical
  have hp := addMixed_props h1 h2 ht1 ht2
  obtain ⟨hNinS, hDinS, _, hNt0, hDt0, _, hNtdeg, hDtdeg, _, hpal, haeval_t, _, _⟩ := hp
  set Nt := (addMixed p1 p2).N
  set Dt := (addMixed p1 p2).D
  set M := 2 * (d1 + d2)
  -- Take `g0 = gcd Nt Dt`, normalize so `g.eval 0 = 1`.
  set g0 := EuclideanDomain.gcd Nt Dt
  have hg0_dvd_N : g0 ∣ Nt := EuclideanDomain.gcd_dvd_left Nt Dt
  have hg0_dvd_D : g0 ∣ Dt := EuclideanDomain.gcd_dvd_right Nt Dt
  have hg0_eval_ne : g0.eval 0 ≠ 0 := by
    obtain ⟨q, hq⟩ := hg0_dvd_D
    intro h0
    have := congr_arg (Polynomial.eval 0) hq
    rw [hDt0, Polynomial.eval_mul, h0, zero_mul] at this
    exact one_ne_zero this
  set c0 := (g0.eval 0)⁻¹
  set g := C c0 * g0
  have hg0 : g.eval 0 = 1 := by simp [g, c0, inv_mul_cancel₀ hg0_eval_ne]
  have hg_ne : g ≠ 0 := by
    intro h; have := congr_arg (Polynomial.eval 0) h; rw [hg0, Polynomial.eval_zero] at this
    exact one_ne_zero this
  have hg_dvd_N : g ∣ Nt := by
    obtain ⟨q, hq⟩ := hg0_dvd_N
    refine ⟨C (g0.eval 0) * q, ?_⟩
    calc Nt = g0 * q := hq
      _ = C (c0 * g0.eval 0) * (g0 * q) := by
          rw [show c0 * g0.eval 0 = 1 from inv_mul_cancel₀ hg0_eval_ne, map_one, one_mul]
      _ = C c0 * g0 * (C (g0.eval 0) * q) := by rw [map_mul]; ring
  have hg_dvd_D : g ∣ Dt := by
    obtain ⟨q, hq⟩ := hg0_dvd_D
    refine ⟨C (g0.eval 0) * q, ?_⟩
    calc Dt = g0 * q := hq
      _ = C (c0 * g0.eval 0) * (g0 * q) := by
          rw [show c0 * g0.eval 0 = 1 from inv_mul_cancel₀ hg0_eval_ne, map_one, one_mul]
      _ = C c0 * g0 * (C (g0.eval 0) * q) := by rw [map_mul]; ring
  obtain ⟨N, hNt_eq⟩ := hg_dvd_N
  obtain ⟨D, hDt_eq⟩ := hg_dvd_D
  -- `N` and `D` are coprime (from Bézout for `g0 = gcd Nt Dt`).
  have hcop : IsCoprime N D := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Nt Dt
    refine ⟨C c0 * EuclideanDomain.gcdA Nt Dt, C c0 * EuclideanDomain.gcdB Nt Dt, ?_⟩
    have hmul : g * (C c0 * EuclideanDomain.gcdA Nt Dt * N + C c0 * EuclideanDomain.gcdB Nt Dt * D) = g * 1 := by
      calc g * (C c0 * EuclideanDomain.gcdA Nt Dt * N + C c0 * EuclideanDomain.gcdB Nt Dt * D)
          = C c0 * ((g * N) * EuclideanDomain.gcdA Nt Dt + (g * D) * EuclideanDomain.gcdB Nt Dt) := by ring
        _ = C c0 * (Nt * EuclideanDomain.gcdA Nt Dt + Dt * EuclideanDomain.gcdB Nt Dt) := by
              rw [← hNt_eq, ← hDt_eq]
        _ = C c0 * g0 := by rw [← hbez]
        _ = g * 1 := by simp [g]
    exact mul_left_cancel₀ hg_ne hmul
  -- `N.eval 0 = 0`, `D.eval 0 = 1`
  have hN0 : N.eval 0 = 0 := by
    have h := congr_arg (Polynomial.eval 0) hNt_eq
    rw [hNt0, Polynomial.eval_mul, hg0, one_mul] at h; exact h.symm
  have hD0 : D.eval 0 = 1 := by
    have h := congr_arg (Polynomial.eval 0) hDt_eq
    rw [hDt0, Polynomial.eval_mul, hg0, one_mul] at h; exact h.symm
  have hD_ne : D ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hD0; exact zero_ne_one hD0
  -- `S`-integrality via `gauss_mul_inS` and `gauss_div_inS`!
  have hD_g_inS : (∀ i, g.coeff i ∈ S) ∧ (∀ i, D.coeff i ∈ S) := by
    refine gauss_mul_inS ?_ hg0 hD0
    rw [← hDt_eq]; exact hDinS
  have hN_inS : ∀ i, N.coeff i ∈ S := by
    refine gauss_div_inS ?_ hD_g_inS.1 hg0
    rw [mul_comm, ← hNt_eq]; exact hNinS
  -- PowerSeries relation for `(N, D)`
  have haeval : Polynomial.aeval T_ps N = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D := by
    have hg_ps_ne : Polynomial.aeval T_ps g ≠ 0 := by
      intro h0
      have := congr_arg PowerSeries.constantCoeff h0
      rw [aeval_T_ps_constantCoeff, hg0, map_zero] at this
      exact one_ne_zero this
    have hmul : Polynomial.aeval T_ps g * Polynomial.aeval T_ps N =
        Polynomial.aeval T_ps g * (PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D) := by
      calc Polynomial.aeval T_ps g * Polynomial.aeval T_ps N
          = Polynomial.aeval T_ps (g * N) := (map_mul _ g N).symm
        _ = Polynomial.aeval T_ps Nt := by rw [← hNt_eq]
        _ = PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps Dt := haeval_t
        _ = PowerSeries.rescale (γ1 + γ2) T_ps * (Polynomial.aeval T_ps g * Polynomial.aeval T_ps D) := by
              rw [hDt_eq, map_mul]
        _ = Polynomial.aeval T_ps g * (PowerSeries.rescale (γ1 + γ2) T_ps * Polynomial.aeval T_ps D) := by ring
    exact mul_left_cancel₀ hg_ps_ne hmul
  have hN1 : N.coeff 1 = γ1 + γ2 := poly_coeff_one_of_aeval_eq haeval hD0
  have hN_ne : N ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hN1; exact hγ_ne hN1.symm
  -- Palindromic reduction: `revDeg d N * N = revDeg d D * D` where `d = max N.natDegree D.natDegree`
  set k := g.natDegree
  set d := max N.natDegree D.natDegree
  have hN_le_d : N.natDegree ≤ d := le_max_left _ _
  have hD_le_d : D.natDegree ≤ d := le_max_right _ _
  have hdk_le_M : d + k ≤ M := by
    have hNt_deg : Nt.natDegree = k + N.natDegree := by
      rw [hNt_eq, Polynomial.natDegree_mul hg_ne hN_ne]
    have hDt_deg : Dt.natDegree = k + D.natDegree := by
      rw [hDt_eq, Polynomial.natDegree_mul hg_ne hD_ne]
    omega
  set r := M - (d + k)
  have hM_eq : M = (d + k) + r := by omega
  have hrev_Nt : revDeg M Nt = X ^ r * (revDeg k g * revDeg d N) := by
    have hNt_le : Nt.natDegree ≤ d + k := by
      rw [hNt_eq, Polynomial.natDegree_mul hg_ne hN_ne]; omega
    rw [hM_eq, revDeg_shift hNt_le, hNt_eq, add_comm d k, revDeg_mul (le_refl k) hN_le_d]
  have hrev_Dt : revDeg M Dt = X ^ r * (revDeg k g * revDeg d D) := by
    have hDt_le : Dt.natDegree ≤ d + k := by
      rw [hDt_eq, Polynomial.natDegree_mul hg_ne hD_ne]; omega
    rw [hM_eq, revDeg_shift hDt_le, hDt_eq, add_comm d k, revDeg_mul (le_refl k) hD_le_d]
  have hrev_g_ne : revDeg k g ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : K[X] => p.coeff k) h0
    rw [revDeg_coeff, if_pos (le_refl k), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hg0,
      Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hpal_red : revDeg d N * N = revDeg d D * D := by
    rw [hrev_Nt, hrev_Dt, hNt_eq, hDt_eq] at hpal
    have hfac_ne : X ^ r * revDeg k g * g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hrev_g_ne) hg_ne
    have hmul : (X ^ r * revDeg k g * g) * (revDeg d N * N) =
        (X ^ r * revDeg k g * g) * (revDeg d D * D) := by linear_combination hpal
    exact mul_left_cancel₀ hfac_ne hmul
  -- Deduce `revDeg d N = C c * D`, `revDeg d D = C c * N`, `D.natDegree < N.natDegree`, `c^2 = 1`!
  have hD_dvd_revN : D ∣ revDeg d N := by
    have hdiv : D ∣ revDeg d N * N := ⟨revDeg d D, by linear_combination hpal_red⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdiv
  obtain ⟨q, hq⟩ := hD_dvd_revN
  have hrevD_eq : revDeg d D = N * q := by
    have hmul : D * (revDeg d D) = D * (N * q) := by
      calc D * revDeg d D = revDeg d D * D := mul_comm _ _
        _ = revDeg d N * N := hpal_red.symm
        _ = (D * q) * N := by rw [hq]
        _ = D * (N * q) := by ring
    exact mul_left_cancel₀ hD_ne hmul
  have hrevN_ne : revDeg d N ≠ 0 := by
    intro h0
    have := congr_arg (revDeg d) h0
    rw [revDeg_revDeg hN_le_d, revDeg_zero] at this
    exact hN_ne this
  have hrevD_ne : revDeg d D ≠ 0 := by
    intro h0
    have := congr_arg (revDeg d) h0
    rw [revDeg_revDeg hD_le_d, revDeg_zero] at this
    exact hD_ne this
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hrevN_ne hq
  have hd_pos : 1 ≤ d := by
    have hNdeg_pos : 1 ≤ N.natDegree := by
      by_contra h0
      have h0' : N.natDegree = 0 := by omega
      have hN1' : N.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hN1] at hN1'; exact hγ_ne hN1'
    omega
  -- Prove `D.natDegree < d` by contradiction!
  have hD_lt_d : D.natDegree < d := by
    by_contra hnot
    have hDd_eq : D.natDegree = d := by omega
    have hq_deg0 : q.natDegree = 0 := by
      have h1 := revDeg_natDegree_le d N
      rw [hq, Polynomial.natDegree_mul hD_ne hq_ne, hDd_eq] at h1
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, map_zero] at hc; exact hq_ne hc.symm
    rw [← hc] at hrevD_eq
    have hDcoeff_d : D.coeff d = 0 := by
      have h0 := congr_arg (fun p : K[X] => p.coeff 0) hrevD_eq
      rw [revDeg_coeff, if_pos (Nat.zero_le d), Nat.sub_zero, Polynomial.coeff_mul_C,
        Polynomial.coeff_zero_eq_eval_zero, hN0, zero_mul] at h0
      exact h0
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
    rw [Polynomial.leadingCoeff, hDd_eq, hDcoeff_d] at hlead
    exact hlead rfl
  have hNd_eq : N.natDegree = d := by omega
  have hq_deg0 : q.natDegree = 0 := by
    have h1 := revDeg_natDegree_le d D
    rw [hrevD_eq, Polynomial.natDegree_mul hN_ne hq_ne, hNd_eq] at h1
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
  rw [← hc] at hq hrevD_eq
  have hc_eq_lc : c = N.leadingCoeff := by
    have h0 := congr_arg (fun p : K[X] => p.coeff 0) hq
    rw [revDeg_coeff, if_pos (Nat.zero_le d), Nat.sub_zero, Polynomial.coeff_mul_C,
      Polynomial.coeff_zero_eq_eval_zero, hD0, one_mul] at h0
    rw [Polynomial.leadingCoeff, hNd_eq, h0]
  have hlc_sq : N.leadingCoeff ^ 2 = 1 := by
    have hd_eq := congr_arg (fun p : K[X] => p.coeff d) hrevD_eq
    rw [revDeg_coeff, if_pos (le_refl d), Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hD0,
      Polynomial.coeff_mul_C, ← hNd_eq, ← Polynomial.leadingCoeff, hc_eq_lc] at hd_eq
    calc N.leadingCoeff ^ 2 = N.leadingCoeff * N.leadingCoeff := sq _
      _ = 1 := hd_eq.symm
  exact ⟨⟨N, D, hcop, hN_inS, hD_g_inS.2, hN0, hD0, hN1, by omega, hlc_sq, haeval,
    poly_diff_curve_of_aeval_eq haeval⟩⟩

/-- For any split prime `p = a^2 + 7*b^2` (`a, b ≥ 1`, `a + b` odd), construct BOTH reduced
endomorphisms `e_plus` (for `a + b*s`) and `e_minus` (for `a - b*s`), with degree product
`e_plus.N.natDegree * e_minus.N.natDegree ≤ p^2`! -/
@[category API, AMS 11]
lemma exists_split_reduced_endos {p a b : ℕ}
    (hp_eq : p = a ^ 2 + 7 * b ^ 2) (ha : 1 ≤ a) (hb : 1 ≤ b) (hpar : (a + b) % 2 = 1) :
    ∃ (ep : ReducedEndo ((a : K) + (b : K) * Quad7.s))
      (em : ReducedEndo ((a : K) - (b : K) * Quad7.s)),
      ep.N.natDegree * em.N.natDegree ≤ p ^ 2 := by
  obtain ⟨eps_a, pt_a, htyp_a, hval_a⟩ := exists_validJPoint_nat a ha
  obtain ⟨eps_b, pt_b, htyp_b, hval_b⟩ := exists_validJPoint_nat b hb
  let pt_bs := composeWithS (b ^ 2) pt_b
  have hval_bs := valid_composeWithS hval_b
  let pt_neg_bs := negJPoint pt_bs
  have hval_neg_bs := valid_negJPoint hval_bs
  have hpi_ne : (a : K) + (b : K) * Quad7.s ≠ 0 := by
    intro h0
    have hre := congr_arg Quad7.re h0
    simp [Quad7.s] at hre
    omega
  have hpibar_ne : (a : K) - (b : K) * Quad7.s ≠ 0 := by
    intro h0
    have hre := congr_arg Quad7.re h0
    simp [Quad7.s] at hre
    omega
  have htyp_bs : pt_bs.typ = pt_b.typ := by
    simp only [pt_bs, composeWithS]; cases pt_b.typ <;> rfl
  have htyp_neg_bs : pt_neg_bs.typ = pt_b.typ := by
    simp only [pt_neg_bs, negJPoint, htyp_bs]
  -- Either `a` is odd and `b` is even, or `a` is even and `b` is odd.
  have hbuild : Nonempty (ReducedEndo ((a : K) + (b : K) * Quad7.s)) ∧
      Nonempty (ReducedEndo ((a : K) - (b : K) * Quad7.s)) := by
    by_cases ha_even : a % 2 = 0
    · have hb_odd : b % 2 ≠ 0 := by omega
      have hta : pt_a.typ = true := by rw [htyp_a]; simp [ha_even]
      have htb : pt_bs.typ = false := by rw [htyp_bs, htyp_b]; simp only [beq_eq_false_iff_ne]; exact hb_odd
      have htb' : pt_neg_bs.typ = false := by rw [htyp_neg_bs, htyp_b]; simp only [beq_eq_false_iff_ne]; exact hb_odd
      constructor
      · have h := reduce_from_addMixed hval_bs hval_a htb hta (by rw [add_comm]; exact hpi_ne)
        rwa [add_comm] at h
      · have h := reduce_from_addMixed hval_neg_bs hval_a htb' hta
          (by rw [show -((b : K) * Quad7.s) + (a : K) = (a : K) - (b : K) * Quad7.s by ring]; exact hpibar_ne)
        rwa [show -((b : K) * Quad7.s) + (a : K) = (a : K) - (b : K) * Quad7.s by ring] at h
    · have hb_even : b % 2 = 0 := by omega
      have hta : pt_a.typ = false := by rw [htyp_a]; simp only [beq_eq_false_iff_ne]; exact ha_even
      have htb : pt_bs.typ = true := by rw [htyp_bs, htyp_b]; simp [hb_even]
      have htb' : pt_neg_bs.typ = true := by rw [htyp_neg_bs, htyp_b]; simp [hb_even]
      constructor
      · exact reduce_from_addMixed hval_a hval_bs hta htb hpi_ne
      · have h := reduce_from_addMixed hval_a hval_neg_bs hta htb'
          (by rw [← sub_eq_add_neg]; exact hpibar_ne)
        rwa [← sub_eq_add_neg] at h
  obtain ⟨⟨ep⟩, ⟨em⟩⟩ := hbuild
  -- Prove `ep.N.natDegree * em.N.natDegree ≤ p ^ 2` by composing `em` with `ep` and comparing to `[p]`!
  let π : K := (a : K) + (b : K) * Quad7.s
  let πbar : K := (a : K) - (b : K) * Quad7.s
  have hprod : π * πbar = (p : K) := by
    have hp_cast : (p : K) = (a : K) ^ 2 + 7 * (b : K) ^ 2 := by rw [hp_eq]; push_cast; ring
    have hs2 : (Quad7.s : K) ^ 2 = -7 := by
      rw [Quad7.s_sq]; ext <;> simp [Quad7.ofBase]
    calc π * πbar = (a : K) ^ 2 - (b : K) ^ 2 * (Quad7.s : K) ^ 2 := by simp only [π, πbar]; ring
      _ = (a : K) ^ 2 + 7 * (b : K) ^ 2 := by rw [hs2]; ring
      _ = (p : K) := hp_cast.symm
  have hp_ge1 : 1 ≤ p := by nlinarith
  have hp_odd : p % 2 = 1 := by
    rw [hp_eq]
    have h1 : (a ^ 2 + 7 * b ^ 2) % 2 = (a + b) % 2 := by
      have ha2 : a ^ 2 % 2 = a % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one a with | inl h => simp [h] | inr h => simp [h]
      have hb2 : b ^ 2 % 2 = b % 2 := by
        rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one b with | inl h => simp [h] | inr h => simp [h]
      omega
    omega
  obtain ⟨eps_p, pt_p, htyp_p, hval_p⟩ := exists_validJPoint_nat p hp_ge1
  have ht_p : pt_p.typ = false := by
    rw [htyp_p]; simp only [beq_eq_false_iff_ne]; omega
  have hdeg_p := hval_p.hdeg; have heval_p := hval_p.heval
  simp only [ht_p, Bool.false_eq_true, ↓reduceIte] at hdeg_p heval_p
  set dm := em.N.natDegree
  set dp := ep.N.natDegree
  set Nc := homEval em.N ep.N ep.D dm
  set Dc := homEval em.D ep.N ep.D dm
  have hem_ne : em.N ≠ 0 := by
    intro h0; have := em.hlc_sq; rw [h0, Polynomial.leadingCoeff_zero, zero_pow two_ne_zero] at this
    exact zero_ne_one this
  have hNc_deg : Nc.natDegree = dm * dp :=
    homEval_natDegree_exact rfl hem_ne rfl ep.hdeg_lt
  have hNc_cop : IsCoprime Nc Dc :=
    homEval_coprime em.hcop ep.hcop rfl hem_ne (le_of_lt em.hdeg_lt)
  have haeval_comp : Polynomial.aeval T_ps Nc =
      PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps Dc := by
    rw [homEval_aeval (le_refl dm) ep.haeval, homEval_aeval (le_of_lt em.hdeg_lt) ep.haeval,
      ← ps_rescale_aeval, ← ps_rescale_aeval, em.haeval, map_mul, ps_rescale_mul, hprod]
    ring
  have hcross : Nc * pt_p.D = pt_p.N * Dc := by
    apply aeval_T_ps_injective
    simp only [map_mul]
    calc Polynomial.aeval T_ps Nc * Polynomial.aeval T_ps pt_p.D
        = PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps Dc * Polynomial.aeval T_ps pt_p.D := by
            rw [haeval_comp]
      _ = (PowerSeries.rescale (p : K) T_ps * Polynomial.aeval T_ps pt_p.D) * Polynomial.aeval T_ps Dc := by
            ring
      _ = Polynomial.aeval T_ps pt_p.N * Polynomial.aeval T_ps Dc := by rw [← heval_p.1]
  have hNc_dvd : Nc ∣ pt_p.N :=
    hNc_cop.dvd_of_dvd_mul_right ⟨pt_p.D, hcross.symm⟩
  have hNp_ne : pt_p.N ≠ 0 := by
    intro h0
    have h1 := poly_coeff_one_of_aeval_eq heval_p.1 hval_p.hD0
    rw [h0, Polynomial.coeff_zero] at h1
    have hp_ne : (p : K) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
    exact hp_ne h1.symm
  have hle : Nc.natDegree ≤ pt_p.N.natDegree := Polynomial.natDegree_le_of_dvd hNc_dvd hNp_ne
  rw [hNc_deg, mul_comm dm dp] at hle
  exact ⟨ep, em, le_trans hle hdeg_p.2.1⟩

end Module3

/- ### Module 4: Hensel Lift, Mod-`p` GCD Lemma, Mod-`p³` Congruence, and Final Theorems -/

section Module4

open Polynomial EtaRing

/- #### 4.1 ZMod Utilities & Hensel Lift of `√(-7)` to `ZMod (p^3)` -/

@[category API, AMS 11]
lemma zmod_coprime_mul_inv {n m : ℕ} (h : Nat.Coprime n m) :
    (n : ZMod m) * (n : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (n : ZMod m) ((ZMod.isUnit_iff_coprime n m).mpr h)

@[category API, AMS 11]
lemma zmod_two_mul_inv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (2 : ZMod (p ^ k)) * (2 : ZMod (p ^ k))⁻¹ = 1 := by
  have hcop2 : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  simpa using zmod_coprime_mul_inv (hcop2.pow_right k)

@[category API, AMS 11]
lemma exists_sqrt_neg7_mod_p3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ s₀ : ZMod (p ^ 3), s₀ ^ 2 = -7 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := hsq
  have hr_sq : r ^ 2 = (-7 : ZMod p) := by rw [sq]; exact hr.symm
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr_sq
    have h7 : (7 : ZMod p) = 0 := by linear_combination hr_sq
    have hd : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h7)
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h2r_ne : (2 * r : ZMod p) ≠ 0 := mul_ne_zero h2_ne hr_ne
  let inv2r : ZMod p := (2 * r)⁻¹
  have h2r_inv : (2 * r) * inv2r = 1 := mul_inv_cancel₀ h2r_ne
  let r0 : ℤ := (r.val : ℤ)
  let u : ℤ := (inv2r.val : ℤ)
  have hp_r0 : (p : ℤ) ∣ r0 ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r0, ZMod.natCast_zmod_val]
    rw [hr_sq]; ring
  have hp_inv : (p : ℤ) ∣ 1 - 2 * r0 * u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r0, u, ZMod.natCast_zmod_val]
    linear_combination -h2r_inv
  let r1 : ℤ := r0 - (r0 ^ 2 + 7) * u
  have hp2_r1 : (p : ℤ) ^ 2 ∣ r1 ^ 2 + 7 := by
    have hid : r1 ^ 2 + 7 = (r0 ^ 2 + 7) * (1 - 2 * r0 * u) + (r0 ^ 2 + 7) ^ 2 * u ^ 2 := by
      simp only [r1]; ring
    rw [hid]
    obtain ⟨a, ha⟩ := hp_r0
    obtain ⟨b, hb⟩ := hp_inv
    refine ⟨a * b + a ^ 2 * u ^ 2, ?_⟩
    rw [ha, hb]; ring
  have hp_inv1 : (p : ℤ) ∣ 1 - 2 * r1 * u := by
    have hid : 1 - 2 * r1 * u = (1 - 2 * r0 * u) + 2 * (r0 ^ 2 + 7) * u ^ 2 := by
      simp only [r1]; ring
    rw [hid]
    exact dvd_add hp_inv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_r0 2) _)
  let r2 : ℤ := r1 - (r1 ^ 2 + 7) * u
  have hp3_r2 : ((p ^ 3 : ℕ) : ℤ) ∣ r2 ^ 2 + 7 := by
    have hid : r2 ^ 2 + 7 = (r1 ^ 2 + 7) * (1 - 2 * r1 * u) + (r1 ^ 2 + 7) ^ 2 * u ^ 2 := by
      simp only [r2]; ring
    rw [hid, Nat.cast_pow]
    obtain ⟨a, ha⟩ := hp2_r1
    obtain ⟨b, hb⟩ := hp_inv1
    refine ⟨a * b + (p : ℤ) * a ^ 2 * u ^ 2, ?_⟩
    rw [ha, hb]; ring
  refine ⟨(r2 : ZMod (p ^ 3)), ?_⟩
  have hz : ((r2 ^ 2 + 7 : ℤ) : ZMod (p ^ 3)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp3_r2
  push_cast at hz
  linear_combination hz

@[category API, AMS 11]
lemma zmod_dvd_p_of_proj_eq_zero {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 3))
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 3)) ∣ x := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hval : (x.val : ZMod p) = 0 := by
    have h1 := congr_arg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast, hx] at h1
    exact h1
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  refine ⟨(q : ZMod (p ^ 3)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

@[category API, AMS 11]
lemma zmod_cancel_p_to_sq {p : ℕ} (hp : p.Prime) {x y : ZMod (p ^ 3)}
    (h : (p : ZMod (p ^ 3)) * x = (p : ZMod (p ^ 3)) * y) :
    ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2)) x =
      ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2)) y := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let proj2 := ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2))
  set z := x - y
  have hpz : (p : ZMod (p ^ 3)) * z = 0 := by simp only [z, mul_sub]; exact sub_eq_zero.mpr h
  have hcast : ((p * z.val : ℕ) : ZMod (p ^ 3)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hpz]
  have hdvd3 : p ^ 3 ∣ p * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd2 : p ^ 2 ∣ z.val := by
    have hpow : p * p ^ 2 = p ^ 3 := by ring
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (dvd_trans (dvd_of_eq hpow) hdvd3)
  have hz2 : proj2 z = 0 := by
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
  rw [show proj2 z = proj2 x - proj2 y from map_sub proj2 x y] at hz2
  exact sub_eq_zero.mp hz2

/- #### 4.2 Mapping `S`-Integral Polynomials via `φ : S →+* R` -/

@[category API, AMS 11]
lemma map_evalS {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (ψ : R₁ →+* R₂)
    (inv2 s₀ : R₁) (h2 : (2 : R₁) * inv2 = 1) (hs : s₀ ^ 2 = -7) :
    ψ.comp (evalS inv2 s₀ h2 hs) =
      evalS (ψ inv2) (ψ s₀)
        (by rw [← map_ofNat ψ 2, ← map_mul, h2, map_one])
        (by rw [← map_pow, hs, map_neg, map_ofNat]) := by
  ext x
  obtain ⟨k, z, hz⟩ := x.2
  rw [RingHom.comp_apply, evalS_spec inv2 s₀ h2 hs x k z hz,
    evalS_spec (ψ inv2) (ψ s₀) _ _ x k z hz, map_mul, map_pow]
  congr 1
  simp only [evalEta, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_add, map_mul, map_intCast, map_one]

noncomputable def mapPolyS {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) : R[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C (φ ⟨f.coeff i, hf i⟩) * X ^ i

@[category API, AMS 11]
lemma coeff_mapPolyS {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) (n : ℕ) :
    (mapPolyS φ f hf).coeff n = φ ⟨f.coeff n, hf n⟩ := by
  unfold mapPolyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ Finset.range (f.natDegree + 1)
  · rw [if_pos hn]
  · rw [if_neg hn]
    rw [Finset.mem_range] at hn
    have h0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h0S : (⟨f.coeff n, hf n⟩ : S) = 0 := Subtype.ext h0
    rw [h0S, map_zero]

@[category API, AMS 11]
lemma S_natCast_mem (n : ℕ) : (n : K) ∈ S := by
  induction n with
  | zero => simp [S.zero_mem]
  | succ n ih => push_cast; exact S.add_mem ih S.one_mem

@[category API, AMS 11]
lemma mapPolyS_congr {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hfg : f = g) (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ f hf = mapPolyS φ g hg := by
  subst hfg
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]

@[category API, AMS 11]
lemma mapPolyS_natDegree_le {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_mapPolyS]
  have h0 : f.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn
  have h0S : (⟨f.coeff n, hf n⟩ : S) = 0 := Subtype.ext h0
  rw [h0S, map_zero]

@[category API, AMS 11]
lemma mapPolyS_eval_zero {R : Type*} [CommRing R] (φ : S →+* R) (f : K[X])
    (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).eval 0 = φ ⟨f.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hf 0⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_mapPolyS]
  congr 1; apply Subtype.ext; exact Polynomial.coeff_zero_eq_eval_zero f

@[category API, AMS 11]
lemma mapPolyS_add {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f + g) (polyInS_add hf hg) = mapPolyS φ f hf + mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_add, coeff_mapPolyS, coeff_mapPolyS, coeff_mapPolyS, ← map_add]
  exact congr_arg φ (Subtype.ext (Polynomial.coeff_add f g n))

@[category API, AMS 11]
lemma mapPolyS_sub {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f - g) (polyInS_sub hf hg) = mapPolyS φ f hf - mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_sub, coeff_mapPolyS, coeff_mapPolyS, coeff_mapPolyS, ← map_sub]
  exact congr_arg φ (Subtype.ext (Polynomial.coeff_sub f g n))

@[category API, AMS 11]
lemma mapPolyS_mul {R : Type*} [CommRing R] (φ : S →+* R) {f g : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (hg : ∀ i, g.coeff i ∈ S) :
    mapPolyS φ (f * g) (polyInS_mul hf hg) = mapPolyS φ f hf * mapPolyS φ g hg := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]
  have hS : (⟨(f * g).coeff n, polyInS_mul hf hg n⟩ : S) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (⟨f.coeff x.1, hf x.1⟩ : S) * ⟨g.coeff x.2, hg x.2⟩ := by
    apply Subtype.ext
    change (f * g).coeff n = _
    rw [Polynomial.coeff_mul, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hS, map_sum, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, coeff_mapPolyS, coeff_mapPolyS]

@[category API, AMS 11]
lemma mapPolyS_pow {R : Type*} [CommRing R] (φ : S →+* R) {f : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) (k : ℕ) :
    mapPolyS φ (f ^ k) (polyInS_pow hf k) = (mapPolyS φ f hf) ^ k := by
  induction k with
  | zero =>
    refine Polynomial.ext fun n => ?_
    rw [coeff_mapPolyS]
    conv_rhs => rw [pow_zero, Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 : (⟨(f ^ 0).coeff 0, polyInS_pow hf 0 0⟩ : S) = 1 := Subtype.ext (by simp)
      rw [h1, map_one]
    · have h0 : (⟨(f ^ 0).coeff n, polyInS_pow hf 0 n⟩ : S) = 0 :=
        Subtype.ext (by simp [pow_zero, Polynomial.coeff_one, h])
      rw [h0, map_zero]
  | succ k ih =>
    conv_rhs => rw [pow_succ]
    rw [mapPolyS_congr φ (pow_succ f k) (polyInS_pow hf (k + 1))
      (polyInS_mul (polyInS_pow hf k) hf), mapPolyS_mul φ (polyInS_pow hf k) hf, ih]

@[category API, AMS 11]
lemma mapPolyS_C {R : Type*} [CommRing R] (φ : S →+* R) {c : K} (hc : c ∈ S) :
    mapPolyS φ (C c) (polyInS_C hc) = C (φ ⟨c, hc⟩) := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_mapPolyS]
  conv_rhs => rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    congr 1; apply Subtype.ext; simp
  · have h0 : (⟨(C c).coeff n, polyInS_C hc n⟩ : S) = 0 :=
      Subtype.ext (by simp [Polynomial.coeff_C, h])
    rw [h0, map_zero]

@[category API, AMS 11]
lemma mapPolyS_one {R : Type*} [CommRing R] (φ : S →+* R)
    (h1 : ∀ i, (1 : K[X]).coeff i ∈ S) :
    mapPolyS φ 1 h1 = 1 := by
  rw [mapPolyS_congr φ (map_one C).symm h1 (polyInS_C S.one_mem), mapPolyS_C φ S.one_mem]
  exact (congr_arg C (map_one φ)).trans (map_one C)

@[category API, AMS 11]
lemma polyInS_sum {ι : Type*} (s : Finset ι) (g : ι → K[X]) (hg : ∀ k, ∀ i, (g k).coeff i ∈ S) :
    ∀ i, (∑ k ∈ s, g k).coeff i ∈ S := fun i => by
  rw [finsetSum_coeff]
  exact S.sum_mem fun k _ => hg k i

@[category API, AMS 11]
lemma mapPolyS_sum {R : Type*} [CommRing R] {ι : Type*} (φ : S →+* R)
    (s : Finset ι) (g : ι → K[X]) (hg : ∀ k, ∀ i, (g k).coeff i ∈ S) :
    mapPolyS φ (∑ k ∈ s, g k) (polyInS_sum s g hg) =
      ∑ k ∈ s, mapPolyS φ (g k) (hg k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Polynomial.ext fun n => ?_
    rw [coeff_mapPolyS]
    conv_rhs => rw [Finset.sum_empty, Polynomial.coeff_zero]
    have h0 : (⟨(∑ k ∈ (∅ : Finset ι), g k).coeff n, polyInS_sum ∅ g hg n⟩ : S) = 0 :=
      Subtype.ext (by simp)
    rw [h0, map_zero]
  | @insert a s ha ih =>
    conv_rhs => rw [Finset.sum_insert ha]
    rw [mapPolyS_congr φ (Finset.sum_insert ha) _ (polyInS_add (hg a) (polyInS_sum s g hg)),
      mapPolyS_add φ (hg a) (polyInS_sum s g hg), ih]

@[category API, AMS 11]
lemma polyInS_derivative {f : K[X]} (hf : ∀ i, f.coeff i ∈ S) :
    ∀ i, (Polynomial.derivative f).coeff i ∈ S := fun i => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hf (i + 1)) (by
    rw [show ((i : K) + 1) = ((i + 1 : ℕ) : K) by push_cast; ring]
    exact S_natCast_mem (i + 1))

@[category API, AMS 11]
lemma mapPolyS_derivative {R : Type*} [CommRing R] (φ : S →+* R) {f : K[X]}
    (hf : ∀ i, f.coeff i ∈ S) :
    mapPolyS φ (Polynomial.derivative f) (polyInS_derivative hf) =
      Polynomial.derivative (mapPolyS φ f hf) := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_mapPolyS]
  conv_rhs => rw [Polynomial.coeff_derivative, coeff_mapPolyS]
  have hS : (⟨(Polynomial.derivative f).coeff i, polyInS_derivative hf i⟩ : S) =
      ⟨f.coeff (i + 1), hf (i + 1)⟩ * (((i + 1 : ℕ) : S)) := by
    apply Subtype.ext
    change (Polynomial.derivative f).coeff i = f.coeff (i + 1) * ((i + 1 : ℕ) : K)
    rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  rw [hS, map_mul, map_natCast, Nat.cast_add, Nat.cast_one]

@[category API, AMS 11]
lemma map_mapPolyS {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (ψ : R₁ →+* R₂) (φ : S →+* R₁) (f : K[X]) (hf : ∀ i, f.coeff i ∈ S) :
    (mapPolyS φ f hf).map ψ = mapPolyS (ψ.comp φ) f hf := by
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_map, coeff_mapPolyS, coeff_mapPolyS, RingHom.comp_apply]

@[category API, AMS 11]
lemma legPoly_eval_u1K_mem_S (n : ℕ) : (legPoly K n).eval u1K ∈ S := by
  unfold legPoly
  rw [Polynomial.eval_finsetSum]
  refine S.sum_mem fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine S.mul_mem ?_ (S.pow_mem u1K_mem_S k)
  exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) k) (S_natCast_mem _))
    (S_natCast_mem _)

@[category API, AMS 11]
lemma map_legPoly_eval_u1K {R : Type*} [CommRing R] (φ : S →+* R) (n : ℕ) :
    φ ⟨(legPoly K n).eval u1K, legPoly_eval_u1K_mem_S n⟩ =
      (legPoly R n).eval (φ ⟨u1K, u1K_mem_S⟩) := by
  have hS : (⟨(legPoly K n).eval u1K, legPoly_eval_u1K_mem_S n⟩ : S) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : S) ^ k * (n.choose k : S) * ((n + k).choose k : S)) * (⟨u1K, u1K_mem_S⟩ : S) ^ k := by
    apply Subtype.ext
    change (legPoly K n).eval u1K = _
    unfold legPoly
    rw [Polynomial.eval_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Subring.coe_mul, Subring.coe_pow, Subring.coe_neg, Subring.coe_one, Subring.coe_natCast]
  rw [hS, map_sum]
  unfold legPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

/- #### 4.3 Step 2: Mod-`p` Polynomial GCD Lemma -/

@[category API, AMS 11]
lemma coeff_eq_zero_of_derivative_eq_zero_zmod {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0) {k : ℕ} (hk : ¬ p ∣ k) :
    f.coeff k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => exact (hk (dvd_zero p)).elim
  | succ j =>
    have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff j) hf
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hne : ((j : ZMod p) + 1) ≠ 0 := by
      rw [show (j : ZMod p) + 1 = ((j + 1 : ℕ) : ZMod p) by push_cast; ring]
      intro h0
      exact hk ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
    exact (mul_eq_zero.mp hc).resolve_right hne

@[category API, AMS 11]
lemma eq_C_of_derivative_eq_zero_lt_p {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0) (hdeg : f.natDegree < p) :
    f = C (f.coeff 0) := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_C]
  split_ifs with hk
  · subst hk; rfl
  · by_cases hlt : f.natDegree < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · exact coeff_eq_zero_of_derivative_eq_zero_zmod hp hf (fun hdvd => by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd
        omega)

@[category API, AMS 11]
lemma eq_C_mul_X_pow_of_derivative_eq_zero_le_p {p : ℕ} (hp : p.Prime)
    {f : (ZMod p)[X]} (hf : Polynomial.derivative f = 0)
    (hdeg : f.natDegree ≤ p) (h0 : f.coeff 0 = 0) :
    f = C (f.coeff p) * X ^ p := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · subst hk; simp
  · rw [mul_zero]
    by_cases hk0 : k = 0
    · subst hk0; exact h0
    · by_cases hlt : p < k
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt)
      · exact coeff_eq_zero_of_derivative_eq_zero_zmod hp hf (fun hdvd => by
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
          omega)

@[category API, AMS 11]
lemma step2_mod_p {p : ℕ} (hp : p.Prime)
    {inv2_p s0_p : ZMod p} (h2_p : 2 * inv2_p = 1) (hs_p : s0_p ^ 2 = -7)
    {γ : K} (hγ : γ ∈ S) (e : ReducedEndo γ)
    (hγ_zero : evalS inv2_p s0_p h2_p hs_p ⟨γ, hγ⟩ = 0) :
    let φ := evalS inv2_p s0_p h2_p hs_p
    p ≤ e.N.natDegree ∧
      (e.N.natDegree = p →
        mapPolyS φ e.D e.hD_inS = 1 ∧
        mapPolyS φ e.N e.hN_inS = C (φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩) * X ^ p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set φ := evalS inv2_p s0_p h2_p hs_p
  set d := e.N.natDegree
  set Nbar := mapPolyS φ e.N e.hN_inS
  set Dbar := mapPolyS φ e.D e.hD_inS
  set Pbar := mapPolyS φ P_K P_K_inS
  set ε := φ ⟨e.N.leadingCoeff, e.hN_inS d⟩
  have hε_sq : ε ^ 2 = 1 := by
    have hS : (⟨e.N.leadingCoeff, e.hN_inS d⟩ : S) ^ 2 = 1 := Subtype.ext e.hlc_sq
    rw [← map_pow, hS, map_one]
  have hε_ne : ε ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hε_sq; exact zero_ne_one hε_sq
  have hNbar_coeff_d : Nbar.coeff d = ε := coeff_mapPolyS φ e.N e.hN_inS d
  have hNbar_deg : Nbar.natDegree = d := by
    apply le_antisymm (mapPolyS_natDegree_le φ e.N e.hN_inS)
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hNbar_coeff_d]; exact hε_ne)
  have hDbar_deg : Dbar.natDegree < d :=
    lt_of_le_of_lt (mapPolyS_natDegree_le φ e.D e.hD_inS) e.hdeg_lt
  have hNbar0 : Nbar.eval 0 = 0 := by
    rw [mapPolyS_eval_zero]
    have h0S : (⟨e.N.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact e.hN_inS 0⟩ : S) = 0 :=
      Subtype.ext e.hN0
    rw [h0S, map_zero]
  have hDbar0 : Dbar.eval 0 = 1 := by
    rw [mapPolyS_eval_zero]
    have h1S : (⟨e.D.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact e.hD_inS 0⟩ : S) = 1 :=
      Subtype.ext e.hD0
    rw [h1S, map_one]
  have hPbar0 : Pbar.eval 0 = 1 := by
    rw [mapPolyS_eval_zero]
    have h1S : (⟨P_K.eval 0, by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact P_K_inS 0⟩ : S) = 1 :=
      Subtype.ext P_K_eval_zero
    rw [h1S, map_one]
  have hNbar_ne : Nbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hNbar_coeff_d; exact hε_ne hNbar_coeff_d.symm
  have hDbar_ne : Dbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.eval_zero] at hDbar0; exact zero_ne_one hDbar0
  have hPbar_ne : Pbar ≠ 0 := fun h0 => by
    rw [h0, Polynomial.eval_zero] at hPbar0; exact zero_ne_one hPbar0
  -- Map `e.hdiff` to `(ZMod p)[X]` to get `derivative Nbar * Dbar = Nbar * derivative Dbar`
  have hwronsk : Polynomial.derivative Nbar * Dbar = Nbar * Polynomial.derivative Dbar := by
    let hL_inS : ∀ i, ((Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D) ^ 2 * P_K).coeff i ∈ S :=
      polyInS_mul (polyInS_pow (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
        (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2) P_K_inS
    have h2S : (2 : K) ∈ S := S_natCast_mem 2
    let hR_inS_tail : ∀ i, (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4).coeff i ∈ S :=
      polyInS_add (polyInS_sub (polyInS_pow e.hD_inS 4)
        (polyInS_mul (polyInS_mul (polyInS_C (S.mul_mem h2S x1K_mem_S)) (polyInS_pow e.hN_inS 2))
          (polyInS_pow e.hD_inS 2)))
        (polyInS_pow e.hN_inS 4)
    let hR_inS : ∀ i, (C (γ ^ 2) * (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4)).coeff i ∈ S :=
      polyInS_mul (polyInS_C (S.pow_mem hγ 2)) hR_inS_tail
    have hL_map : mapPolyS φ ((Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D) ^ 2 * P_K) hL_inS =
        (Polynomial.derivative Nbar * Dbar - Nbar * Polynomial.derivative Dbar) ^ 2 * Pbar := by
      rw [mapPolyS_mul φ (polyInS_pow (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2) P_K_inS,
          mapPolyS_pow φ (polyInS_sub (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS))) 2,
          mapPolyS_sub φ (polyInS_mul (polyInS_derivative e.hN_inS) e.hD_inS)
            (polyInS_mul e.hN_inS (polyInS_derivative e.hD_inS)),
          mapPolyS_mul φ (polyInS_derivative e.hN_inS) e.hD_inS,
          mapPolyS_mul φ e.hN_inS (polyInS_derivative e.hD_inS),
          mapPolyS_derivative φ e.hN_inS, mapPolyS_derivative φ e.hD_inS]
    have hR_map : mapPolyS φ (C (γ ^ 2) * (e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4)) hR_inS = 0 := by
      rw [mapPolyS_mul φ (polyInS_C (S.pow_mem hγ 2)) hR_inS_tail,
          mapPolyS_C φ (S.pow_mem hγ 2)]
      have hγ2_zero : φ ⟨γ ^ 2, S.pow_mem hγ 2⟩ = 0 := by
        have hsqS : (⟨γ ^ 2, S.pow_mem hγ 2⟩ : S) = ⟨γ, hγ⟩ ^ 2 := Subtype.ext rfl
        rw [hsqS, map_pow, hγ_zero, zero_pow two_ne_zero]
      rw [hγ2_zero, map_zero, zero_mul]
    have hmap := mapPolyS_congr φ e.hdiff hL_inS hR_inS
    rw [hL_map, hR_map] at hmap
    have hsq0 : (Polynomial.derivative Nbar * Dbar - Nbar * Polynomial.derivative Dbar) ^ 2 = 0 :=
      (mul_eq_zero.mp hmap).resolve_right hPbar_ne
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
  -- Factor out `g = gcd Nbar Dbar`
  set g := EuclideanDomain.gcd Nbar Dbar
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left Nbar Dbar
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right Nbar Dbar
  change Nbar = g * u at hu
  change Dbar = g * v at hv
  have hg_ne : g ≠ 0 := fun h0 => hDbar_ne (by rw [hv, h0, zero_mul])
  have hu_ne : u ≠ 0 := fun h0 => hNbar_ne (by rw [hu, h0, mul_zero])
  have hv_ne : v ≠ 0 := fun h0 => hDbar_ne (by rw [hv, h0, mul_zero])
  have hcop : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA Nbar Dbar, EuclideanDomain.gcdB Nbar Dbar, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA Nbar Dbar * u + EuclideanDomain.gcdB Nbar Dbar * v) = g * 1 := by
      calc g * (EuclideanDomain.gcdA Nbar Dbar * u + EuclideanDomain.gcdB Nbar Dbar * v)
          = (g * u) * EuclideanDomain.gcdA Nbar Dbar + (g * v) * EuclideanDomain.gcdB Nbar Dbar := by ring
        _ = Nbar * EuclideanDomain.gcdA Nbar Dbar + Dbar * EuclideanDomain.gcdB Nbar Dbar := by
              rw [← hu, ← hv]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab Nbar Dbar).symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  have huv_wronsk : Polynomial.derivative u * v = u * Polynomial.derivative v := by
    rw [hu, hv, Polynomial.derivative_mul, Polynomial.derivative_mul] at hwronsk
    have hmul : g ^ 2 * (Polynomial.derivative u * v - u * Polynomial.derivative v) = 0 := by
      linear_combination hwronsk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne))
  have hv_dvd : v ∣ Polynomial.derivative v :=
    hcop.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative u, by linear_combination -huv_wronsk⟩
  have hdv_zero : Polynomial.derivative v = 0 := by
    by_contra hne
    have hv_deg_ne : v.natDegree ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      rw [← hc, Polynomial.derivative_C] at hne
      exact hne rfl
    have hlt := Polynomial.natDegree_derivative_lt hv_deg_ne
    have hle := Polynomial.natDegree_le_of_dvd hv_dvd hne
    omega
  have hdu_zero : Polynomial.derivative u = 0 := by
    rw [hdv_zero, mul_zero] at huv_wronsk
    exact (mul_eq_zero.mp huv_wronsk).resolve_right hv_ne
  have hg0_ne : g.eval 0 ≠ 0 := by
    intro h0; rw [hv, Polynomial.eval_mul, h0, zero_mul] at hDbar0; exact zero_ne_one hDbar0
  have hu0 : u.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rw [hu, Polynomial.eval_mul] at hNbar0
    exact (mul_eq_zero.mp hNbar0).resolve_left hg0_ne
  have hu_deg_le : u.natDegree ≤ d := by
    rw [hu, Polynomial.natDegree_mul hg_ne hu_ne] at hNbar_deg; omega
  have hv_deg_lt : v.natDegree < d := by
    rw [hv, Polynomial.natDegree_mul hg_ne hv_ne] at hDbar_deg; omega
  constructor
  · by_contra hlt
    have hdu_lt : u.natDegree < p := by omega
    have huC := eq_C_of_derivative_eq_zero_lt_p hp hdu_zero hdu_lt
    rw [hu0, map_zero] at huC
    exact hu_ne huC
  · intro hd_eq
    have hvC := eq_C_of_derivative_eq_zero_lt_p hp hdv_zero (by omega)
    have huXp := eq_C_mul_X_pow_of_derivative_eq_zero_le_p hp hdu_zero (by omega) hu0
    have hucp_ne : u.coeff p ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at huXp; exact hu_ne huXp
    have hu_deg : u.natDegree = p := by
      rw [huXp, Polynomial.natDegree_C_mul_X_pow p _ hucp_ne]
    have hg_deg0 : g.natDegree = 0 := by
      rw [hu, Polynomial.natDegree_mul hg_ne hu_ne, hu_deg] at hNbar_deg
      change d = p at hd_eq
      omega
    obtain ⟨cg, hcg⟩ := Polynomial.natDegree_eq_zero.mp hg_deg0
    have hDbar_eq : Dbar = 1 := by
      rw [hv, ← hcg, hvC, ← map_mul]
      have h1 : cg * v.coeff 0 = 1 := by
        rw [hv, ← hcg, hvC, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C] at hDbar0
        exact hDbar0
      rw [h1, map_one]
    have hNbar_eq : Nbar = C ε * X ^ p := by
      have hN_eq : Nbar = C (cg * u.coeff p) * X ^ p := by
        calc Nbar = g * u := hu
          _ = C cg * (C (u.coeff p) * X ^ p) := by
              rw [← hcg]; exact congr_arg (C cg * ·) huXp
          _ = C (cg * u.coeff p) * X ^ p := by rw [← mul_assoc, ← map_mul]
      have hcp : cg * u.coeff p = ε := by
        have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff p) hN_eq
        have hNcp : Nbar.coeff p = ε := (congr_arg Nbar.coeff hd_eq).symm.trans hNbar_coeff_d
        rw [hNcp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at hc
        exact hc.symm
      rw [hN_eq, hcp]
    exact ⟨hDbar_eq, hNbar_eq⟩

/- #### 4.4 Step 3: Mod-`p³` Formal-Log Congruence -/

@[category API, AMS 11]
lemma poly_coeff_pow_zero {R : Type*} [CommSemiring R] (f : R[X]) (n : ℕ) :
    (f ^ n).coeff 0 = f.coeff 0 ^ n := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

@[category API, AMS 11]
lemma X_pow_dvd_cancel_unit {H G : K[X]} (hH0 : H.eval 0 ≠ 0) :
    ∀ k : ℕ, X ^ k ∣ H * G → X ^ k ∣ G := by
  intro k
  induction k generalizing G with
  | zero => intro _; exact one_dvd G
  | succ k ih =>
    intro hdvd
    have hX_dvd : X ∣ H * G := dvd_trans ⟨X ^ k, by ring⟩ hdvd
    have h0 : (H * G).eval 0 = 0 := by
      obtain ⟨q, hq⟩ := hX_dvd; rw [hq]; simp
    rw [Polynomial.eval_mul] at h0
    have hG0 : G.eval 0 = 0 := (mul_eq_zero.mp h0).resolve_left hH0
    have hXG : X ∣ G := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hG0])
    obtain ⟨G', rfl⟩ := hXG
    have hdvd' : X ^ k ∣ H * G' := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc X * (H * G') = H * (X * G') := by ring
        _ = X ^ (k + 1) * q := hq
        _ = X * (X ^ k * q) := by ring
    obtain ⟨r, hr⟩ := ih hdvd'
    refine ⟨r, ?_⟩
    rw [hr]; ring

set_option maxHeartbeats 800000 in
@[category API, AMS 11]
lemma step3_mod_p3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {inv2 s₀ : ZMod (p ^ 3)} (h2 : (2 : ZMod (p ^ 3)) * inv2 = 1) (hs : s₀ ^ 2 = -7)
    {γ : K} (hγ : γ ∈ S) (hγ_ne : γ ≠ 0) (e : ReducedEndo γ)
    (hdeg_p : e.N.natDegree = p)
    (hγ_mod_p : ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
      (evalS inv2 s₀ h2 hs ⟨γ, hγ⟩) = 0) :
    let φ := evalS inv2 s₀ h2 hs
    let m := (p - 1) / 2
    φ ⟨γ, hγ⟩ * (legPoly (ZMod (p ^ 3)) m).eval (φ ⟨u1K, u1K_mem_S⟩) =
      φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩ * (p : ZMod (p ^ 3)) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (hp2 rfl).elim
    · exact hodd
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := by omega
  have hm_eq2 : 2 * m + 2 = p + 1 := by omega
  set φ := evalS inv2 s₀ h2 hs
  let proj := ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  have h2_p : (2 : ZMod p) * proj inv2 = 1 := by
    rw [← map_ofNat proj 2, ← map_mul, h2, map_one]
  have hs_p : proj s₀ ^ 2 = -7 := by
    rw [← map_pow, hs, map_neg, map_ofNat]
  have hproj_φ : proj.comp φ = evalS (proj inv2) (proj s₀) h2_p hs_p :=
    map_evalS proj inv2 s₀ h2 hs
  have hγ_p0 : evalS (proj inv2) (proj s₀) h2_p hs_p ⟨γ, hγ⟩ = 0 := by
    rw [← hproj_φ, RingHom.comp_apply]; exact hγ_mod_p
  -- Part A: Pure polynomial identity in `K[X]` (with all coefficients in `S`)!
  set G_S : K[X] := ∑ j ∈ Finset.range (p + 1), (1 - e.D) ^ j
  set f_S : K[X] := e.N * G_S
  set L_K : K[X] := ∑ n ∈ Finset.range (m + 1), C ((legPoly K n).eval u1K) * X ^ (2 * n)
  set L_comp : K[X] := ∑ n ∈ Finset.range (m + 1), C ((legPoly K n).eval u1K) * f_S ^ (2 * n)
  let h1S : ∀ i, (1 : K[X]).coeff i ∈ S := polyInS_C S.one_mem
  let hG_inS : ∀ i, G_S.coeff i ∈ S :=
    polyInS_sum (Finset.range (p + 1)) (fun j => (1 - e.D) ^ j)
      (fun j => polyInS_pow (polyInS_sub h1S e.hD_inS) j)
  let hf_inS : ∀ i, f_S.coeff i ∈ S := polyInS_mul e.hN_inS hG_inS
  let hLcomp_inS : ∀ i, L_comp.coeff i ∈ S :=
    polyInS_sum (Finset.range (m + 1)) (fun n => C ((legPoly K n).eval u1K) * f_S ^ (2 * n))
      (fun n => polyInS_mul (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)))
  have hX_1mD : X ∣ (1 - e.D) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub,
      Polynomial.eval_one, e.hD0, sub_self]
  have hX_N : X ∣ e.N := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, e.hN0]
  have hX_f : X ∣ f_S := dvd_mul_of_dvd_left hX_N G_S
  have hDf_sub_N : X ^ (p + 1) ∣ e.D * f_S - e.N := by
    have hgeom : e.D * G_S = 1 - (1 - e.D) ^ (p + 1) := by
      have h1 : G_S * (1 - (1 - e.D)) = 1 - (1 - e.D) ^ (p + 1) := geom_sum_mul_neg (1 - e.D) (p + 1)
      have h2' : 1 - (1 - e.D) = e.D := by ring
      rw [h2', mul_comm] at h1
      exact h1
    have heq : e.D * f_S - e.N = -(e.N * (1 - e.D) ^ (p + 1)) := by
      calc e.D * f_S - e.N = e.N * (e.D * G_S) - e.N := by simp only [f_S]; ring
        _ = e.N * (1 - (1 - e.D) ^ (p + 1)) - e.N := by rw [hgeom]
        _ = -(e.N * (1 - e.D) ^ (p + 1)) := by ring
    rw [heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX_1mD (p + 1)) e.N)
  have hDf_sub_N_p : X ^ p ∣ e.D * f_S - e.N :=
    dvd_trans (pow_dvd_pow X (Nat.le_succ p)) hDf_sub_N
  have hf0 : f_S.eval 0 = 0 := by simp [f_S, e.hN0]
  have hf1 : f_S.coeff 1 = γ := by
    have hd2 : X ^ 2 ∣ e.D * f_S - e.N := dvd_trans (pow_dvd_pow X (by omega)) hDf_sub_N
    obtain ⟨q, hq⟩ := hd2
    have hc1 := congr_arg (fun r : K[X] => r.coeff 1) hq
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc1
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte] at hc1
    have hEq : (e.D * f_S).coeff 1 = e.N.coeff 1 := sub_eq_zero.mp hc1
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hEq
    simpa [Polynomial.coeff_zero_eq_eval_zero, e.hD0, hf0, e.hN1] using hEq
  -- Derivative congruence mod `X^p`
  set W : K[X] := Polynomial.derivative e.N * e.D - e.N * Polynomial.derivative e.D
  have hW_congr : X ^ p ∣ e.D ^ 2 * Polynomial.derivative f_S - W := by
    obtain ⟨Q, hQ⟩ := hDf_sub_N
    have hderiv_eq : Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
        Polynomial.derivative e.N =
        C ((p + 1 : ℕ) : K) * X ^ p * Q + X ^ (p + 1) * Polynomial.derivative Q := by
      have hd := congr_arg Polynomial.derivative hQ
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        Nat.add_sub_cancel] at hd
      exact hd
    have hdvd1 : X ^ p ∣ Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
        Polynomial.derivative e.N := by
      rw [hderiv_eq]
      exact dvd_add ⟨C ((p + 1 : ℕ) : K) * Q, by ring⟩
        ⟨X * Polynomial.derivative Q, by ring⟩
    have hid : e.D ^ 2 * Polynomial.derivative f_S - W =
        e.D * (Polynomial.derivative e.D * f_S + e.D * Polynomial.derivative f_S -
          Polynomial.derivative e.N) -
        Polynomial.derivative e.D * (e.D * f_S - e.N) := by simp only [W]; ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hDf_sub_N_p _)
  -- Curve congruences mod `X^p`
  have hPL2 : X ^ p ∣ P_K * L_K ^ 2 - 1 := by
    have h := legPoly_sq_mod_pow u1K m
    rw [← x1K_eq, hm_eq2] at h
    exact dvd_trans (pow_dvd_pow X (Nat.le_succ p)) h
  set Q_f : K[X] := 1 - C (2 * x1K) * f_S ^ 2 + f_S ^ 4
  have hQLcomp2 : X ^ p ∣ Q_f * L_comp ^ 2 - 1 := by
    obtain ⟨q, hq⟩ := hPL2
    have hcomp := congr_arg (Polynomial.aeval f_S) hq
    have haP : Polynomial.aeval f_S P_K = Q_f := by
      simp [P_K, Q_f]
    have haL : Polynomial.aeval f_S L_K = L_comp := by
      simp [L_K, L_comp, map_sum]
    simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, haP, haL] at hcomp
    rw [hcomp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_f p) _
  set R_ND : K[X] := e.D ^ 4 - C (2 * x1K) * e.N ^ 2 * e.D ^ 2 + e.N ^ 4
  have hD4Q_R : X ^ p ∣ e.D ^ 4 * Q_f - R_ND := by
    have hid : e.D ^ 4 * Q_f - R_ND =
        (e.D * f_S - e.N) * (-C (2 * x1K) * e.D ^ 2 * (e.D * f_S + e.N) +
          (e.D * f_S + e.N) * ((e.D * f_S) ^ 2 + e.N ^ 2)) := by
      simp only [Q_f, R_ND]; ring
    rw [hid]
    exact dvd_mul_of_dvd_left hDf_sub_N_p _
  -- Combine all 4 congruences with `e.hdiff`!
  have hsq_congr : X ^ p ∣ e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) := by
    have hW2 : X ^ p ∣ (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2 := by
      have hid : (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2 =
          (e.D ^ 2 * Polynomial.derivative f_S - W) * (e.D ^ 2 * Polynomial.derivative f_S + W) := by ring
      rw [hid]; exact dvd_mul_of_dvd_left hW_congr _
    have hid : e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) =
        ((e.D ^ 2 * Polynomial.derivative f_S) ^ 2 - W ^ 2) * L_comp ^ 2 * (P_K * L_K ^ 2) -
        (e.D ^ 2 * Polynomial.derivative f_S) ^ 2 * L_comp ^ 2 * (P_K * L_K ^ 2 - 1) -
        C (γ ^ 2) * (e.D ^ 4 * Q_f - R_ND) * L_comp ^ 2 * L_K ^ 2 +
        C (γ ^ 2) * e.D ^ 4 * (Q_f * L_comp ^ 2 - 1) * L_K ^ 2 := by
      have hdiff' : W ^ 2 * P_K = C (γ ^ 2) * R_ND := e.hdiff
      simp only [map_pow] at hdiff' ⊢
      linear_combination L_comp ^ 2 * L_K ^ 2 * hdiff'
    rw [hid]
    exact dvd_add
      (dvd_sub
        (dvd_sub
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hW2 _) _)
          (dvd_mul_of_dvd_right hPL2 _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD4Q_R _) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQLcomp2 _) _)
  -- Cancel the unit `e.D ^ 4 * (derivative f_S * L_comp + C γ * L_K)` mod `X ^ p`
  have hLK0 : L_K.eval 0 = 1 := by
    simp only [L_K, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp [legPoly_zero]
    · intro n _ hn; simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : 2 * n ≠ 0)]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have hLcomp0 : L_comp.eval 0 = 1 := by
    simp only [L_comp, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp [legPoly_zero]
    · intro n _ hn
      simp [Polynomial.eval_mul, Polynomial.eval_pow, hf0, zero_pow (by omega : 2 * n ≠ 0)]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have hH0 : (e.D ^ 4 * (Polynomial.derivative f_S * L_comp + C γ * L_K)).eval 0 ≠ 0 := by
    have hdf0 : (Polynomial.derivative f_S).eval 0 = γ := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp [hf1]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      e.hD0, hdf0, hLcomp0, hLK0, one_pow, mul_one, one_mul]
    intro h0
    have h2γ : (2 : K) * γ = 0 := by linear_combination h0
    have h2ne : (2 : K) ≠ 0 := by
      intro h; have := congr_arg Quad7.re h; simp at this
    exact hγ_ne ((mul_eq_zero.mp h2γ).resolve_left h2ne)
  have hlin_congr : X ^ p ∣ Polynomial.derivative f_S * L_comp - C γ * L_K := by
    refine X_pow_dvd_cancel_unit hH0 p ?_
    have hfac : e.D ^ 4 * (Polynomial.derivative f_S * L_comp + C γ * L_K) *
        (Polynomial.derivative f_S * L_comp - C γ * L_K) =
        e.D ^ 4 * ((Polynomial.derivative f_S * L_comp) ^ 2 - (C γ * L_K) ^ 2) := by ring
    rw [hfac]; exact hsq_congr
  -- Extract `.coeff (p - 1)` in `K` (hence in `S`)!
  have hcoeff_K : (Polynomial.derivative f_S * L_comp).coeff (p - 1) = γ * (legPoly K m).eval u1K := by
    obtain ⟨q, hq⟩ := hlin_congr
    have hc := congr_arg (fun r : K[X] => r.coeff (p - 1)) hq
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hc
    simp only [show ¬ (p ≤ p - 1) by omega, ↓reduceIte] at hc
    have heq := sub_eq_zero.mp hc
    rw [heq, Polynomial.coeff_C_mul]
    congr 1
    simp only [L_K, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m]
    · simp [show 2 * m = p - 1 by omega]
    · intro n _ hn; rw [if_neg (show p - 1 ≠ 2 * n by omega)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
  -- Part B: Map the exact `S`-equality via `φ : S →+* ZMod (p ^ 3)`!
  set N_R := mapPolyS φ e.N e.hN_inS
  set D_R := mapPolyS φ e.D e.hD_inS
  set f_R := mapPolyS φ f_S hf_inS
  set Lcomp_R := mapPolyS φ L_comp hLcomp_inS
  set ε_R := φ ⟨e.N.leadingCoeff, e.hN_inS e.N.natDegree⟩
  set γ_R := φ ⟨γ, hγ⟩
  set u_R := φ ⟨u1K, u1K_mem_S⟩
  have hmap_eq : (Polynomial.derivative f_R * Lcomp_R).coeff (p - 1) =
      γ_R * (legPoly (ZMod (p ^ 3)) m).eval u_R := by
    have hS : (⟨(Polynomial.derivative f_S * L_comp).coeff (p - 1),
        polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS (p - 1)⟩ : S) =
        ⟨γ, hγ⟩ * ⟨(legPoly K m).eval u1K, legPoly_eval_u1K_mem_S m⟩ :=
      Subtype.ext hcoeff_K
    have h1 := congr_arg φ hS
    have hL : φ ⟨(Polynomial.derivative f_S * L_comp).coeff (p - 1),
        polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS (p - 1)⟩ =
        (Polynomial.derivative f_R * Lcomp_R).coeff (p - 1) := by
      rw [← coeff_mapPolyS φ _ (polyInS_mul (polyInS_derivative hf_inS) hLcomp_inS) (p - 1),
        mapPolyS_mul φ (polyInS_derivative hf_inS) hLcomp_inS, mapPolyS_derivative φ hf_inS]
    have hR : φ (⟨γ, hγ⟩ * ⟨(legPoly K m).eval u1K, legPoly_eval_u1K_mem_S m⟩) =
        γ_R * (legPoly (ZMod (p ^ 3)) m).eval u_R := by
      rw [map_mul, map_legPoly_eval_u1K]
    exact hL.symm.trans (h1.trans hR)
  have hLcomp_R_eq : Lcomp_R =
      ∑ n ∈ Finset.range (m + 1), C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * f_R ^ (2 * n) := by
    change mapPolyS φ L_comp hLcomp_inS = _
    dsimp only [L_comp, hLcomp_inS]
    rw [mapPolyS_sum φ (Finset.range (m + 1)) _
      (fun n => polyInS_mul (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mapPolyS_mul φ (polyInS_C (legPoly_eval_u1K_mem_S n)) (polyInS_pow hf_inS (2 * n)),
      mapPolyS_C φ (legPoly_eval_u1K_mem_S n), mapPolyS_pow φ hf_inS (2 * n), map_legPoly_eval_u1K]
  -- Structure of `N_R` and `D_R` from Step 2 (`Nbar = C ε_p * X ^ p`, `Dbar = 1`)
  have hstep2 := (step2_mod_p hp h2_p hs_p hγ e hγ_p0).2 hdeg_p
  have hNbar_proj : N_R.map proj = C (proj ε_R) * X ^ p := by
    rw [map_mapPolyS, hproj_φ, hstep2.2]
    congr 1; congr 1
    rw [← RingHom.comp_apply, hproj_φ]
  have hDbar_proj : D_R.map proj = 1 := by
    rw [map_mapPolyS, hproj_φ]; exact hstep2.1
  have hNR_deg : N_R.natDegree ≤ p :=
    le_trans (mapPolyS_natDegree_le φ e.N e.hN_inS) (le_of_eq hdeg_p)
  have hNR_cp : N_R.coeff p = ε_R := by
    rw [coeff_mapPolyS]
    congr 1; apply Subtype.ext
    change e.N.coeff p = e.N.coeff e.N.natDegree
    rw [hdeg_p]
  have hNR_c0 : N_R.coeff 0 = 0 := by
    rw [coeff_mapPolyS]
    have h0S : (⟨e.N.coeff 0, e.hN_inS 0⟩ : S) = 0 :=
      Subtype.ext ((Polynomial.coeff_zero_eq_eval_zero e.N).trans e.hN0)
    rw [h0S, map_zero]
  have hDR_c0 : D_R.coeff 0 = 1 := by
    rw [coeff_mapPolyS]
    have h1S : (⟨e.D.coeff 0, e.hD_inS 0⟩ : S) = 1 :=
      Subtype.ext ((Polynomial.coeff_zero_eq_eval_zero e.D).trans e.hD0)
    rw [h1S, map_one]
  -- Extract `A` and `B` in `(ZMod (p^3))[X]` with `N_R = C ε_R * X^p + C p * A`, `D_R = 1 + C p * B`
  have hA_ex : ∃ A : (ZMod (p ^ 3))[X],
      N_R = C ε_R * X ^ p + C (p : ZMod (p ^ 3)) * A ∧ A.coeff 0 = 0 ∧ A.coeff p = 0 := by
    have hdvd : ∀ i : ℕ, (p : ZMod (p ^ 3)) ∣ (N_R - C ε_R * X ^ p).coeff i := fun i => by
      apply zmod_dvd_p_of_proj_eq_zero hp
      have h1 := congr_arg (fun r : (ZMod p)[X] => r.coeff i) hNbar_proj
      rw [Polynomial.coeff_map] at h1
      change proj ((N_R - C ε_R * X ^ p).coeff i) = 0
      rw [Polynomial.coeff_sub, map_sub, h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> simp
    choose q hq using hdvd
    let A : (ZMod (p ^ 3))[X] := ∑ i ∈ Finset.Ico 1 p, C (q i) * X ^ i
    have hA_coeff : ∀ i, A.coeff i = if i ∈ Finset.Ico 1 p then q i else 0 := fun i => by
      simp only [A, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    refine ⟨A, ?_, by rw [hA_coeff]; simp, by rw [hA_coeff]; simp⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      hA_coeff]
    by_cases hi0 : i = 0
    · subst hi0; simp [hNR_c0, show 0 ≠ p by omega]
    · by_cases hip : i = p
      · subst hip; simp [hNR_cp]
      · by_cases hilt : i < p
        · have hmem : i ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, hilt⟩
          rw [if_neg hip, mul_zero, zero_add, if_pos hmem, ← hq i, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hip, mul_zero, sub_zero]
        · have hgt : p < i := by omega
          have hnotmem : i ∉ Finset.Ico 1 p := by rw [Finset.mem_Ico]; omega
          rw [if_neg hip, mul_zero, zero_add, if_neg hnotmem, mul_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hNR_deg hgt)
  have hB_ex : ∃ B : (ZMod (p ^ 3))[X],
      D_R = 1 + C (p : ZMod (p ^ 3)) * B ∧ B.coeff 0 = 0 := by
    have hdvd : ∀ i : ℕ, (p : ZMod (p ^ 3)) ∣ (D_R - 1).coeff i := fun i => by
      apply zmod_dvd_p_of_proj_eq_zero hp
      have h1 := congr_arg (fun r : (ZMod p)[X] => r.coeff i) hDbar_proj
      rw [Polynomial.coeff_map] at h1
      change proj ((D_R - 1).coeff i) = 0
      rw [Polynomial.coeff_sub, map_sub, h1, Polynomial.coeff_one, Polynomial.coeff_one]
      split_ifs <;> simp
    choose r hr using hdvd
    let B : (ZMod (p ^ 3))[X] := ∑ i ∈ Finset.Ico 1 (D_R.natDegree + 1), C (r i) * X ^ i
    have hB_coeff : ∀ i, B.coeff i = if i ∈ Finset.Ico 1 (D_R.natDegree + 1) then r i else 0 := fun i => by
      simp only [B, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    refine ⟨B, ?_, by rw [hB_coeff]; simp⟩
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, hB_coeff]
    by_cases hi0 : i = 0
    · subst hi0; simp [hDR_c0]
    · by_cases hle : i ≤ D_R.natDegree
      · have hmem : i ∈ Finset.Ico 1 (D_R.natDegree + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [if_neg hi0, zero_add, if_pos hmem, ← hr i, Polynomial.coeff_sub,
          Polynomial.coeff_one, if_neg hi0, sub_zero]
      · have hnotmem : i ∉ Finset.Ico 1 (D_R.natDegree + 1) := by rw [Finset.mem_Ico]; omega
        rw [if_neg hi0, zero_add, if_neg hnotmem, mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨A, hNR_eq, hA0, hAp⟩ := hA_ex
  obtain ⟨B, hDR_eq, hB0⟩ := hB_ex
  have hp3_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 3)
  have hp_pow_zero : ∀ k : ℕ, 3 ≤ k → (p : ZMod (p ^ 3)) ^ k = 0 := fun k hk => by
    rw [show k = 3 + (k - 3) by omega, pow_add, hp3_zero, zero_mul]
  -- Simplify `f_R` using `(1 - D_R) ^ j = 0` for `j ≥ 3`
  have hfR_eq : f_R = N_R * (1 - C (p : ZMod (p ^ 3)) * B + C ((p : ZMod (p ^ 3)) ^ 2) * B ^ 2) := by
    have hmapf : f_R = N_R * ∑ j ∈ Finset.range (p + 1), (1 - D_R) ^ j := by
      change mapPolyS φ f_S hf_inS = _
      dsimp only [f_S, G_S, hf_inS, hG_inS]
      rw [mapPolyS_mul φ e.hN_inS hG_inS,
        mapPolyS_sum φ (Finset.range (p + 1)) _ (fun j => polyInS_pow (polyInS_sub h1S e.hD_inS) j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mapPolyS_pow φ (polyInS_sub h1S e.hD_inS) j, mapPolyS_sub φ h1S e.hD_inS,
        mapPolyS_one φ h1S]
    rw [hmapf]
    congr 1
    have h1mD : 1 - D_R = -(C (p : ZMod (p ^ 3)) * B) := by rw [hDR_eq]; ring
    have hpow3 : ∀ j : ℕ, 3 ≤ j → (1 - D_R) ^ j = 0 := fun j hj => by
      rw [h1mD, neg_pow, mul_pow, ← map_pow, hp_pow_zero j hj, map_zero, zero_mul, mul_zero]
    have hsum_eq : ∑ j ∈ Finset.range (p + 1), (1 - D_R) ^ j =
        ∑ j ∈ Finset.range 3, (1 - D_R) ^ j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj3
      rw [Finset.mem_range] at hj3
      exact hpow3 j (by omega)
    rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1mD]
    simp only [pow_zero, pow_one, neg_sq, mul_pow, ← map_pow]
    ring
  -- Express `f_R = C ε_R * X ^ p + C p * G` with `G.coeff 0 = 0`
  let G : (ZMod (p ^ 3))[X] :=
    A - C ε_R * X ^ p * B - C (p : ZMod (p ^ 3)) * A * B +
      C (p : ZMod (p ^ 3)) * C ε_R * X ^ p * B ^ 2 +
      C ((p : ZMod (p ^ 3)) ^ 2) * A * B ^ 2
  have hfR_G : f_R = C ε_R * X ^ p + C (p : ZMod (p ^ 3)) * G := by
    rw [hfR_eq, hNR_eq]
    simp only [G, map_pow]
    ring
  have hG0 : G.coeff 0 = 0 := by
    simp only [G, Polynomial.coeff_add, Polynomial.coeff_sub, hA0, Polynomial.mul_coeff_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ p by omega, ↓reduceIte,
      mul_zero, zero_mul, sub_zero, add_zero]
  have hfR0 : f_R.coeff 0 = 0 := by
    rw [hfR_G, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (show (0 : ℕ) ≠ p by omega), hG0, mul_zero, mul_zero, add_zero]
  have hfR1 : f_R.coeff 1 = γ_R := by
    rw [coeff_mapPolyS]
    congr 1; exact Subtype.ext hf1
  -- Term `n = 0`: `(derivative f_R).coeff (p - 1) = ε_R * p`
  have hterm0 : (Polynomial.derivative f_R).coeff (p - 1) = ε_R * (p : ZMod (p ^ 3)) := by
    have hp1_cast : ((p - 1 : ℕ) : ZMod (p ^ 3)) + 1 = (p : ZMod (p ^ 3)) := by
      have hnat : p - 1 + 1 = p := by omega
      have := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hnat
      simpa [Nat.cast_add] using this
    rw [Polynomial.coeff_derivative, show p - 1 + 1 = p by omega, hp1_cast,
      mul_comm, ← Polynomial.coeff_C_mul]
    have hpf : C (p : ZMod (p ^ 3)) * f_R =
        C ((p : ZMod (p ^ 3)) * ε_R) * X ^ p +
        C ((p : ZMod (p ^ 3)) ^ 2) * A -
        C ((p : ZMod (p ^ 3)) ^ 2 * ε_R) * (X ^ p * B) := by
      rw [hfR_G]
      simp only [G, map_mul, map_pow]
      have hCp3 : (C (p : ZMod (p ^ 3))) ^ 3 = 0 := by rw [← map_pow, hp3_zero, map_zero]
      linear_combination (-A * B + C ε_R * X ^ p * B ^ 2 + C (p : ZMod (p ^ 3)) * A * B ^ 2) * hCp3
    rw [hpf, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, hAp, Polynomial.coeff_X_pow_mul',
      if_pos (le_refl p), Nat.sub_self, hB0]
    ring
  -- Terms `1 ≤ n < m`: `(derivative f_R * f_R ^ (2 * n)).coeff (p - 1) = 0`
  have hterm_mid : ∀ n : ℕ, 1 ≤ n → n < m →
      (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1) = 0 := by
    intro n hn1 hnm
    have hfp : (f_R ^ (2 * n + 1)).coeff p = 0 := by
      rw [hfR_G, add_pow, finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have h3 : 3 ≤ 2 * n + 1 := by omega
        rw [Nat.sub_zero, pow_zero, one_mul, mul_pow, ← map_pow, hp_pow_zero (2 * n + 1) h3,
          map_zero, zero_mul, zero_mul, Polynomial.coeff_zero]
      · by_cases hk1 : k = 1
        · subst hk1
          have hsub : 2 * n + 1 - 1 = 2 * n := by omega
          rw [hsub, pow_one]
          have hrew : C ε_R * X ^ p * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n) *
              (((2 * n + 1).choose 1 : ℕ) : (ZMod (p ^ 3))[X]) =
              X ^ p * (C ε_R * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n) *
                (((2 * n + 1).choose 1 : ℕ) : (ZMod (p ^ 3))[X])) := by ring
          rw [hrew, Polynomial.coeff_X_pow_mul', if_pos (le_refl p), Nat.sub_self]
          simp only [Polynomial.mul_coeff_zero, poly_coeff_pow_zero, hG0,
            mul_zero, zero_pow (by omega : 2 * n ≠ 0), zero_mul]
        · have hk2 : 2 ≤ k := by omega
          have hrew : (C ε_R * X ^ p) ^ k * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n + 1 - k) *
              (((2 * n + 1).choose k : ℕ) : (ZMod (p ^ 3))[X]) =
              X ^ (p * k) * (C ε_R ^ k * (C (p : ZMod (p ^ 3)) * G) ^ (2 * n + 1 - k) *
                (((2 * n + 1).choose k : ℕ) : (ZMod (p ^ 3))[X])) := by
            rw [mul_pow, ← pow_mul]; ring
          rw [hrew, Polynomial.coeff_X_pow_mul', if_neg (by nlinarith)]
    have hderiv_pow : Polynomial.derivative (f_R ^ (2 * n + 1)) =
        C ((2 * n + 1 : ℕ) : ZMod (p ^ 3)) * (Polynomial.derivative f_R * f_R ^ (2 * n)) := by
      rw [Polynomial.derivative_pow, Nat.add_sub_cancel]; ring
    have hc := congr_arg (fun r : (ZMod (p ^ 3))[X] => r.coeff (p - 1)) hderiv_pow
    rw [Polynomial.coeff_derivative, show p - 1 + 1 = p by omega, hfp, zero_mul,
      Polynomial.coeff_C_mul] at hc
    have hcop : Nat.Coprime (2 * n + 1) (p ^ 3) := by
      refine Nat.Coprime.pow_right 3 ?_
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hu : ((2 * n + 1 : ℕ) : ZMod (p ^ 3)) * ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
      zmod_coprime_mul_inv hcop
    calc (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1)
        = ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ *
            (((2 * n + 1 : ℕ) : ZMod (p ^ 3)) *
              (Polynomial.derivative f_R * f_R ^ (2 * n)).coeff (p - 1)) := by
            rw [← mul_assoc, mul_comm _ ((2 * n + 1 : ℕ) : ZMod (p ^ 3)), hu, one_mul]
      _ = ((2 * n + 1 : ℕ) : ZMod (p ^ 3))⁻¹ * 0 := by rw [← hc]
      _ = 0 := mul_zero _
  -- Term `n = m` (`2 * m = p - 1`): `(derivative f_R * f_R ^ (p - 1)).coeff (p - 1) = γ_R ^ p = 0`
  have hterm_m : (Polynomial.derivative f_R * f_R ^ (2 * m)).coeff (p - 1) = 0 := by
    have hX_fR : X ∣ f_R := Polynomial.X_dvd_iff.mpr hfR0
    obtain ⟨h, hh⟩ := hX_fR
    have hh0 : h.coeff 0 = γ_R := by
      have h1 := congr_arg (fun r : (ZMod (p ^ 3))[X] => r.coeff 1) hh
      rw [hfR1, Polynomial.coeff_X_mul] at h1
      exact h1.symm
    have h2m : 2 * m = p - 1 := by omega
    rw [h2m, hh, mul_pow, mul_left_comm (Polynomial.derivative (X * h)) (X ^ (p - 1)) (h ^ (p - 1)),
      Polynomial.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self, Polynomial.mul_coeff_zero,
      poly_coeff_pow_zero, ← hh, Polynomial.coeff_derivative, Nat.cast_zero, zero_add, zero_add,
      mul_one, hfR1, hh0, ← pow_succ', show p - 1 + 1 = p by omega]
    obtain ⟨q, hq⟩ := zmod_dvd_p_of_proj_eq_zero hp γ_R hγ_mod_p
    rw [hq, mul_pow, hp_pow_zero p hp_ge3, zero_mul]
  -- Evaluate the sum in `hmap_eq`!
  dsimp only
  rw [← hmap_eq, hLcomp_R_eq, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp only [legPoly_zero, Polynomial.eval_one, map_one, mul_zero, pow_zero, mul_one]
    exact hterm0
  · intro n hn hn0
    rw [Finset.mem_range] at hn
    rw [show Polynomial.derivative f_R * (C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * f_R ^ (2 * n)) =
        C ((legPoly (ZMod (p ^ 3)) n).eval u_R) * (Polynomial.derivative f_R * f_R ^ (2 * n)) by ring,
      Polynomial.coeff_C_mul]
    by_cases hnm : n = m
    · subst hnm; rw [hterm_m, mul_zero]
    · rw [hterm_mid n (by omega) (by omega), mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))

/- #### 4.5 Final Split-Case Theorems matching `test_190969.lean` -/

/-- Main split-case congruence: for any prime `p ≠ 2, 7` with `IsSquare (-7 : ZMod p)`, there is
`s₀ : ZMod (p ^ 2)` with `s₀ ^ 2 = -7` such that `P_m(u₁)^2 = P_m(u₂)^2` in `ZMod (p ^ 2)`. -/
@[category API, AMS 11]
theorem split_legPoly_sq_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) :
    ∃ s₀ : ZMod (p ^ 2), s₀ ^ 2 = -7 ∧
      let m := (p - 1) / 2
      let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
      (legPoly (ZMod (p ^ 2)) m).eval ((1 - 3 * s₀) * inv32) ^ 2 =
        (legPoly (ZMod (p ^ 2)) m).eval ((1 + 3 * s₀) * inv32) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨aZ, bZ, hab_eq, haZ_ne, hbZ_ne, hparZ⟩ := split_prime_sum_sq hp hp2 hp7 hsq
  set a : ℕ := aZ.natAbs
  set b : ℕ := bZ.natAbs
  have hp_ab : p = a ^ 2 + 7 * b ^ 2 := by
    have hZ : (p : ℤ) = (a : ℤ) ^ 2 + 7 * (b : ℤ) ^ 2 := by
      have ha2 : (a : ℤ) ^ 2 = aZ ^ 2 := Int.natAbs_sq aZ
      have hb2 : (b : ℤ) ^ 2 = bZ ^ 2 := Int.natAbs_sq bZ
      linarith
    exact_mod_cast hZ
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr haZ_ne)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hbZ_ne)
  have hpar : (a + b) % 2 = 1 := by
    have h1 : ((a : ℤ) + (b : ℤ)) % 2 = (aZ + bZ) % 2 := by
      have ha : (a : ℤ) % 2 = aZ % 2 := by
        rcases Int.natAbs_eq aZ with h | h <;> omega
      have hb : (b : ℤ) % 2 = bZ % 2 := by
        rcases Int.natAbs_eq bZ with h | h <;> omega
      omega
    have h2 : ((a : ℤ) + (b : ℤ)) % 2 ≠ 0 := by rw [h1]; exact hparZ
    omega
  obtain ⟨ep, em, hdeg_prod⟩ := exists_split_reduced_endos hp_ab ha1 hb1 hpar
  obtain ⟨s_raw, hs_raw⟩ := exists_sqrt_neg7_mod_p3 hp hp2 hp7 hsq
  let proj := ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  let proj2 := ZMod.castHom (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (ZMod (p ^ 2))
  -- Align sign of `s0_3` so `a + b * proj s0_3 = 0` in `ZMod p`
  have hprod_p : ((a : ZMod p) + (b : ZMod p) * proj s_raw) *
      ((a : ZMod p) - (b : ZMod p) * proj s_raw) = 0 := by
    have hs_p : proj s_raw ^ 2 = -7 := by rw [← map_pow, hs_raw, map_neg, map_ofNat]
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hp_cast : (p : ZMod p) = (a : ZMod p) ^ 2 + 7 * (b : ZMod p) ^ 2 := by
      have h := congr_arg (Nat.cast (R := ZMod p)) hp_ab
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    calc ((a : ZMod p) + (b : ZMod p) * proj s_raw) * ((a : ZMod p) - (b : ZMod p) * proj s_raw)
        = (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 * proj s_raw ^ 2 := by ring
      _ = (a : ZMod p) ^ 2 + 7 * (b : ZMod p) ^ 2 := by rw [hs_p]; ring
      _ = 0 := by rw [← hp_cast, hp0]
  have hs0_ex : ∃ s0_3 : ZMod (p ^ 3), s0_3 ^ 2 = -7 ∧
      (a : ZMod p) + (b : ZMod p) * proj s0_3 = 0 := by
    rcases mul_eq_zero.mp hprod_p with h1 | h2
    · exact ⟨s_raw, hs_raw, h1⟩
    · refine ⟨-s_raw, by rw [neg_sq, hs_raw], ?_⟩
      rw [map_neg]; linear_combination h2
  obtain ⟨s0_3, hs0_3, hab_mod_p⟩ := hs0_ex
  have hinv2_3 : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := zmod_two_mul_inv hp hp2 3
  set inv2_3 : ZMod (p ^ 3) := (2 : ZMod (p ^ 3))⁻¹
  have hs_S : (Quad7.s : K) ∈ S := ⟨0, ⟨-1, 2⟩, by ext <;> simp [toK]⟩
  have hpi_S : (a : K) + (b : K) * Quad7.s ∈ S :=
    S.add_mem (S_natCast_mem a) (S.mul_mem (S_natCast_mem b) hs_S)
  have hpibar_S : (a : K) - (b : K) * Quad7.s ∈ S :=
    S.sub_mem (S_natCast_mem a) (S.mul_mem (S_natCast_mem b) hs_S)
  have hpi_ne : (a : K) + (b : K) * Quad7.s ≠ 0 := fun h0 => by
    have hre := congr_arg Quad7.re h0; simp [Quad7.s] at hre; omega
  have hpibar_ne : (a : K) - (b : K) * Quad7.s ≠ 0 := fun h0 => by
    have hre := congr_arg Quad7.re h0; simp [Quad7.s] at hre; omega
  -- Evaluate `φ_p` and `φ_m` on `a ± b*s`
  have eval_pi : ∀ {R : Type} [CommRing R] (i2 sR : R) (hi2 : 2 * i2 = 1) (hsR : sR ^ 2 = -7),
      evalS i2 sR hi2 hsR ⟨(a : K) + (b : K) * Quad7.s, hpi_S⟩ = (a : R) + (b : R) * sR := by
    intro R _ i2 sR hi2 hsR
    have hS : (⟨(a : K) + (b : K) * Quad7.s, hpi_S⟩ : S) =
        (a : S) + (b : S) * ⟨Quad7.s, hs_S⟩ := Subtype.ext rfl
    rw [hS, map_add, map_mul, map_natCast, map_natCast, evalS_s]
  have eval_pibar : ∀ {R : Type} [CommRing R] (i2 sR : R) (hi2 : 2 * i2 = 1) (hsR : sR ^ 2 = -7),
      evalS i2 sR hi2 hsR ⟨(a : K) - (b : K) * Quad7.s, hpibar_S⟩ = (a : R) - (b : R) * sR := by
    intro R _ i2 sR hi2 hsR
    have hS : (⟨(a : K) - (b : K) * Quad7.s, hpibar_S⟩ : S) =
        (a : S) - (b : S) * ⟨Quad7.s, hs_S⟩ := Subtype.ext rfl
    rw [hS, map_sub, map_mul, map_natCast, map_natCast, evalS_s]
  -- Step 2 gives `ep.N.natDegree ≥ p` and `em.N.natDegree ≥ p`, hence BOTH equal `p`!
  have h2_p : (2 : ZMod p) * proj inv2_3 = 1 := by
    rw [← map_ofNat proj 2, ← map_mul, hinv2_3, map_one]
  have hs_p : proj s0_3 ^ 2 = -7 := by rw [← map_pow, hs0_3, map_neg, map_ofNat]
  have hneg_s_p : (-proj s0_3) ^ 2 = -7 := by rw [neg_sq, hs_p]
  have hge_p : p ≤ ep.N.natDegree :=
    (step2_mod_p hp h2_p hs_p hpi_S ep (by rw [eval_pi]; exact hab_mod_p)).1
  have hge_m : p ≤ em.N.natDegree :=
    (step2_mod_p hp h2_p hneg_s_p hpibar_S em
      (by rw [eval_pibar]; linear_combination hab_mod_p)).1
  have hdeg_ep : ep.N.natDegree = p := by nlinarith
  have hdeg_em : em.N.natDegree = p := by nlinarith
  -- Step 3 for `(ep, s0_3)` and `(em, -s0_3)`!
  have hneg_s0_3 : (-s0_3) ^ 2 = -7 := by rw [neg_sq, hs0_3]
  have hcong_p := step3_mod_p3 hp hp2 hinv2_3 hs0_3 hpi_S hpi_ne ep hdeg_ep (by
    rw [eval_pi, map_add, map_mul, map_natCast, map_natCast]; exact hab_mod_p)
  have hcong_m := step3_mod_p3 hp hp2 hinv2_3 hneg_s0_3 hpibar_S hpibar_ne em hdeg_em (by
    rw [eval_pibar, map_sub, map_mul, map_neg, map_natCast, map_natCast]; linear_combination hab_mod_p)
  dsimp only at hcong_p hcong_m
  rw [eval_pi, evalS_u1K] at hcong_p
  rw [eval_pibar, evalS_u1K] at hcong_m
  -- Multiply both congruences by `a - b * s0_3`, since `(a - b*s0_3)*(a + b*s0_3) = p` in `ZMod (p^3)`!
  have hnorm3 : ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
      ((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) = (p : ZMod (p ^ 3)) := by
    have hp_cast : (p : ZMod (p ^ 3)) = (a : ZMod (p ^ 3)) ^ 2 + 7 * (b : ZMod (p ^ 3)) ^ 2 := by
      have h := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hp_ab
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    rw [hp_cast]
    linear_combination -(b : ZMod (p ^ 3)) ^ 2 * hs0_3
  set εp3 := evalS inv2_3 s0_3 hinv2_3 hs0_3 ⟨ep.N.leadingCoeff, ep.hN_inS ep.N.natDegree⟩
  set εm3 := evalS inv2_3 (-s0_3) hinv2_3 hneg_s0_3 ⟨em.N.leadingCoeff, em.hN_inS em.N.natDegree⟩
  have hεp_sq : εp3 ^ 2 = 1 := by
    have hS : (⟨ep.N.leadingCoeff, ep.hN_inS ep.N.natDegree⟩ : S) ^ 2 = 1 := Subtype.ext ep.hlc_sq
    rw [← map_pow, hS, map_one]
  have hεm_sq : εm3 ^ 2 = 1 := by
    have hS : (⟨em.N.leadingCoeff, em.hN_inS em.N.natDegree⟩ : S) ^ 2 = 1 := Subtype.ext em.hlc_sq
    rw [← map_pow, hS, map_one]
  set m := (p - 1) / 2
  have hp_mul_p : (p : ZMod (p ^ 3)) *
      (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5) =
      (p : ZMod (p ^ 3)) * (εp3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by
    calc (p : ZMod (p ^ 3)) * (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5)
        = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
            (((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) *
              (legPoly (ZMod (p ^ 3)) m).eval ((1 - 3 * s0_3) * inv2_3 ^ 5)) := by
          rw [← mul_assoc, hnorm3]
      _ = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) * (εp3 * (p : ZMod (p ^ 3))) := by
          rw [hcong_p]
      _ = (p : ZMod (p ^ 3)) * (εp3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by ring
  have hp_mul_m : (p : ZMod (p ^ 3)) *
      (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5) =
      (p : ZMod (p ^ 3)) * (εm3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by
    have hrew1 : (a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * -s0_3 =
        (a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3 := by ring
    have hrew2 : (1 - 3 * -s0_3) * inv2_3 ^ 5 = (1 + 3 * s0_3) * inv2_3 ^ 5 := by ring
    rw [hrew1, hrew2] at hcong_m
    calc (p : ZMod (p ^ 3)) * (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5)
        = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) *
            (((a : ZMod (p ^ 3)) + (b : ZMod (p ^ 3)) * s0_3) *
              (legPoly (ZMod (p ^ 3)) m).eval ((1 + 3 * s0_3) * inv2_3 ^ 5)) := by
          rw [← mul_assoc, hnorm3]
      _ = ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3) * (εm3 * (p : ZMod (p ^ 3))) := by
          rw [hcong_m]
      _ = (p : ZMod (p ^ 3)) * (εm3 * ((a : ZMod (p ^ 3)) - (b : ZMod (p ^ 3)) * s0_3)) := by ring
  -- Descend to `ZMod (p ^ 2)` via `zmod_cancel_p_to_sq`!
  have hdesc_p := zmod_cancel_p_to_sq hp hp_mul_p
  have hdesc_m := zmod_cancel_p_to_sq hp hp_mul_m
  -- Helper: `proj2 ((legPoly (ZMod (p^3)) m).eval x) = (legPoly (ZMod (p^2)) m).eval (proj2 x)`
  have hproj2_leg : ∀ x : ZMod (p ^ 3),
      proj2 ((legPoly (ZMod (p ^ 3)) m).eval x) = (legPoly (ZMod (p ^ 2)) m).eval (proj2 x) := by
    intro x
    unfold legPoly
    simp only [Polynomial.eval_finsetSum, map_sum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_X,
      map_mul, map_pow, map_neg, map_one, map_natCast]
  -- Check `proj2 (inv2_3 ^ 5) = (32 : ZMod (p ^ 2))⁻¹`
  have hinv32_eq : proj2 (inv2_3 ^ 5) = (32 : ZMod (p ^ 2))⁻¹ := by
    have hcop2 : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hcop32 : Nat.Coprime 32 (p ^ 2) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
      exact (hcop2.pow_left 5).pow_right 2
    have h32inv : (32 : ZMod (p ^ 2)) * (32 : ZMod (p ^ 2))⁻¹ = 1 := zmod_coprime_mul_inv hcop32
    have h32_proj : (32 : ZMod (p ^ 2)) * proj2 (inv2_3 ^ 5) = 1 := by
      have h25 : (32 : ZMod (p ^ 3)) * inv2_3 ^ 5 = 1 := by
        calc (32 : ZMod (p ^ 3)) * inv2_3 ^ 5 = ((2 : ZMod (p ^ 3)) * inv2_3) ^ 5 := by ring
          _ = 1 := by rw [hinv2_3, one_pow]
      have h := congr_arg proj2 h25
      simpa [map_mul, map_ofNat] using h
    calc proj2 (inv2_3 ^ 5)
        = (32 : ZMod (p ^ 2))⁻¹ * ((32 : ZMod (p ^ 2)) * proj2 (inv2_3 ^ 5)) := by
            rw [← mul_assoc, mul_comm _ (32 : ZMod (p ^ 2)), h32inv, one_mul]
      _ = (32 : ZMod (p ^ 2))⁻¹ := by rw [h32_proj, mul_one]
  refine ⟨proj2 s0_3, by rw [← map_pow, hs0_3, map_neg, map_ofNat], ?_⟩
  dsimp only
  rw [hproj2_leg, map_mul, map_sub, map_one, map_mul, map_ofNat, hinv32_eq] at hdesc_p
  rw [hproj2_leg, map_mul, map_add, map_one, map_mul, map_ofNat, hinv32_eq] at hdesc_m
  rw [hdesc_p, hdesc_m]
  simp only [map_mul, mul_pow, ← map_pow, hεp_sq, hεm_sq, map_one, one_mul]

/-- Direct corollary matching `test_190969.lean :: sMod_mul_s_eq_legPoly_sq_diff`:
if `Quad7.ofBase x * Quad7.s` equals the `Quad7 (ZMod (p ^ 2))` Legendre square difference,
then `x = 0` in `ZMod (p ^ 2)`. -/
@[category API, AMS 11]
theorem split_quad7_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7)
    (hsq : IsSquare (-7 : ZMod p)) {x : ZMod (p ^ 2)}
    (hx :
      let m := (p - 1) / 2
      let inv32 : ZMod (p ^ 2) := (32 : ZMod (p ^ 2))⁻¹
      let u₁ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, -3 * inv32⟩
      let u₂ : Quad7 (ZMod (p ^ 2)) := ⟨inv32, 3 * inv32⟩
      Quad7.ofBase x * Quad7.s =
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₁ ^ 2 -
        (legPoly (Quad7 (ZMod (p ^ 2))) m).eval u₂ ^ 2) :
    x = 0 := by
  obtain ⟨s₀, hs₀, hleg⟩ := split_legPoly_sq_eq hp hp2 hp7 hsq
  let ψ : Quad7 (ZMod (p ^ 2)) →+* ZMod (p ^ 2) :=
    { toFun := fun z => z.re + z.im * s₀
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [Quad7.mul_re, Quad7.mul_im]
        linear_combination -z.im * w.im * hs₀
      map_zero' := by simp
      map_add' := fun z w => by simp only [Quad7.add_re, Quad7.add_im]; ring }
  have hψ_leg : ∀ (n : ℕ) (u : Quad7 (ZMod (p ^ 2))),
      ψ ((legPoly (Quad7 (ZMod (p ^ 2))) n).eval u) = (legPoly (ZMod (p ^ 2)) n).eval (ψ u) := by
    intro n u
    unfold legPoly
    simp only [Polynomial.eval_finsetSum, map_sum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, Polynomial.eval_X,
      map_mul, map_pow, map_neg, map_one, map_natCast]
  have h1 := congr_arg ψ hx
  dsimp only at h1 hleg
  rw [map_sub, map_pow, map_pow, hψ_leg, hψ_leg] at h1
  have hu1 : ψ ⟨(32 : ZMod (p ^ 2))⁻¹, -3 * (32 : ZMod (p ^ 2))⁻¹⟩ =
      (1 - 3 * s₀) * (32 : ZMod (p ^ 2))⁻¹ := by
    simp only [ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  have hu2 : ψ ⟨(32 : ZMod (p ^ 2))⁻¹, 3 * (32 : ZMod (p ^ 2))⁻¹⟩ =
      (1 + 3 * s₀) * (32 : ZMod (p ^ 2))⁻¹ := by
    simp only [ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; ring
  have hlhs : ψ (Quad7.ofBase x * Quad7.s) = x * s₀ := by
    simp [ψ, Quad7.ofBase, Quad7.s]
  rw [hu1, hu2, hlhs, hleg, sub_self] at h1
  have h7x : (7 : ZMod (p ^ 2)) * x = 0 := by
    have h2 := congr_arg (· * s₀) h1
    rw [zero_mul, mul_assoc, ← sq, hs₀] at h2
    linear_combination -h2
  have hcop7 : Nat.Coprime 7 (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h7inv : (7 : ZMod (p ^ 2)) * (7 : ZMod (p ^ 2))⁻¹ = 1 := zmod_coprime_mul_inv hcop7
  calc x = (7 : ZMod (p ^ 2))⁻¹ * ((7 : ZMod (p ^ 2)) * x) := by
          rw [← mul_assoc, mul_comm _ (7 : ZMod (p ^ 2)), h7inv, one_mul]
    _ = 0 := by rw [h7x, mul_zero]

end Module4

end SplitCase

end Conjecture1Proof

/--
Conjecture: Let $S(p) := \sum_{k=0}^{p-1} a(4k) \binom{2k}{k}^3 / (-4096)^k$.
Then $S(p) \equiv 0 \pmod{p^2}$ for every odd prime $p$.
- _Zhi-Wei Sun_, Mar 13 2013
-/
@[category research solved, AMS 11]
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    sMod p 2 = 0 := by
  by_cases h3 : p = 3
  · subst h3; exact Conjecture1Proof.sMod_3
  by_cases h5 : p = 5
  · subst h5; exact Conjecture1Proof.sMod_5
  by_cases h7 : p = 7
  · subst h7; exact Conjecture1Proof.sMod_7
  by_cases hsq : IsSquare (-7 : ZMod p)
  · exact Conjecture1Proof.SplitCase.split_quad7_eq_zero hp hp2 h7 hsq
      (Conjecture1Proof.sMod_mul_s_eq_legPoly_sq_diff hp hp2)
  · exact Conjecture1Proof.sMod_inert hp hp2 h7 hsq

/--
Conjecture: Let $S(p) := \sum_{k=0}^{p-1} a(4k) \binom{2k}{k}^3 / (-4096)^k$.
Then $S(p) \equiv 0 \pmod{p^3}$ for any odd prime $p \equiv 1, 2, 4 \pmod 7$.
- _Zhi-Wei Sun_, Mar 13 2013
-/
@[category research open, AMS 11]
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h7 : p % 7 ∈ ({1, 2, 4} : Finset ℕ)) :
    sMod p 3 = 0 := by
  sorry

end OeisA190969
