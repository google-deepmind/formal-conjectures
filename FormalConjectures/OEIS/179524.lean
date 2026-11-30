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
# Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$

The sequence is defined by
$$a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2.$$

*References:*
- [A179524](https://oeis.org/A179524)
- Z.-W. Sun, "Open Conjectures on Congruences", arXiv preprint
  [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) [math.NT], 2009-2011.-/

@[expose] public section

namespace OeisA179524

/-- The sequence $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = -15 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = -143 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

/--
If $p$ is a prime with $p \equiv 1, 9 \pmod{20}$ and $p = x^2 + 5y^2$ with $x, y$ integers,
then $\sum_{k=0}^{p-1} a(k) \equiv 4x^2 - 2p \pmod{p^2}$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
@[category research open, AMS 11]
theorem conjecture1 (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20])
    (x y : ℤ) (h_sq : (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∑ k ∈ Finset.range p, a k ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  sorry

/--
If $p$ is a prime with $p \equiv 3, 7 \pmod{20}$ and $2p = x^2 + 5y^2$ with $x, y$ integers,
then $\sum_{k=0}^{p-1} a(k) \equiv 2x^2 - 2p \pmod{p^2}$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
@[category research open, AMS 11]
theorem conjecture2 (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (h_sq : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∑ k ∈ Finset.range p, a k ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  sorry

/- ### Section 1: The quadratic extension $R[s]/(s^2 - 5)$ and $(-5/p) = -1$ -/

private structure Quad5 (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace Quad5

variable {R S : Type*}

@[ext, category API, AMS 11]
private theorem ext' {x y : Quad5 R} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

section CommRing

variable [CommRing R]

private instance : Zero (Quad5 R) := ⟨⟨0, 0⟩⟩
private instance : One (Quad5 R) := ⟨⟨1, 0⟩⟩
private instance : Add (Quad5 R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg (Quad5 R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub (Quad5 R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul (Quad5 R) :=
  ⟨fun x y => ⟨x.re * y.re + 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance : NatCast (Quad5 R) := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast (Quad5 R) := ⟨fun z => ⟨z, 0⟩⟩

@[simp, category API, AMS 11] private theorem zero_re : (0 : Quad5 R).re = 0 := rfl
@[simp, category API, AMS 11] private theorem zero_im : (0 : Quad5 R).im = 0 := rfl
@[simp, category API, AMS 11] private theorem one_re : (1 : Quad5 R).re = 1 := rfl
@[simp, category API, AMS 11] private theorem one_im : (1 : Quad5 R).im = 0 := rfl
@[simp, category API, AMS 11] private theorem add_re (x y : Quad5 R) : (x + y).re = x.re + y.re := rfl
@[simp, category API, AMS 11] private theorem add_im (x y : Quad5 R) : (x + y).im = x.im + y.im := rfl
@[simp, category API, AMS 11] private theorem neg_re (x : Quad5 R) : (-x).re = -x.re := rfl
@[simp, category API, AMS 11] private theorem neg_im (x : Quad5 R) : (-x).im = -x.im := rfl
@[simp, category API, AMS 11] private theorem sub_re (x y : Quad5 R) : (x - y).re = x.re - y.re := rfl
@[simp, category API, AMS 11] private theorem sub_im (x y : Quad5 R) : (x - y).im = x.im - y.im := rfl
@[simp, category API, AMS 11] private theorem mul_re (x y : Quad5 R) :
    (x * y).re = x.re * y.re + 5 * x.im * y.im := rfl
@[simp, category API, AMS 11] private theorem mul_im (x y : Quad5 R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp, category API, AMS 11] private theorem natCast_re (n : ℕ) : (n : Quad5 R).re = n := rfl
@[simp, category API, AMS 11] private theorem natCast_im (n : ℕ) : (n : Quad5 R).im = 0 := rfl
@[simp, category API, AMS 11] private theorem intCast_re (z : ℤ) : (z : Quad5 R).re = z := rfl
@[simp, category API, AMS 11] private theorem intCast_im (z : ℤ) : (z : Quad5 R).im = 0 := rfl

private instance : CommRing (Quad5 R) where
  add_assoc a b c := by apply ext' <;> simp <;> ring
  zero_add a := by apply ext' <;> simp
  add_zero a := by apply ext' <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by apply ext' <;> simp <;> ring
  neg_add_cancel a := by apply ext' <;> simp
  sub_eq_add_neg a b := by apply ext' <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply ext' <;> simp <;> ring
  one_mul a := by apply ext' <;> simp
  mul_one a := by apply ext' <;> simp
  left_distrib a b c := by apply ext' <;> simp <;> ring
  right_distrib a b c := by apply ext' <;> simp <;> ring
  zero_mul a := by apply ext' <;> simp
  mul_zero a := by apply ext' <;> simp
  mul_comm a b := by apply ext' <;> simp <;> ring
  natCast_zero := by apply ext' <;> simp
  natCast_succ n := by apply ext' <;> simp
  intCast_ofNat n := by apply ext' <;> simp
  intCast_negSucc n := by apply ext' <;> simp

private def s : Quad5 R := ⟨0, 1⟩

@[simp, category API, AMS 11] private theorem s_re : (s : Quad5 R).re = 0 := rfl
@[simp, category API, AMS 11] private theorem s_im : (s : Quad5 R).im = 1 := rfl

@[category API, AMS 11]
private theorem s_sq : (s : Quad5 R) ^ 2 = 5 := by
  apply ext'
  · simp [sq]; rfl
  · simp [sq]; rfl

private def ofBase : R →+* Quad5 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := by apply ext' <;> simp
  map_zero' := rfl
  map_add' x y := by apply ext' <;> simp

@[simp, category API, AMS 11] private theorem ofBase_re (r : R) : (ofBase r).re = r := rfl
@[simp, category API, AMS 11] private theorem ofBase_im (r : R) : (ofBase r).im = 0 := rfl

@[category API, AMS 11]
private theorem ofBase_isUnit {r : R} (hr : IsUnit r) : IsUnit (ofBase r) :=
  hr.map ofBase

private def map [CommRing S] (f : R →+* S) : Quad5 R →+* Quad5 S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by apply ext' <;> simp
  map_mul' x y := by apply ext' <;> simp [map_ofNat]
  map_zero' := by apply ext' <;> simp
  map_add' x y := by apply ext' <;> simp

@[simp, category API, AMS 11] private theorem map_re [CommRing S] (f : R →+* S) (x : Quad5 R) :
    (map f x).re = f x.re := rfl
@[simp, category API, AMS 11] private theorem map_im [CommRing S] (f : R →+* S) (x : Quad5 R) :
    (map f x).im = f x.im := rfl

@[category API, AMS 11]
private theorem map_ofBase [CommRing S] (f : R →+* S) (r : R) :
    map f (ofBase r) = ofBase (f r) := by
  apply ext' <;> simp

@[category API, AMS 11]
private theorem map_s [CommRing S] (f : R →+* S) :
    map f (s : Quad5 R) = (s : Quad5 S) := by
  apply ext' <;> simp

private instance nontrivial_of_nontrivial [Nontrivial R] : Nontrivial (Quad5 R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨⟨a, 0⟩, ⟨b, 0⟩, fun h => hab (congrArg Quad5.re h)⟩⟩

private instance charP_of_charP (p : ℕ) [CharP R p] : CharP (Quad5 R) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : R) = 0 := by simpa using congrArg Quad5.re h
      exact (CharP.cast_eq_zero_iff R p n).mp hre
    · intro h
      apply ext'
      · simpa using (CharP.cast_eq_zero_iff R p n).mpr h
      · simp

end CommRing

private instance powerSeries_charP {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (PowerSeries R) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have h0 : (n : R) = 0 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
          congrArg (PowerSeries.coeff 0) h
      exact (CharP.cast_eq_zero_iff R p n).mp h0
    · intro h
      have h0 : (n : R) = 0 := (CharP.cast_eq_zero_iff R p n).mpr h
      rw [← map_natCast (PowerSeries.C (R := R)), h0, map_zero]

private def red (p : ℕ) : Quad5 (ZMod (p ^ 2)) →+* Quad5 (ZMod p) :=
  map (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))

@[category API, AMS 11]
private theorem zmod_castHom_eq_zero_mul (p : ℕ) (hp : p ≠ 0) {a b : ZMod (p ^ 2)}
    (ha : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) a = 0)
    (hb : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) b = 0) :
    a * b = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp⟩
  have hpa : p ∣ a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val] using ha
  have hpb : p ∣ b.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val] using hb
  have hp2 : p ^ 2 ∣ a.val * b.val := by
    simpa [sq] using mul_dvd_mul hpa hpb
  have h0 : ((a.val * b.val : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hp2
  simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h0

@[category API, AMS 11]
private theorem red_eq_zero_sq (p : ℕ) (hp : p ≠ 0) {x : Quad5 (ZMod (p ^ 2))}
    (hx : red p x = 0) : x ^ 2 = 0 := by
  have hre : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x.re = 0 := by
    simpa [red] using congrArg Quad5.re hx
  have him : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x.im = 0 := by
    simpa [red] using congrArg Quad5.im hx
  have hrr : x.re * x.re = 0 := zmod_castHom_eq_zero_mul p hp hre hre
  have hii : x.im * x.im = 0 := zmod_castHom_eq_zero_mul p hp him him
  have hri : x.re * x.im = 0 := zmod_castHom_eq_zero_mul p hp hre him
  have hir : x.im * x.re = 0 := zmod_castHom_eq_zero_mul p hp him hre
  apply ext'
  · simp [sq, hrr, mul_assoc, hii]
  · simp [sq, hri, hir]

end Quad5

@[category API, AMS 11]
private theorem p_mod_20_props {p : ℕ}
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    (p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) ∧
    11 ≤ p ∧ p % 2 = 1 ∧ p ≠ 2 ∧ p ≠ 5 := by
  have hm : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    rcases h_mod with h | h | h | h <;>
    · rw [Int.ModEq] at h
      omega
  refine ⟨hm, ?_, ?_, ?_, ?_⟩ <;> omega

@[category API, AMS 11]
private theorem legendre5_vals :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 1 = 1 ∧ legendreSym 5 2 = -1 ∧ legendreSym 5 3 = -1 ∧ legendreSym 5 4 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact legendreSym.at_one 5
  · rw [legendreSym.at_two (by decide)]; decide
  · have h3 : (3 : ℤ) = (-1) * 2 + 5 := by norm_num
    rw [show legendreSym 5 3 = legendreSym 5 (-2) by
      rw [legendreSym.mod 5 3, legendreSym.mod 5 (-2)]; rfl]
    rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul,
      legendreSym.at_neg_one (by decide), legendreSym.at_two (by decide)]
    decide
  · rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact legendreSym.sq_one 5 (a := 2) (by decide +revert)

@[category API, AMS 11]
private theorem neg_five_pow_half_eq_neg_one {p : ℕ} (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ((-5 : ZMod p)) ^ (p / 2) = -1 := by
  have ⟨hm, _, _, hp2, hp5⟩ := p_mod_20_props h_mod
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (legendreSym p (-5) : ZMod p) = ((-5 : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow p (-5)
  have hmul : legendreSym p (-5) = legendreSym p (-1) * legendreSym p 5 := by
    rw [show (-5 : ℤ) = (-1) * 5 by norm_num, legendreSym.mul]
  have hneg1 : legendreSym p (-1) = ZMod.χ₄ p := legendreSym.at_neg_one hp2
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ⟨hl1, hl2, hl3, hl4⟩ := legendre5_vals
  have h5 : legendreSym p 5 = legendreSym 5 p := by
    have hrec := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
    have h5mod : (5 : ℕ) / 2 = 2 := by decide
    rw [h5mod] at hrec
    have heven : (-1 : ℤ) ^ (p / 2 * 2) = 1 := by
      rw [mul_comm, pow_mul]; norm_num
    rw [heven] at hrec
    have hrec' : legendreSym 5 p * legendreSym p 5 = 1 := by simpa using hrec
    have hcases := legendreSym.eq_one_or_neg_one (p := 5) (a := (p : ℤ)) (by
      intro h0
      have hdvd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp (by simpa using h0)
      omega)
    rcases hcases with h1 | hm1
    · rw [h1] at hrec' ⊢; linarith
    · rw [hm1] at hrec' ⊢; linarith
  have hval : legendreSym p (-5) = -1 := by
    rw [hmul, hneg1, h5]
    rcases hm with h | h | h | h
    · have hp4 : p % 4 = 3 := by omega
      have hχ : ZMod.χ₄ p = -1 := ZMod.χ₄_nat_three_mod_four hp4
      have hl5 : legendreSym 5 p = 1 := by
        rw [legendreSym.mod 5 p, show (p : ℤ) % (5 : ℕ) = 1 by omega]; exact hl1
      rw [hχ, hl5]; norm_num
    · have hp4 : p % 4 = 1 := by omega
      have hχ : ZMod.χ₄ p = 1 := ZMod.χ₄_nat_one_mod_four hp4
      have hl5 : legendreSym 5 p = -1 := by
        rw [legendreSym.mod 5 p, show (p : ℤ) % (5 : ℕ) = 3 by omega]; exact hl3
      rw [hχ, hl5]; norm_num
    · have hp4 : p % 4 = 1 := by omega
      have hχ : ZMod.χ₄ p = 1 := ZMod.χ₄_nat_one_mod_four hp4
      have hl5 : legendreSym 5 p = -1 := by
        rw [legendreSym.mod 5 p, show (p : ℤ) % (5 : ℕ) = 2 by omega]; exact hl2
      rw [hχ, hl5]; norm_num
    · have hp4 : p % 4 = 3 := by omega
      have hχ : ZMod.χ₄ p = -1 := ZMod.χ₄_nat_three_mod_four hp4
      have hl5 : legendreSym 5 p = 1 := by
        rw [legendreSym.mod 5 p, show (p : ℤ) % (5 : ℕ) = 4 by omega]; exact hl4
      rw [hχ, hl5]; norm_num
  rw [hval] at hpow
  simpa using hpow.symm

/- ### Section 2: Formal power series endomorphism proof of $F_{21}(w) = 0$ in $\mathrm{Quad5}(\mathbb{F}_p)$ -/

section Endomorphism

@[category API, AMS 11]
private theorem endomorphism_ring_id {A : Type*} [CommRing A]
    (x s f N M P dN dM dP D : A) (hs : s ^ 2 = 5)
    (hf : f = x * (x ^ 2 + 4 * x + (2 + s)))
    (hN : N = x ^ 2 + (5 + s) * x + (5 + 2 * s))
    (hM : M = 5 * x ^ 2 + (5 + 5 * s) * x + (5 + 2 * s))
    (hP : P = -5 * x * N ^ 2)
    (hdN : dN = 2 * x + (5 + s))
    (hdM : dM = 10 * x + (5 + 5 * s))
    (hdP : dP = -5 * N ^ 2 - 10 * x * N * dN)
    (hD : D = dP * M - 2 * P * dM) :
    -5 * (P ^ 3 + 4 * P ^ 2 * M ^ 2 + (2 + s) * P * M ^ 4) = D ^ 2 * f := by
  subst hf hD hdP hdM hdN hP hM hN
  have hs3 : s ^ 3 = 5 * s := by
    calc s ^ 3 = s ^ 2 * s := by ring
      _ = 5 * s := by rw [hs]
  have hs4 : s ^ 4 = 25 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hs]; norm_num
  have hs5 : s ^ 5 = 25 * s := by
    calc s ^ 5 = s ^ 4 * s := by ring
      _ = 25 * s := by rw [hs4]
  have hs6 : s ^ 6 = 125 := by
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = 125 := by rw [hs]; norm_num
  have hs7 : s ^ 7 = 125 * s := by
    calc s ^ 7 = s ^ 6 * s := by ring
      _ = 125 * s := by rw [hs6]
  ring_nf
  simp only [hs, hs3, hs4, hs5, hs6, hs7]
  ring

@[category API, AMS 11]
private theorem coeff_p_sub_one_f_pow_eq_zero {p : ℕ} (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    PowerSeries.coeff (p - 1)
      ((PowerSeries.X *
        (PowerSeries.X ^ 2 + 4 * PowerSeries.X +
          PowerSeries.C (2 + (Quad5.s : Quad5 (ZMod p))))) ^ (p / 2)) = 0 := by
  have ⟨_, hp11, _, _, _⟩ := p_mod_20_props h_mod
  have : Fact p.Prime := ⟨hp⟩
  set m := p / 2
  have h2m1 : 2 * m + 1 = p := by omega
  set d := PowerSeries.derivative (Quad5 (ZMod p))
  set s : Quad5 (ZMod p) := Quad5.s
  set f : PowerSeries (Quad5 (ZMod p)) :=
    PowerSeries.X * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + PowerSeries.C (2 + s))
  set N : PowerSeries (Quad5 (ZMod p)) :=
    PowerSeries.X ^ 2 + PowerSeries.C (5 + s) * PowerSeries.X + PowerSeries.C (5 + 2 * s)
  set M : PowerSeries (Quad5 (ZMod p)) :=
    5 * PowerSeries.X ^ 2 + PowerSeries.C (5 + 5 * s) * PowerSeries.X + PowerSeries.C (5 + 2 * s)
  set P : PowerSeries (Quad5 (ZMod p)) := -5 * PowerSeries.X * N ^ 2
  set D : PowerSeries (Quad5 (ZMod p)) := d P * M - 2 * P * d M
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
    have : p ≤ 5 := Nat.le_of_dvd (by decide) this
    omega
  have h5unit : IsUnit (5 : Quad5 (ZMod p)) := by
    have : (5 : Quad5 (ZMod p)) = Quad5.ofBase (5 : ZMod p) := by
      rw [map_ofNat]
    rw [this]
    exact Quad5.ofBase_isUnit (isUnit_iff_ne_zero.mpr h5ne)
  have hM0 : PowerSeries.constantCoeff M = 5 + 2 * s := by
    simp only [M, map_add, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C]
    ring
  have hM0_unit : IsUnit (PowerSeries.constantCoeff M) := by
    rw [hM0]
    have hprod : (5 + 2 * s) * (5 - 2 * s) = (5 : Quad5 (ZMod p)) := by
      have : (5 + 2 * s) * (5 - 2 * s) = 25 - 4 * s ^ 2 := by ring
      rw [this, Quad5.s_sq]; norm_num
    obtain ⟨u5, hu5⟩ := h5unit
    refine isUnit_iff_exists_inv.mpr ⟨(5 - 2 * s) * ↑u5⁻¹, ?_⟩
    rw [← mul_assoc, hprod, ← hu5, u5.mul_inv]
  have hMunit : IsUnit M := PowerSeries.isUnit_iff_constantCoeff.mpr hM0_unit
  obtain ⟨uM, huM⟩ := hMunit
  set Minv : PowerSeries (Quad5 (ZMod p)) := ↑uM⁻¹
  have hM_Minv : M * Minv = 1 := by
    rw [← huM]; exact uM.mul_inv
  have hMinv_M : Minv * M = 1 := by rw [mul_comm, hM_Minv]
  set ψ : PowerSeries (Quad5 (ZMod p)) := -5 * N ^ 2 * Minv ^ 2
  set φ : PowerSeries (Quad5 (ZMod p)) := PowerSeries.X * ψ
  have hφ_eq : φ = P * Minv ^ 2 := by
    simp only [φ, ψ, P]; ring
  have hφM2 : φ * M ^ 2 = P := by
    rw [hφ_eq]
    calc P * Minv ^ 2 * M ^ 2 = P * (Minv * M) ^ 2 := by ring
      _ = P := by rw [hMinv_M]; ring
  have hdφ_eq : d φ = D * Minv ^ 3 := by
    have hd1 : d (φ * M ^ 2) = d P := congrArg d hφM2
    rw [Derivation.leibniz] at hd1
    have hM2d : d (M ^ 2) = 2 * M * d M := by
      rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [hM2d] at hd1
    simp only [smul_eq_mul] at hd1
    have hleib : d φ * M ^ 2 + φ * (2 * M * d M) = d P := by linear_combination hd1
    have hD_eq : D = d φ * M ^ 3 := by
      calc D = d P * M - 2 * P * d M := rfl
        _ = (d φ * M ^ 2 + φ * (2 * M * d M)) * M - 2 * (φ * M ^ 2) * d M := by
            rw [hleib, hφM2]
        _ = d φ * M ^ 3 := by ring
    calc d φ = d φ * (M * Minv) ^ 3 := by rw [hM_Minv]; ring
      _ = (d φ * M ^ 3) * Minv ^ 3 := by ring
      _ = D * Minv ^ 3 := by rw [hD_eq]
  have hψ0_unit : IsUnit (PowerSeries.constantCoeff ψ) := by
    have hN0 : PowerSeries.constantCoeff N = 5 + 2 * s := by
      simp only [N, map_add, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C]
      ring
    have hMinv0 : PowerSeries.constantCoeff M * PowerSeries.constantCoeff Minv = 1 := by
      rw [← map_mul, hM_Minv, map_one]
    have hψ0 : PowerSeries.constantCoeff ψ = -5 := by
      have : PowerSeries.constantCoeff ψ =
          -5 * (PowerSeries.constantCoeff N * PowerSeries.constantCoeff Minv) ^ 2 := by
        simp only [ψ, map_mul, map_neg, map_pow, map_ofNat]
        ring
      rw [this, hN0, ← hM0, hMinv0]
      ring
    rw [hψ0]
    exact h5unit.neg
  have hψunit : IsUnit ψ := PowerSeries.isUnit_iff_constantCoeff.mpr hψ0_unit
  obtain ⟨uψ, huψ⟩ := hψunit
  set ψinv : PowerSeries (Quad5 (ZMod p)) := ↑uψ⁻¹
  have hψ_ψinv : ψ * ψinv = 1 := by
    rw [← huψ]; exact uψ.mul_inv
  have hψinv_ψ : ψinv * ψ = 1 := by rw [mul_comm, hψ_ψinv]
  have hd5 : d 5 = 0 := by
    rw [show (5 : PowerSeries (Quad5 (ZMod p))) = PowerSeries.C 5 by rw [map_ofNat]]
    exact PowerSeries.derivative_C
  have hpoly : -5 * (P ^ 3 + 4 * P ^ 2 * M ^ 2 + PowerSeries.C (2 + s) * P * M ^ 4) = D ^ 2 * f := by
    have hdN : d N = 2 * PowerSeries.X + PowerSeries.C (5 + s) := by
      simp only [N, d, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        PowerSeries.derivative_X, PowerSeries.derivative_C, smul_eq_mul, nsmul_eq_mul,
        mul_one, mul_zero, add_zero, Nat.cast_ofNat]
      ring
    have hdM : d M = 10 * PowerSeries.X + PowerSeries.C (5 + 5 * s) := by
      simp only [M, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        hd5, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat]
      simp only [d, PowerSeries.derivative_X, PowerSeries.derivative_C]
      ring
    have hdP : d P = -5 * N ^ 2 - 10 * PowerSeries.X * N * d N := by
      have h5X : d (-5 * PowerSeries.X) = -5 := by
        rw [Derivation.leibniz, map_neg, hd5]
        simp only [d, PowerSeries.derivative_X, smul_eq_mul]
        ring
      have h1 : d P = d (-5 * PowerSeries.X) * N ^ 2 + (-5 * PowerSeries.X) * d (N ^ 2) := by
        simp only [P, Derivation.leibniz, smul_eq_mul]; ring
      have hN2 : d (N ^ 2) = 2 * N * d N := by
        rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
      rw [h1, h5X, hN2]; ring
    have hCs2 : (PowerSeries.C s) ^ 2 = 5 := by rw [← map_pow, Quad5.s_sq, map_ofNat]
    have hC1 : PowerSeries.C (2 + s) = 2 + PowerSeries.C s := by
      rw [map_add, map_ofNat]
    have hC2 : PowerSeries.C (5 + s) = 5 + PowerSeries.C s := by
      rw [map_add, map_ofNat]
    have hC3 : PowerSeries.C (5 + 2 * s) = 5 + 2 * PowerSeries.C s := by
      rw [map_add, map_mul, map_ofNat, map_ofNat]
    have hC4 : PowerSeries.C (5 + 5 * s) = 5 + 5 * PowerSeries.C s := by
      rw [map_add, map_mul, map_ofNat]
    have hring := endomorphism_ring_id PowerSeries.X (PowerSeries.C s) f N M P (d N) (d M) (d P) D
      hCs2
      (by simp only [f, hC1])
      (by simp only [N, hC2, hC3])
      (by simp only [M, hC4, hC3])
      rfl
      (by rw [hdN, hC2])
      (by rw [hdM, hC4])
      hdP
      rfl
    rw [hC1]
    exact hring
  have h_ode : -5 * (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ) = d φ ^ 2 * f := by
    have hmul6 := congrArg (· * Minv ^ 6) hpoly
    calc -5 * (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ)
        = -5 * ((P * Minv ^ 2) ^ 3 + 4 * (P * Minv ^ 2) ^ 2 * (M * Minv) ^ 2 +
            PowerSeries.C (2 + s) * (P * Minv ^ 2) * (M * Minv) ^ 4) := by
          rw [hφ_eq, hM_Minv]; ring
      _ = (-5 * (P ^ 3 + 4 * P ^ 2 * M ^ 2 + PowerSeries.C (2 + s) * P * M ^ 4)) * Minv ^ 6 := by ring
      _ = (D ^ 2 * f) * Minv ^ 6 := hmul6
      _ = (D * Minv ^ 3) ^ 2 * f := by ring
      _ = d φ ^ 2 * f := by rw [← hdφ_eq]
  have h_main :
      (-5 : PowerSeries (Quad5 (ZMod p))) ^ m *
        (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ) ^ m * (ψinv ^ p * d φ) =
      (d φ * ψinv) ^ p * f ^ m := by
    have hm_pow := congrArg (· ^ m) h_ode
    rw [mul_pow (-5), mul_pow (d φ ^ 2), ← pow_mul] at hm_pow
    have h2 : (-5 : PowerSeries (Quad5 (ZMod p))) ^ m *
        (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ) ^ m * (ψinv ^ p * d φ) =
        (d φ ^ (2 * m) * f ^ m) * (ψinv ^ p * d φ) := by
      rw [hm_pow]
    rw [h2]
    calc d φ ^ (2 * m) * f ^ m * (ψinv ^ p * d φ)
        = (d φ ^ (2 * m + 1) * ψinv ^ p) * f ^ m := by ring
      _ = (d φ * ψinv) ^ p * f ^ m := by rw [h2m1, ← mul_pow (d φ) ψinv p]
  have hdφ_expand : d φ = ψ + PowerSeries.X * d ψ := by
    simp only [φ, d, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, mul_one]
    ring
  have hdφ_ψinv : d φ * ψinv = 1 + PowerSeries.X * (d ψ * ψinv) := by
    rw [hdφ_expand, add_mul, hψ_ψinv]; ring
  have hRHS_coeff :
      PowerSeries.coeff (p - 1) ((d φ * ψinv) ^ p * f ^ m) =
      PowerSeries.coeff (p - 1) (f ^ m) := by
    rw [hdφ_ψinv, add_pow_char, one_pow, mul_pow, add_mul, one_mul, map_add]
    have hzero : PowerSeries.coeff (p - 1) (PowerSeries.X ^ p * (d ψ * ψinv) ^ p * f ^ m) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ p ≤ p - 1 by omega]
    rw [hzero, add_zero]
  set fp : Polynomial (Quad5 (ZMod p)) :=
    Polynomial.X * (Polynomial.X ^ 2 + 4 * Polynomial.X + Polynomial.C (2 + s))
  have hfp_eval_X : Polynomial.aeval (PowerSeries.X : PowerSeries (Quad5 (ZMod p))) (fp ^ m) = f ^ m := by
    simp only [map_pow, fp, map_mul, map_add, map_ofNat, Polynomial.aeval_X,
      Polynomial.aeval_C, PowerSeries.algebraMap_eq, f]
  have hfp_eval_φ : Polynomial.aeval φ (fp ^ m) = (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ) ^ m := by
    simp only [map_pow, fp, map_mul, map_add, map_ofNat, Polynomial.aeval_X,
      Polynomial.aeval_C, PowerSeries.algebraMap_eq]
    ring
  have hdeg : (fp ^ m).natDegree < 3 * m + 1 := by
    have hfp_deg : fp.natDegree ≤ 3 := by
      have h1 : (Polynomial.X ^ 2 + 4 * Polynomial.X + Polynomial.C (2 + s) :
          Polynomial (Quad5 (ZMod p))).natDegree ≤ 2 := by
        compute_degree!
      calc fp.natDegree ≤ Polynomial.X.natDegree +
            (Polynomial.X ^ 2 + 4 * Polynomial.X + Polynomial.C (2 + s) :
              Polynomial (Quad5 (ZMod p))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 := by rw [Polynomial.natDegree_X]; omega
        _ = 3 := by norm_num
    have hpow_deg := Polynomial.natDegree_pow_le (p := fp) (n := m)
    have hmul : m * fp.natDegree ≤ m * 3 := Nat.mul_le_mul_left m hfp_deg
    omega
  have hsum_poly : fp ^ m = ∑ k ∈ Finset.range (3 * m + 1),
      Polynomial.C ((fp ^ m).coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' (fp ^ m) hdeg
  have hcoeff_match : ∀ k, PowerSeries.coeff k (f ^ m) = (fp ^ m).coeff k := by
    intro k
    have h1 : PowerSeries.coeff k (f ^ m) =
        ∑ i ∈ Finset.range (3 * m + 1),
          PowerSeries.coeff k (PowerSeries.C ((fp ^ m).coeff i) * PowerSeries.X ^ i) := by
      rw [← hfp_eval_X]
      conv_lhs => rw [hsum_poly]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, PowerSeries.algebraMap_eq]
    rw [h1]
    have h2 : ∀ i ∈ Finset.range (3 * m + 1),
        PowerSeries.coeff k (PowerSeries.C ((fp ^ m).coeff i) * PowerSeries.X ^ i) =
        if k = i then (fp ^ m).coeff i else 0 := by
      intro i _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
    by_cases hk : k ∈ Finset.range (3 * m + 1)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range, not_lt] at hk
      omega
  have hterm : ∀ k, PowerSeries.coeff (p - 1) (φ ^ k * (ψinv ^ p * d φ)) =
      if k = p - 1 then 1 else 0 := by
    intro k
    have hrewrite : φ ^ k * (ψinv ^ p * d φ) = PowerSeries.X ^ k * (ψ ^ k * ψinv ^ p * d φ) := by
      simp only [φ, mul_pow]; ring
    rw [hrewrite]
    by_cases hk_ge : p ≤ k
    · have hne : k ≠ p - 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [PowerSeries.coeff_X_pow_mul']
      simp [show ¬ k ≤ p - 1 by omega]
    · by_cases hk_eq : k = p - 1
      · subst hk_eq
        simp only [↓reduceIte]
        rw [PowerSeries.coeff_X_pow_mul']
        simp only [le_refl, ↓reduceIte, Nat.sub_self]
        have hsimpl : ψ ^ (p - 1) * ψinv ^ p * d φ = 1 + PowerSeries.X * (d ψ * ψinv) := by
          have hp_split : ψinv ^ p = ψinv ^ (p - 1) * ψinv := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
          rw [hp_split]
          calc ψ ^ (p - 1) * (ψinv ^ (p - 1) * ψinv) * d φ
              = (ψ * ψinv) ^ (p - 1) * (d φ * ψinv) := by ring
            _ = d φ * ψinv := by rw [hψ_ψinv, one_pow, one_mul]
            _ = 1 + PowerSeries.X * (d ψ * ψinv) := hdφ_ψinv
        rw [hsimpl]
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, add_zero]
      · simp only [hk_eq, ↓reduceIte]
        have hk_lt : k < p - 1 := by omega
        set r := p - 1 - k with hr_def
        have hr_pos : 1 ≤ r := by omega
        have hr_lt : r < p := by omega
        rw [PowerSeries.coeff_X_pow_mul']
        simp only [show k ≤ p - 1 by omega, ↓reduceIte, ← hr_def]
        set g : PowerSeries (Quad5 (ZMod p)) := ψinv ^ r
        have hdψinv : d ψinv = - ψinv ^ 2 * d ψ := by
          have h1 : d (ψ * ψinv) = 0 := by rw [hψ_ψinv, Derivation.map_one_eq_zero]
          rw [Derivation.leibniz] at h1
          simp only [smul_eq_mul] at h1
          have h2 : ψ * d ψinv = - (ψinv * d ψ) := by
            linear_combination h1
          calc d ψinv = (ψinv * ψ) * d ψinv := by rw [hψinv_ψ, one_mul]
            _ = ψinv * (ψ * d ψinv) := by ring
            _ = ψinv * (-(ψinv * d ψ)) := by rw [h2]
            _ = -ψinv ^ 2 * d ψ := by ring
        have hdg : d g = - (r : PowerSeries (Quad5 (ZMod p))) * ψinv ^ (r + 1) * d ψ := by
          have hpow : d (ψinv ^ r) =
              (r : PowerSeries (Quad5 (ZMod p))) * ψinv ^ (r - 1) * d ψinv := by
            rw [Derivation.leibniz_pow]
            simp only [nsmul_eq_mul]
            ring
          rw [hpow, hdψinv]
          have hr1 : r - 1 + 2 = r + 1 := by omega
          calc (r : PowerSeries (Quad5 (ZMod p))) * ψinv ^ (r - 1) * (-ψinv ^ 2 * d ψ)
              = -(r : PowerSeries (Quad5 (ZMod p))) * (ψinv ^ (r - 1) * ψinv ^ 2) * d ψ := by ring
            _ = -(r : PowerSeries (Quad5 (ZMod p))) * ψinv ^ (r + 1) * d ψ := by rw [← pow_add, hr1]
        have hsimp : (r : PowerSeries (Quad5 (ZMod p))) * (ψ ^ k * ψinv ^ p * d φ) =
            (r : PowerSeries (Quad5 (ZMod p))) * g - PowerSeries.X * d g := by
          have hpow_p : ψinv ^ p = ψinv ^ k * ψinv ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          have hcancel : ψ ^ k * ψinv ^ p = ψinv ^ (r + 1) := by
            rw [hpow_p]
            calc ψ ^ k * (ψinv ^ k * ψinv ^ (r + 1)) = (ψ * ψinv) ^ k * ψinv ^ (r + 1) := by ring
              _ = ψinv ^ (r + 1) := by rw [hψ_ψinv, one_pow, one_mul]
          rw [hcancel, hdφ_expand, hdg]
          have hψinv_r1 : ψinv ^ (r + 1) * ψ = g := by
            calc ψinv ^ (r + 1) * ψ = ψinv ^ r * (ψinv * ψ) := by ring
              _ = g := by rw [hψinv_ψ, mul_one]
          calc (r : PowerSeries (Quad5 (ZMod p))) * (ψinv ^ (r + 1) * (ψ + PowerSeries.X * d ψ))
              = (r : PowerSeries (Quad5 (ZMod p))) * (ψinv ^ (r + 1) * ψ) +
                (r : PowerSeries (Quad5 (ZMod p))) * PowerSeries.X * ψinv ^ (r + 1) * d ψ := by ring
            _ = (r : PowerSeries (Quad5 (ZMod p))) * g -
                PowerSeries.X * (-(r : PowerSeries (Quad5 (ZMod p))) * ψinv ^ (r + 1) * d ψ) := by
                rw [hψinv_r1]; ring
        have hcoeff_zero :
            PowerSeries.coeff r ((r : PowerSeries (Quad5 (ZMod p))) * (ψ ^ k * ψinv ^ p * d φ)) = 0 := by
          rw [hsimp, map_sub]
          have h1 : PowerSeries.coeff r ((r : PowerSeries (Quad5 (ZMod p))) * g) =
              (r : Quad5 (ZMod p)) * PowerSeries.coeff r g := by
            rw [show (r : PowerSeries (Quad5 (ZMod p))) = PowerSeries.C (r : Quad5 (ZMod p)) by simp,
              PowerSeries.coeff_C_mul]
          have h2 : PowerSeries.coeff r (PowerSeries.X * d g) = PowerSeries.coeff (r - 1) (d g) := by
            have := PowerSeries.coeff_X_pow_mul' (R := Quad5 (ZMod p)) (n := 1) (d := r) (p := d g)
            simpa [hr_pos] using this
          rw [h1, h2, PowerSeries.coeff_derivative]
          have hr_sub : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
          have hr_cast : ((r - 1 : ℕ) : Quad5 (ZMod p)) + 1 = (r : Quad5 (ZMod p)) := by
            rw [← Nat.cast_add_one, Nat.sub_add_cancel hr_pos]
          rw [hr_sub, hr_cast, mul_comm, sub_self]
        have hcoeff_mul :
            (r : Quad5 (ZMod p)) * PowerSeries.coeff r (ψ ^ k * ψinv ^ p * d φ) = 0 := by
          rw [show (r : PowerSeries (Quad5 (ZMod p))) = PowerSeries.C (r : Quad5 (ZMod p)) by simp,
            PowerSeries.coeff_C_mul] at hcoeff_zero
          exact hcoeff_zero
        have hr_ne : (r : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h
          have hle : p ≤ r := Nat.le_of_dvd (by omega) hdvd
          omega
        have hr_unit : IsUnit (r : Quad5 (ZMod p)) := by
          have : (r : Quad5 (ZMod p)) = Quad5.ofBase (r : ZMod p) := by rw [map_natCast]
          rw [this]
          exact Quad5.ofBase_isUnit (isUnit_iff_ne_zero.mpr hr_ne)
        exact hr_unit.mul_right_eq_zero.mp hcoeff_mul
  have hLHS_coeff :
      PowerSeries.coeff (p - 1)
        ((-5 : PowerSeries (Quad5 (ZMod p))) ^ m *
          (φ ^ 3 + 4 * φ ^ 2 + PowerSeries.C (2 + s) * φ) ^ m * (ψinv ^ p * d φ)) =
      (-5 : Quad5 (ZMod p)) ^ m * PowerSeries.coeff (p - 1) (f ^ m) := by
    rw [← hfp_eval_φ, hsum_poly, map_sum]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, PowerSeries.algebraMap_eq]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    have h1 : ∀ k ∈ Finset.range (3 * m + 1),
        PowerSeries.coeff (p - 1)
          ((-5 : PowerSeries (Quad5 (ZMod p))) ^ m *
            (PowerSeries.C ((fp ^ m).coeff k) * φ ^ k) * (ψinv ^ p * d φ)) =
        if k = p - 1 then (-5 : Quad5 (ZMod p)) ^ m * (fp ^ m).coeff k else 0 := by
      intro k _
      have hC_eq :
          (-5 : PowerSeries (Quad5 (ZMod p))) ^ m *
            (PowerSeries.C ((fp ^ m).coeff k) * φ ^ k) * (ψinv ^ p * d φ) =
          PowerSeries.C ((-5 : Quad5 (ZMod p)) ^ m * (fp ^ m).coeff k) *
            (φ ^ k * (ψinv ^ p * d φ)) := by
        have hCneg : PowerSeries.C (-5 : Quad5 (ZMod p)) = -5 := by
          rw [map_neg, map_ofNat]
        rw [PowerSeries.C.map_mul, PowerSeries.C.map_pow, hCneg]
        ring
      rw [hC_eq, PowerSeries.coeff_C_mul, hterm k]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    have hp1_mem : p - 1 ∈ Finset.range (3 * m + 1) := by
      simp only [Finset.mem_range]; omega
    simp only [hp1_mem, ↓reduceIte, hcoeff_match]
  have heq : (-5 : Quad5 (ZMod p)) ^ m * PowerSeries.coeff (p - 1) (f ^ m) =
      PowerSeries.coeff (p - 1) (f ^ m) := by
    rw [← hLHS_coeff, h_main, hRHS_coeff]
  have hneg5m : (-5 : Quad5 (ZMod p)) ^ m = -1 := by
    have hbase : ((-5 : ZMod p)) ^ m = -1 := neg_five_pow_half_eq_neg_one hp h_mod
    have : (-5 : Quad5 (ZMod p)) ^ m = Quad5.ofBase (((-5 : ZMod p)) ^ m) := by
      rw [map_pow, map_neg, map_ofNat]
    rw [this, hbase, map_neg, map_one]
  rw [hneg5m] at heq
  have h2c : (2 : Quad5 (ZMod p)) * PowerSeries.coeff (p - 1) (f ^ m) = 0 := by
    linear_combination -heq
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have : p ≤ 2 := Nat.le_of_dvd (by decide) this
    omega
  have h2unit : IsUnit (2 : Quad5 (ZMod p)) := by
    have : (2 : Quad5 (ZMod p)) = Quad5.ofBase (2 : ZMod p) := by rw [map_ofNat]
    rw [this]
    exact Quad5.ofBase_isUnit (isUnit_iff_ne_zero.mpr h2ne)
  exact h2unit.mul_right_eq_zero.mp h2c

end Endomorphism

/- ### Section 3: Perturbed Clausen + Quadratic Identity mod $p^2$ -/

section PerturbedClausen

private def qToZMod (n : ℕ) (q : ℚ) : ZMod n :=
  (q.num : ZMod n) * ((q.den : ZMod n))⁻¹

private def pGood (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

@[category API, AMS 11]
private theorem isUnit_natCast_zmod_pow {p k : ℕ} (hp : p.Prime) {n : ℕ} (h : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr h).symm

@[category API, AMS 11]
private theorem isUnit_intCast_zmod_pow {p k : ℕ} (hp : p.Prime) {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    IsUnit (z : ZMod (p ^ k)) := by
  have hnat : ¬ p ∣ z.natAbs := fun hd => h (Int.natCast_dvd.mpr hd)
  have hu : IsUnit (z.natAbs : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hnat
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz]; simpa using hu
  · rw [hz]; simpa using hu.neg

@[category API, AMS 11]
private theorem zmod_pow_mul_inv_cancel {p k : ℕ} {x : ZMod (p ^ k)} (hx : IsUnit x) :
    x * x⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  rw [ZMod.inv_coe_unit]
  exact u.mul_inv

@[category API, AMS 11]
private theorem zmod_pow_inv_mul_cancel {p k : ℕ} {x : ZMod (p ^ k)} (hx : IsUnit x) :
    x⁻¹ * x = 1 := by
  rw [mul_comm]; exact zmod_pow_mul_inv_cancel hx

@[category API, AMS 11]
private theorem pGood_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) : pGood p q := by
  intro hd
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0
    have : b = 0 := Int.cast_eq_zero.mp h0
    subst this; exact hb (dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp [hden0, hb0] at h1
    linarith
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hpdvd : (p : ℤ) ∣ q.num * b := by
    rw [hmulZ]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) a
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hp_not_num : ¬ (p : ℤ) ∣ q.num := by
    intro hnum
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
    have h2 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h1 hd
    rw [hcop.gcd_eq_one] at h2
    exact hp.not_dvd_one h2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hpdvd with h1 | h2
  · exact hp_not_num h1
  · exact hb h2

@[category API, AMS 11]
private theorem qToZMod_eq_of_eq_div {p k : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    qToZMod (p ^ k) q = (a : ZMod (p ^ k)) * ((b : ZMod (p ^ k)))⁻¹ := by
  have hgood : pGood p q := pGood_of_eq_div hp hb hq
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; exact hb (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp [hden0, hb0] at h1
    linarith
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hcast : (q.num : ZMod (p ^ k)) * (b : ZMod (p ^ k)) =
      (a : ZMod (p ^ k)) * (q.den : ZMod (p ^ k)) := by
    have h1 := congrArg (Int.cast (R := ZMod (p ^ k))) hmulZ
    simpa [Int.cast_mul, Int.cast_natCast] using h1
  have huB : IsUnit (b : ZMod (p ^ k)) := isUnit_intCast_zmod_pow hp hb
  have huD : IsUnit (q.den : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hgood
  unfold qToZMod
  calc (q.num : ZMod (p ^ k)) * ((q.den : ZMod (p ^ k)))⁻¹
      = ((q.num : ZMod (p ^ k)) * (b : ZMod (p ^ k))) * ((b : ZMod (p ^ k)))⁻¹ *
          ((q.den : ZMod (p ^ k)))⁻¹ := by
        rw [mul_assoc (q.num : ZMod (p ^ k)), zmod_pow_mul_inv_cancel huB, mul_one]
    _ = ((a : ZMod (p ^ k)) * (q.den : ZMod (p ^ k))) * ((b : ZMod (p ^ k)))⁻¹ *
          ((q.den : ZMod (p ^ k)))⁻¹ := by rw [hcast]
    _ = (a : ZMod (p ^ k)) * ((b : ZMod (p ^ k)))⁻¹ *
          ((q.den : ZMod (p ^ k)) * ((q.den : ZMod (p ^ k)))⁻¹) := by ring
    _ = (a : ZMod (p ^ k)) * ((b : ZMod (p ^ k)))⁻¹ := by
        rw [zmod_pow_mul_inv_cancel huD, mul_one]

@[category API, AMS 11]
private theorem qToZMod_p_eq_of_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    qToZMod p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hgood : pGood p q := pGood_of_eq_div hp hb hq
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; exact hb (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    field_simp [hden0, hb0] at h1
    linarith
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hcast : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have h1 := congrArg (Int.cast (R := ZMod p)) hmulZ
    simpa [Int.cast_mul, Int.cast_natCast] using h1
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0; exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  have hd_ne : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hgood ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  unfold qToZMod
  calc (q.num : ZMod p) * ((q.den : ZMod p))⁻¹
      = ((q.num : ZMod p) * (b : ZMod p)) * ((b : ZMod p))⁻¹ * ((q.den : ZMod p))⁻¹ := by
        rw [mul_assoc (q.num : ZMod p), mul_inv_cancel₀ hb_ne, mul_one]
    _ = ((a : ZMod p) * (q.den : ZMod p)) * ((b : ZMod p))⁻¹ * ((q.den : ZMod p))⁻¹ := by rw [hcast]
    _ = (a : ZMod p) * ((b : ZMod p))⁻¹ * ((q.den : ZMod p) * ((q.den : ZMod p))⁻¹) := by ring
    _ = (a : ZMod p) * ((b : ZMod p))⁻¹ := by rw [mul_inv_cancel₀ hd_ne, mul_one]

@[category API, AMS 11]
private theorem pGood_intCast (p : ℕ) (hp : p.Prime) (z : ℤ) : pGood p (z : ℚ) := by
  have : ((z : ℚ)).den = 1 := by simp
  intro h; rw [this] at h; exact hp.not_dvd_one h

@[category API, AMS 11]
private theorem qToZMod_intCast {p k : ℕ} (hp : p.Prime) (z : ℤ) :
    qToZMod (p ^ k) (z : ℚ) = (z : ZMod (p ^ k)) := by
  have h := qToZMod_eq_of_eq_div (k := k) hp (q := (z : ℚ)) (a := z) (b := 1)
    (fun h => hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)) (by simp)
  simpa using h

@[category API, AMS 11]
private theorem qToZMod_natCast {p k : ℕ} (hp : p.Prime) (n : ℕ) :
    qToZMod (p ^ k) (n : ℚ) = (n : ZMod (p ^ k)) := by
  simpa using qToZMod_intCast (k := k) hp (n : ℤ)

@[category API, AMS 11]
private theorem pGood_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pGood p x) (hy : pGood p y) :
    pGood p (x + y) := by
  have hmul : ¬ (p : ℤ) ∣ ((x.den : ℤ) * (y.den : ℤ)) := by
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  refine pGood_of_eq_div hp hmul (a := x.num * y.den + y.num * x.den) ?_
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp [hx0, hy0]

@[category API, AMS 11]
private theorem qToZMod_add {p k : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pGood p x) (hy : pGood p y) :
    qToZMod (p ^ k) (x + y) = qToZMod (p ^ k) x + qToZMod (p ^ k) y := by
  have hmul : ¬ (p : ℤ) ∣ ((x.den : ℤ) * (y.den : ℤ)) := by
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  have hxy : x + y = (((x.num * y.den + y.num * x.den : ℤ) : ℚ)) /
      (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  rw [qToZMod_eq_of_eq_div hp hmul hxy]
  have hux : IsUnit (x.den : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hx
  have huy : IsUnit (y.den : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hy
  have hinv_mul : ((x.den : ZMod (p ^ k)) * (y.den : ZMod (p ^ k)))⁻¹ =
      (x.den : ZMod (p ^ k))⁻¹ * (y.den : ZMod (p ^ k))⁻¹ := by
    obtain ⟨ux, hux'⟩ := hux
    obtain ⟨uy, huy'⟩ := huy
    rw [← hux', ← huy', ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit]
    simp [mul_inv_rev, mul_comm]
  unfold qToZMod
  push_cast
  rw [hinv_mul]
  calc ((x.num : ZMod (p ^ k)) * (y.den : ZMod (p ^ k)) +
        (y.num : ZMod (p ^ k)) * (x.den : ZMod (p ^ k))) *
        ((x.den : ZMod (p ^ k))⁻¹ * (y.den : ZMod (p ^ k))⁻¹)
      = (x.num : ZMod (p ^ k)) * (x.den : ZMod (p ^ k))⁻¹ *
          ((y.den : ZMod (p ^ k)) * (y.den : ZMod (p ^ k))⁻¹) +
        (y.num : ZMod (p ^ k)) * (y.den : ZMod (p ^ k))⁻¹ *
          ((x.den : ZMod (p ^ k)) * (x.den : ZMod (p ^ k))⁻¹) := by ring
    _ = (x.num : ZMod (p ^ k)) * (x.den : ZMod (p ^ k))⁻¹ +
        (y.num : ZMod (p ^ k)) * (y.den : ZMod (p ^ k))⁻¹ := by
        rw [zmod_pow_mul_inv_cancel hux, zmod_pow_mul_inv_cancel huy]; ring

@[category API, AMS 11]
private theorem pGood_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pGood p x) (hy : pGood p y) :
    pGood p (x * y) := by
  have hmul : ¬ (p : ℤ) ∣ ((x.den : ℤ) * (y.den : ℤ)) := by
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  refine pGood_of_eq_div hp hmul (a := x.num * y.num) ?_
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

@[category API, AMS 11]
private theorem qToZMod_mul {p k : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pGood p x) (hy : pGood p y) :
    qToZMod (p ^ k) (x * y) = qToZMod (p ^ k) x * qToZMod (p ^ k) y := by
  have hmul : ¬ (p : ℤ) ∣ ((x.den : ℤ) * (y.den : ℤ)) := by
    intro h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  have hxy : x * y = (((x.num * y.num : ℤ) : ℚ)) / (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  rw [qToZMod_eq_of_eq_div hp hmul hxy]
  have hux : IsUnit (x.den : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hx
  have huy : IsUnit (y.den : ZMod (p ^ k)) := isUnit_natCast_zmod_pow hp hy
  have hinv_mul : ((x.den : ZMod (p ^ k)) * (y.den : ZMod (p ^ k)))⁻¹ =
      (x.den : ZMod (p ^ k))⁻¹ * (y.den : ZMod (p ^ k))⁻¹ := by
    obtain ⟨ux, hux'⟩ := hux
    obtain ⟨uy, huy'⟩ := huy
    rw [← hux', ← huy', ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit]
    simp [mul_inv_rev, mul_comm]
  unfold qToZMod
  push_cast
  rw [hinv_mul]
  ring

@[category API, AMS 11]
private theorem pGood_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, pGood p (f i)) :
    pGood p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pGood_intCast p hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pGood_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

@[category API, AMS 11]
private theorem qToZMod_sum {ι : Type*} [DecidableEq ι] {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, pGood p (f i)) :
    qToZMod (p ^ k) (∑ i ∈ s, f i) = ∑ i ∈ s, qToZMod (p ^ k) (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using qToZMod_intCast (k := k) hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [qToZMod_add hp (hf a (Finset.mem_insert_self a s))
      (pGood_sum hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

@[category API, AMS 11]
private theorem zmod_castHom_qToZMod {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : pGood p q) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (qToZMod (p ^ 2) q) = qToZMod p q := by
  have : Fact p.Prime := ⟨hp⟩
  unfold qToZMod
  rw [map_mul, map_intCast]
  congr 1
  have hu2 : IsUnit (q.den : ZMod (p ^ 2)) := isUnit_natCast_zmod_pow hp hq
  have hd_ne : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hmul : (q.den : ZMod p) *
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) ((q.den : ZMod (p ^ 2)))⁻¹ = 1 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
      (zmod_pow_mul_inv_cancel hu2)
    simpa [map_mul, map_natCast, map_one] using h1
  calc ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) ((q.den : ZMod (p ^ 2)))⁻¹
      = (q.den : ZMod p)⁻¹ * ((q.den : ZMod p) *
          ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) ((q.den : ZMod (p ^ 2)))⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    _ = (q.den : ZMod p)⁻¹ := by rw [hmul, mul_one]

/-- Rising factorial (Pochhammer symbol) $(x)_n = \prod_{i=0}^{n-1} (x + i)$. -/
private def poch (x : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (x + (i : ℚ))

@[category API, AMS 11]
private theorem poch_zero (x : ℚ) : poch x 0 = 1 := rfl

@[category API, AMS 11]
private theorem poch_succ (x : ℚ) (n : ℕ) : poch x (n + 1) = poch x n * (x + n) := by
  simp [poch, Finset.prod_range_succ]

private def cQ (p : ℕ) : ℚ := 1 - (p : ℚ) / 2
private def aQ (p : ℕ) : ℚ := cQ p - 3 / 4
private def bQ (p : ℕ) : ℚ := cQ p - 1 / 4

private def yQ (p k : ℕ) : ℚ :=
  poch (aQ p) k * poch (bQ p) k / ((k.factorial : ℚ) * poch (cQ p) k)

private def AQ (p r : ℕ) : ℚ :=
  poch (aQ p) r * poch (bQ p) r * poch (cQ p - 1 / 2) r /
    ((r.factorial : ℚ) * poch (cQ p) r * poch (2 * cQ p - 1) r)

@[category API, AMS 11]
private theorem cQ_add_nat_ne_zero {p : ℕ} (hpodd : p % 2 = 1) (k : ℕ) :
    cQ p + (k : ℚ) ≠ 0 := by
  intro h
  have h2 : (2 * k + 2 : ℚ) = (p : ℚ) := by unfold cQ at h; linarith
  have hnat : 2 * k + 2 = p := by exact_mod_cast h2
  omega

@[category API, AMS 11]
private theorem poch_cQ_ne_zero {p : ℕ} (hpodd : p % 2 = 1) (k : ℕ) :
    poch (cQ p) k ≠ 0 := by
  induction k with
  | zero => simp [poch_zero]
  | succ k ih =>
    rw [poch_succ]
    exact mul_ne_zero ih (cQ_add_nat_ne_zero hpodd k)

@[category API, AMS 11]
private theorem poch_two_cQ_sub_one_ne_zero {p r : ℕ} (hr : r ≤ p / 2) :
    poch (2 * cQ p - 1) r ≠ 0 := by
  induction r with
  | zero => simp [poch_zero]
  | succ r ih =>
    rw [poch_succ]
    refine mul_ne_zero (ih (by omega)) ?_
    intro h
    have h2 : (r + 1 : ℚ) = (p : ℚ) := by unfold cQ at h; linarith
    have hnat : r + 1 = p := by exact_mod_cast h2
    omega

@[category API, AMS 11]
private theorem yQ_zero (p : ℕ) : yQ p 0 = 1 := by simp [yQ, poch_zero]

@[category API, AMS 11]
private theorem AQ_zero (p : ℕ) : AQ p 0 = 1 := by simp [AQ, poch_zero]

@[category API, AMS 11]
private theorem yQ_recurrence {p : ℕ} (hpodd : p % 2 = 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (cQ p + k) * yQ p (k + 1) = (aQ p + k) * (bQ p + k) * yQ p k := by
  have hc0 : poch (cQ p) k ≠ 0 := poch_cQ_ne_zero hpodd k
  have hc1 : cQ p + (k : ℚ) ≠ 0 := cQ_add_nat_ne_zero hpodd k
  have hf0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold yQ
  rw [poch_succ, poch_succ, poch_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hc0, hc1, hf0, hk1]

@[category API, AMS 11]
private theorem AQ_recurrence {p r : ℕ} (hpodd : p % 2 = 1) (hr : r < p / 2) :
    ((r + 1 : ℕ) : ℚ) * (cQ p + r) * (2 * cQ p - 1 + r) * AQ p (r + 1) =
    (aQ p + r) * (bQ p + r) * (cQ p - 1 / 2 + r) * AQ p r := by
  have hc0 : poch (cQ p) r ≠ 0 := poch_cQ_ne_zero hpodd r
  have hc1 : cQ p + (r : ℚ) ≠ 0 := cQ_add_nat_ne_zero hpodd r
  have h2c0 : poch (2 * cQ p - 1) r ≠ 0 := poch_two_cQ_sub_one_ne_zero (by omega)
  have h2c1 : 2 * cQ p - 1 + (r : ℚ) ≠ 0 := by
    intro h
    have h2 : (r + 1 : ℚ) = (p : ℚ) := by unfold cQ at h; linarith
    have hnat : r + 1 = p := by exact_mod_cast h2
    omega
  have h2c1' : cQ p * 2 - 1 + (r : ℚ) ≠ 0 := by rwa [mul_comm (cQ p) 2]
  have hf0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold AQ
  rw [poch_succ, poch_succ, poch_succ, poch_succ, poch_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hc0, hc1, h2c0, h2c1, h2c1', hf0, hr1]

/-- 2nd-order hypergeometric operator $L_2(Y) = w(1-w) Y'' + c(1-2w) Y' - 2ab Y$. -/
private noncomputable def L2PS (c : ℚ) (Y : PowerSeries ℚ) : PowerSeries ℚ :=
  let d := PowerSeries.derivative ℚ
  let a := c - 3 / 4
  let b := c - 1 / 4
  PowerSeries.X * (1 - PowerSeries.X) * d (d Y) +
    PowerSeries.C c * (1 - 2 * PowerSeries.X) * d Y -
    PowerSeries.C (2 * a * b) * Y

/-- 3rd-order operator $L_3(Y) = w(1-w) (L_2 Y)' - (1-2c)(1-2w) L_2 Y - 2ab w(1-w) Y'$. -/
private noncomputable def L3PS (c : ℚ) (Y : PowerSeries ℚ) : PowerSeries ℚ :=
  let d := PowerSeries.derivative ℚ
  let a := c - 3 / 4
  let b := c - 1 / 4
  PowerSeries.X * (1 - PowerSeries.X) * d (L2PS c Y) -
    PowerSeries.C (1 - 2 * c) * (1 - 2 * PowerSeries.X) * L2PS c Y -
    PowerSeries.C (2 * a * b) * PowerSeries.X * (1 - PowerSeries.X) * d Y

@[category API, AMS 11]
private theorem powerSeries_derivative_coe {R : Type*} [CommSemiring R] (P : Polynomial R) :
    PowerSeries.derivative R (P : PowerSeries R) = (Polynomial.derivative P : PowerSeries R) := by
  ext n
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

@[category API, AMS 11]
private theorem L3PS_sq_eq_zero (c : ℚ) (y : PowerSeries ℚ)
    (hy : PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y) +
      PowerSeries.C c * (1 - 2 * PowerSeries.X) * PowerSeries.derivative ℚ y -
      PowerSeries.C ((c - 3 / 4) * (c - 1 / 4)) * y = 0) :
    L3PS c (y ^ 2) = 0 := by
  set d := PowerSeries.derivative ℚ
  set X : PowerSeries ℚ := PowerSeries.X
  set C := PowerSeries.C (R := ℚ)
  set a := c - 3 / 4
  set b := c - 1 / 4
  have hd_y2 : d (y ^ 2) = 2 * y * d y := by
    rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have hdd_y2 : d (d (y ^ 2)) = 2 * (d y) ^ 2 + 2 * y * d (d y) := by
    rw [hd_y2]
    have h1 : d (2 * y * d y) = d (2 * y) * d y + (2 * y) * d (d y) := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : d (2 * y) = 2 * d y := by
      rw [show (2 : PowerSeries ℚ) = C 2 by rw [map_ofNat], Derivation.leibniz,
        PowerSeries.derivative_C]
      simp only [smul_eq_mul, map_ofNat]; ring
    rw [h1, h2]; ring
  have hC2ab : C (2 * a * b) = 2 * C (a * b) := by
    rw [show 2 * a * b = 2 * (a * b) by ring, map_mul, map_ofNat]
  have hL2 : L2PS c (y ^ 2) = 2 * X * (1 - X) * (d y) ^ 2 := by
    unfold L2PS
    dsimp only
    rw [hdd_y2, hd_y2, hC2ab]
    linear_combination 2 * y * hy
  have hd_X1mX : d (X * (1 - X)) = 1 - 2 * X := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, map_sub, Derivation.map_one_eq_zero,
      PowerSeries.derivative_X]
    simp only [smul_eq_mul]; ring
  have hd_L2 : d (L2PS c (y ^ 2)) =
      2 * (1 - 2 * X) * (d y) ^ 2 + 4 * X * (1 - X) * d y * d (d y) := by
    rw [hL2]
    have h1 : d (2 * X * (1 - X) * (d y) ^ 2) =
        d (2 * (X * (1 - X))) * (d y) ^ 2 + (2 * (X * (1 - X))) * d ((d y) ^ 2) := by
      have : 2 * X * (1 - X) * (d y) ^ 2 = (2 * (X * (1 - X))) * (d y) ^ 2 := by ring
      rw [this, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : d (2 * (X * (1 - X))) = 2 * (1 - 2 * X) := by
      rw [show (2 : PowerSeries ℚ) = C 2 by rw [map_ofNat], Derivation.leibniz,
        PowerSeries.derivative_C, hd_X1mX]
      simp only [smul_eq_mul, map_ofNat]; ring
    have h3 : d ((d y) ^ 2) = 2 * d y * d (d y) := by
      rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [h1, h2, h3]; ring
  have hC1m2c : C (1 - 2 * c) = 1 - 2 * C c := by
    rw [map_sub, map_one, map_mul, map_ofNat]
  unfold L3PS
  dsimp only
  rw [hd_L2, hL2, hd_y2, hC2ab, hC1m2c]
  linear_combination 4 * X * (1 - X) * d y * hy

@[category API, AMS 11]
private theorem yPS_satisfies_ode2 {p : ℕ} (hpodd : p % 2 = 1) :
    let y : PowerSeries ℚ := PowerSeries.mk (yQ p)
    PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y) +
      PowerSeries.C (cQ p) * (1 - 2 * PowerSeries.X) * PowerSeries.derivative ℚ y -
      PowerSeries.C (aQ p * bQ p) * y = 0 := by
  intro y
  ext n
  have hcoeff_X_mul : ∀ (f : PowerSeries ℚ),
      PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
    intro f
    have h := PowerSeries.coeff_X_pow_mul' (R := ℚ) (n := 1) (p := f) (d := n)
    simp only [pow_one] at h
    rw [h]
    split_ifs <;> first | rfl | omega
  have hcoeff_X2_mul : ∀ (f : PowerSeries ℚ),
      PowerSeries.coeff n (PowerSeries.X ^ 2 * f) = if n < 2 then 0 else PowerSeries.coeff (n - 2) f := by
    intro f
    have h := PowerSeries.coeff_X_pow_mul' (R := ℚ) (n := 2) (p := f) (d := n)
    rw [h]
    split_ifs <;> first | rfl | omega
  have hexpand :
      PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y) +
        PowerSeries.C (cQ p) * (1 - 2 * PowerSeries.X) * PowerSeries.derivative ℚ y -
        PowerSeries.C (aQ p * bQ p) * y =
      PowerSeries.X * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y) -
        PowerSeries.X ^ 2 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y) +
        PowerSeries.C (cQ p) * PowerSeries.derivative ℚ y -
        PowerSeries.C (2 * cQ p) * (PowerSeries.X * PowerSeries.derivative ℚ y) -
        PowerSeries.C (aQ p * bQ p) * y := by
    rw [show PowerSeries.C (2 * cQ p) = 2 * PowerSeries.C (cQ p) by rw [map_mul, map_ofNat]]
    ring
  rw [hexpand, map_zero, map_sub, map_sub, map_add, map_sub]
  rw [hcoeff_X_mul, hcoeff_X2_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    hcoeff_X_mul, PowerSeries.coeff_C_mul]
  have hdy : ∀ k, PowerSeries.coeff k (PowerSeries.derivative ℚ y) = yQ p (k + 1) * ((k : ℚ) + 1) := by
    intro k; simp [PowerSeries.coeff_derivative, y]
  have hddy : ∀ k, PowerSeries.coeff k (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ y)) =
      yQ p (k + 2) * ((k : ℚ) + 2) * ((k : ℚ) + 1) := by
    intro k
    rw [PowerSeries.coeff_derivative, hdy]
    push_cast
    ring
  have hy_n : PowerSeries.coeff n y = yQ p n := by simp [y]
  have hrec := yQ_recurrence hpodd n
  have hsum_ab : aQ p + bQ p = 2 * cQ p - 1 := by unfold aQ bQ; ring
  cases n with
  | zero =>
    simp only [↓reduceIte, show (0 : ℕ) < 2 by decide, hdy 0, hy_n,
      Nat.cast_zero, Nat.cast_one, zero_add, add_zero, one_mul, mul_one] at *
    linarith [hrec]
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show (1 : ℕ) < 2 by decide, Nat.add_sub_cancel,
        hdy 0, hdy 1, hddy 0, hy_n] at *
      simp only [Nat.cast_one] at hrec ⊢
      linear_combination hrec + yQ p (0 + 1) * hsum_ab
    | succ m =>
      have hnot0 : m + 2 ≠ 0 := by omega
      have hnotlt : ¬ (m + 2 < 2) := by omega
      simp only [hnot0, hnotlt, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
        show m + 2 - 2 = m by omega, hdy, hddy, hy_n]
      have hrec' : ((m : ℚ) + 3) * (cQ p + ((m : ℚ) + 2)) * yQ p (m + 3) =
          (aQ p + ((m : ℚ) + 2)) * (bQ p + ((m : ℚ) + 2)) * yQ p (m + 2) := by
        push_cast at hrec
        linear_combination hrec
      push_cast
      linear_combination hrec' + ((m : ℚ) + 2) * yQ p (m + 2) * hsum_ab

@[category API, AMS 11]
private theorem L3PS_F_comp_eq_zero {p : ℕ} (hpodd : p % 2 = 1) :
    let m := p / 2
    let F : Polynomial ℚ := ∑ r ∈ Finset.range (m + 1), Polynomial.C (AQ p r) * Polynomial.X ^ r
    let G : Polynomial ℚ := F.comp (4 * Polynomial.X * (1 - Polynomial.X))
    L3PS (cQ p) (G : PowerSeries ℚ) = 0 := by
  intro m F G
  set c := cQ p
  set a := aQ p
  set b := bQ p
  set z : Polynomial ℚ := 4 * Polynomial.X * (1 - Polynomial.X)
  set M2 : Polynomial ℚ :=
    4 * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative F) +
      (Polynomial.C (4 * c) - Polynomial.C (4 * c + 2) * Polynomial.X) * Polynomial.derivative F -
      Polynomial.C (2 * a * b) * F
  set M3 : Polynomial ℚ :=
    Polynomial.X * Polynomial.derivative M2 + Polynomial.C (2 * c - 1) * M2 -
      Polynomial.C (2 * a * b) * Polynomial.X * Polynomial.derivative F
  have hM3_zero : M3 = 0 := by
    ext r
    have hF_coeff : ∀ k, F.coeff k = if k ≤ m then AQ p k else 0 := by
      intro k
      simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          AQ p i * (if k = i then (1 : ℚ) else 0) = if k = i then AQ p i else 0 := by
        intro i _; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
    have hM2_coeff : ∀ k, M2.coeff k =
        4 * ((k : ℚ) + 1) * ((k : ℚ) + c) * F.coeff (k + 1) -
          (4 * (k : ℚ) ^ 2 + (4 * c - 2) * (k : ℚ) + 2 * a * b) * F.coeff k := by
      intro k
      have hM2_exp : M2 =
          4 * (Polynomial.X * Polynomial.derivative (Polynomial.derivative F)) -
          4 * (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative F)) +
          Polynomial.C (4 * c) * Polynomial.derivative F -
          Polynomial.C (4 * c + 2) * (Polynomial.X * Polynomial.derivative F) -
          Polynomial.C (2 * a * b) * F := by
        simp only [M2]; ring
      rw [hM2_exp]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_ofNat_mul]
      have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative F)).coeff k =
          if k < 2 then 0 else (Polynomial.derivative (Polynomial.derivative F)).coeff (k - 2) := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs <;> first | rfl | omega
      rw [hX2]
      have hX1 : ∀ (Q : Polynomial ℚ), (Polynomial.X * Q).coeff k =
          if k = 0 then 0 else Q.coeff (k - 1) := by
        intro Q
        have := Polynomial.coeff_X_pow_mul' (p := Q) (n := 1) (d := k)
        simp only [pow_one] at this
        rw [this]; split_ifs <;> first | rfl | omega
      rw [hX1, hX1]
      cases k with
      | zero =>
        simp only [↓reduceIte, show (0 : ℕ) < 2 by decide, Polynomial.coeff_derivative,
          Nat.cast_zero]
        ring
      | succ k1 =>
        cases k1 with
        | zero =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, show (1 : ℕ) < 2 by decide,
            Nat.add_sub_cancel, Polynomial.coeff_derivative, Nat.cast_zero]
          ring
        | succ k2 =>
          have hne : k2 + 2 ≠ 0 := by omega
          have hnl : ¬ (k2 + 2 < 2) := by omega
          simp only [hne, hnl, ↓reduceIte, show k2 + 2 - 1 = k2 + 1 by omega,
            show k2 + 2 - 2 = k2 by omega, Polynomial.coeff_derivative]
          push_cast
          ring
    have hM3_coeff : M3.coeff r =
        ((r : ℚ) + 2 * c - 1) * M2.coeff r - 2 * a * b * (r : ℚ) * F.coeff r := by
      have hM3_exp : M3 = Polynomial.X * Polynomial.derivative M2 +
          Polynomial.C (2 * c - 1) * M2 - Polynomial.C (2 * a * b) * (Polynomial.X * Polynomial.derivative F) := by
        simp only [M3]; ring
      rw [hM3_exp]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hX1 : ∀ (Q : Polynomial ℚ), (Polynomial.X * Q).coeff r =
          if r = 0 then 0 else Q.coeff (r - 1) := by
        intro Q
        have := Polynomial.coeff_X_pow_mul' (p := Q) (n := 1) (d := r)
        simp only [pow_one] at this
        rw [this]; split_ifs <;> first | rfl | omega
      rw [hX1, hX1]
      cases r with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_derivative]
        push_cast
        ring
    rw [Polynomial.coeff_zero, hM3_coeff, hM2_coeff r]
    have halg : ((r : ℚ) + 2 * c - 1) * (4 * (r : ℚ) ^ 2 + (4 * c - 2) * (r : ℚ) + 2 * a * b) +
        2 * a * b * (r : ℚ) = 4 * (a + r) * (b + r) * (c - 1 / 2 + r) := by
      simp only [a, b, aQ, bQ, c]; ring
    have hcomb :
        ((r : ℚ) + 2 * c - 1) *
          (4 * ((r : ℚ) + 1) * ((r : ℚ) + c) * F.coeff (r + 1) -
            (4 * (r : ℚ) ^ 2 + (4 * c - 2) * (r : ℚ) + 2 * a * b) * F.coeff r) -
          2 * a * b * (r : ℚ) * F.coeff r =
        4 * (((r : ℚ) + 1) * (c + r) * (2 * c - 1 + r) * F.coeff (r + 1) -
          (a + r) * (b + r) * (c - 1 / 2 + r) * F.coeff r) := by
      linear_combination -F.coeff r * halg
    rw [hcomb, hF_coeff (r + 1), hF_coeff r]
    by_cases hr_lt : r < m
    · have hr1 : r + 1 ≤ m := by omega
      have hr0 : r ≤ m := by omega
      simp only [hr1, hr0, ↓reduceIte]
      have hrec := AQ_recurrence hpodd hr_lt
      have hrec' : (((r : ℚ) + 1) * (c + r) * (2 * c - 1 + r) * AQ p (r + 1)) =
          (a + r) * (b + r) * (c - 1 / 2 + r) * AQ p r := by
        simpa [c, a, b, Nat.cast_add, Nat.cast_one] using hrec
      linarith
    · by_cases hr_eq : r = m
      · subst hr_eq
        simp only [show ¬ (m + 1 ≤ m) by omega, le_refl, ↓reduceIte, mul_zero, zero_sub]
        have hc_half : c - 1 / 2 + (m : ℚ) = 0 := by
          have hm2 : (2 * m + 1 : ℚ) = (p : ℚ) := by
            have : 2 * m + 1 = p := by omega
            exact_mod_cast this
          simp only [c, cQ]
          linarith
        rw [hc_half]; ring
      · simp only [show ¬ (r + 1 ≤ m) by omega, show ¬ (r ≤ m) by omega, ↓reduceIte]
        ring
  -- Now relate L2_poly G and L3_poly G to M2.comp z and (1 - 2*X) * M3.comp z
  have hdz : Polynomial.derivative z = 4 * (1 - 2 * Polynomial.X) := by
    simp only [z, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_ofNat]
    ring
  have hddz : Polynomial.derivative (Polynomial.derivative z) = -8 := by
    rw [hdz]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.derivative_ofNat]
    ring
  have hdG : Polynomial.derivative G = (Polynomial.derivative F).comp z * (4 * (1 - 2 * Polynomial.X)) := by
    rw [show G = F.comp z from rfl, Polynomial.derivative_comp, hdz, mul_comm]
  have hddG : Polynomial.derivative (Polynomial.derivative G) =
      (Polynomial.derivative (Polynomial.derivative F)).comp z * (16 * (1 - z)) -
        8 * (Polynomial.derivative F).comp z := by
    rw [hdG, Polynomial.derivative_mul, Polynomial.derivative_comp, hdz]
    have hd4 : Polynomial.derivative (4 * (1 - 2 * Polynomial.X) : Polynomial ℚ) = -8 := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, Polynomial.derivative_ofNat]; ring
    rw [hd4]
    have hsq : (4 * (1 - 2 * Polynomial.X)) ^ 2 = 16 * (1 - z) := by simp only [z]; ring
    calc (4 * (1 - 2 * Polynomial.X)) * (Polynomial.derivative (Polynomial.derivative F)).comp z *
            (4 * (1 - 2 * Polynomial.X)) +
          (Polynomial.derivative F).comp z * -8
        = (Polynomial.derivative (Polynomial.derivative F)).comp z * (4 * (1 - 2 * Polynomial.X)) ^ 2 -
            8 * (Polynomial.derivative F).comp z := by ring
      _ = (Polynomial.derivative (Polynomial.derivative F)).comp z * (16 * (1 - z)) -
            8 * (Polynomial.derivative F).comp z := by rw [hsq]
  have hL2_poly :
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (Polynomial.derivative G) +
        Polynomial.C c * (1 - 2 * Polynomial.X) * Polynomial.derivative G -
        Polynomial.C (2 * a * b) * G = M2.comp z := by
    have hM2_comp : M2.comp z =
        4 * z * (1 - z) * (Polynomial.derivative (Polynomial.derivative F)).comp z +
          (Polynomial.C (4 * c) - Polynomial.C (4 * c + 2) * z) * (Polynomial.derivative F).comp z -
          Polynomial.C (2 * a * b) * G := by
      rw [show G = F.comp z from rfl]
      simp only [M2, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.C_comp]
      norm_num
    rw [hM2_comp, hddG, hdG]
    have hC4c : Polynomial.C (4 * c) = 4 * Polynomial.C c := by rw [map_mul, map_ofNat]
    have hC4c2 : Polynomial.C (4 * c + 2) = 4 * Polynomial.C c + 2 := by
      rw [map_add, map_mul, map_ofNat, map_ofNat]
    rw [hC4c, hC4c2]
    have h4X : 4 * (Polynomial.X * (1 - Polynomial.X)) = z := by simp only [z]; ring
    have hsq : (1 - 2 * Polynomial.X) ^ 2 = 1 - z := by simp only [z]; ring
    calc Polynomial.X * (1 - Polynomial.X) *
            ((Polynomial.derivative (Polynomial.derivative F)).comp z * (16 * (1 - z)) -
              8 * (Polynomial.derivative F).comp z) +
          Polynomial.C c * (1 - 2 * Polynomial.X) *
            ((Polynomial.derivative F).comp z * (4 * (1 - 2 * Polynomial.X))) -
          Polynomial.C (2 * a * b) * G
        = 4 * (4 * (Polynomial.X * (1 - Polynomial.X))) * (1 - z) *
            (Polynomial.derivative (Polynomial.derivative F)).comp z +
          (4 * Polynomial.C c * (1 - 2 * Polynomial.X) ^ 2 -
            2 * (4 * (Polynomial.X * (1 - Polynomial.X)))) * (Polynomial.derivative F).comp z -
          Polynomial.C (2 * a * b) * G := by ring
      _ = 4 * z * (1 - z) * (Polynomial.derivative (Polynomial.derivative F)).comp z +
          (4 * Polynomial.C c - (4 * Polynomial.C c + 2) * z) * (Polynomial.derivative F).comp z -
          Polynomial.C (2 * a * b) * G := by rw [h4X, hsq]; ring
  have hL3_poly :
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (M2.comp z) -
        Polynomial.C (1 - 2 * c) * (1 - 2 * Polynomial.X) * M2.comp z -
        Polynomial.C (2 * a * b) * Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative G = 0 := by
    have hM3_comp : M3.comp z = 0 := by rw [hM3_zero, Polynomial.zero_comp]
    have hM3_exp : M3.comp z =
        z * (Polynomial.derivative M2).comp z + Polynomial.C (2 * c - 1) * M2.comp z -
          Polynomial.C (2 * a * b) * z * (Polynomial.derivative F).comp z := by
      simp only [M3, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.derivative_comp, hdz, hdG]
    have hCneg : Polynomial.C (1 - 2 * c) = -Polynomial.C (2 * c - 1) := by
      rw [← map_neg]; congr 1; ring
    have h4X : 4 * (Polynomial.X * (1 - Polynomial.X)) = z := by simp only [z]; ring
    rw [hCneg]
    calc Polynomial.X * (1 - Polynomial.X) * (4 * (1 - 2 * Polynomial.X) * (Polynomial.derivative M2).comp z) -
          -Polynomial.C (2 * c - 1) * (1 - 2 * Polynomial.X) * M2.comp z -
          Polynomial.C (2 * a * b) * Polynomial.X * (1 - Polynomial.X) *
            ((Polynomial.derivative F).comp z * (4 * (1 - 2 * Polynomial.X)))
        = (1 - 2 * Polynomial.X) *
            (4 * (Polynomial.X * (1 - Polynomial.X)) * (Polynomial.derivative M2).comp z +
              Polynomial.C (2 * c - 1) * M2.comp z -
              Polynomial.C (2 * a * b) * (4 * (Polynomial.X * (1 - Polynomial.X))) *
                (Polynomial.derivative F).comp z) := by ring
      _ = (1 - 2 * Polynomial.X) * (M3.comp z) := by rw [h4X, hM3_exp]
      _ = 0 := by rw [hM3_comp, mul_zero]
  -- Cast polynomial identity to PowerSeries ℚ
  have ha_eq : a = c - 3 / 4 := rfl
  have hb_eq : b = c - 1 / 4 := rfl
  have hL2_ps : L2PS c (G : PowerSeries ℚ) = ((M2.comp z : Polynomial ℚ) : PowerSeries ℚ) := by
    unfold L2PS
    dsimp only
    rw [powerSeries_derivative_coe, powerSeries_derivative_coe, ← ha_eq, ← hb_eq]
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hL2_poly
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h
    simpa only [map_mul, map_ofNat] using h
  unfold L3PS
  dsimp only
  rw [hL2_ps, powerSeries_derivative_coe, powerSeries_derivative_coe, ← ha_eq, ← hb_eq]
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hL3_poly
  simp only [map_sub, map_mul, map_one, map_zero, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h
  simpa only [map_sub, map_mul, map_one, map_ofNat] using h

@[category API, AMS 11]
private theorem L3PS_unique_lt_p {p : ℕ} (hpodd : p % 2 = 1) (H : PowerSeries ℚ)
    (hL3 : L3PS (cQ p) H = 0) (h0 : PowerSeries.coeff 0 H = 0) :
    ∀ k < p, PowerSeries.coeff k H = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkp
    cases k with
    | zero => exact h0
    | succ n =>
      have hprev : ∀ j ≤ n, PowerSeries.coeff j H = 0 := fun j hj => ih j (by omega) (by omega)
      set c := cQ p
      set a := c - 3 / 4
      set b := c - 1 / 4
      have hcoeff_X : ∀ (f : PowerSeries ℚ) (m : ℕ),
          PowerSeries.coeff m (PowerSeries.X * f) = if m = 0 then 0 else PowerSeries.coeff (m - 1) f := by
        intro f m
        have h := PowerSeries.coeff_X_pow_mul' (R := ℚ) (n := 1) (p := f) (d := m)
        simp only [pow_one] at h
        rw [h]; split_ifs <;> first | rfl | omega
      have hcoeff_X2 : ∀ (f : PowerSeries ℚ) (m : ℕ),
          PowerSeries.coeff m (PowerSeries.X ^ 2 * f) = if m < 2 then 0 else PowerSeries.coeff (m - 2) f := by
        intro f m
        have h := PowerSeries.coeff_X_pow_mul' (R := ℚ) (n := 2) (p := f) (d := m)
        rw [h]; split_ifs <;> first | rfl | omega
      have hL2_expand : L2PS c H =
          PowerSeries.X * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H) -
          PowerSeries.X ^ 2 * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H) +
          PowerSeries.C c * PowerSeries.derivative ℚ H -
          PowerSeries.C (2 * c) * (PowerSeries.X * PowerSeries.derivative ℚ H) -
          PowerSeries.C (2 * a * b) * H := by
        unfold L2PS; dsimp only
        rw [show PowerSeries.C (2 * c) = 2 * PowerSeries.C c by rw [map_mul, map_ofNat]]
        ring
      have hL2_coeff_lt : ∀ m < n, PowerSeries.coeff m (L2PS c H) = 0 := by
        intro m hm
        rw [hL2_expand, map_sub, map_sub, map_add, map_sub,
          hcoeff_X, hcoeff_X2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          hcoeff_X, PowerSeries.coeff_C_mul]
        have hd : ∀ j < n, PowerSeries.coeff j (PowerSeries.derivative ℚ H) = 0 := by
          intro j hj; rw [PowerSeries.coeff_derivative, hprev (j + 1) (by omega), zero_mul]
        have hdd : ∀ j, j + 2 ≤ n →
            PowerSeries.coeff j (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H)) = 0 := by
          intro j hj
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hprev (j + 2) hj]
          ring
        have h1 : (if m = 0 then 0 else
            PowerSeries.coeff (m - 1) (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H))) = 0 := by
          split_ifs with hm0
          · rfl
          · exact hdd (m - 1) (by omega)
        have h2 : (if m < 2 then 0 else
            PowerSeries.coeff (m - 2) (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H))) = 0 := by
          split_ifs with hm2
          · rfl
          · exact hdd (m - 2) (by omega)
        have h3 : PowerSeries.coeff m (PowerSeries.derivative ℚ H) = 0 := hd m hm
        have h4 : (if m = 0 then 0 else PowerSeries.coeff (m - 1) (PowerSeries.derivative ℚ H)) = 0 := by
          split_ifs with hm0
          · rfl
          · exact hd (m - 1) (by omega)
        have h5 : PowerSeries.coeff m H = 0 := hprev m (by omega)
        rw [h1, h2, h3, h4, h5]; ring
      have hL2_coeff_n : PowerSeries.coeff n (L2PS c H) =
          ((n : ℚ) + 1) * ((n : ℚ) + c) * PowerSeries.coeff (n + 1) H := by
        rw [hL2_expand, map_sub, map_sub, map_add, map_sub,
          hcoeff_X, hcoeff_X2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          hcoeff_X, PowerSeries.coeff_C_mul]
        have h2 : (if n < 2 then 0 else
            PowerSeries.coeff (n - 2) (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H))) = 0 := by
          split_ifs with hn2
          · rfl
          · rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
              show n - 2 + 1 + 1 = n by omega, hprev n le_rfl]
            ring
        have h4 : (if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ H)) = 0 := by
          split_ifs with hn0
          · rfl
          · rw [PowerSeries.coeff_derivative, show n - 1 + 1 = n by omega, hprev n le_rfl]
            ring
        have h5 : PowerSeries.coeff n H = 0 := hprev n le_rfl
        have h3 : PowerSeries.coeff n (PowerSeries.derivative ℚ H) =
            PowerSeries.coeff (n + 1) H * ((n : ℚ) + 1) := PowerSeries.coeff_derivative H n
        have h1 : (if n = 0 then 0 else
            PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ H))) =
            (n : ℚ) * ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) H := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              PowerSeries.coeff_derivative]
            push_cast; ring
        rw [h1, h2, h3, h4, h5]; ring
      -- Now evaluate coeff n (L3PS c H) = 0
      have hL3_expand : L3PS c H =
          PowerSeries.X * PowerSeries.derivative ℚ (L2PS c H) -
          PowerSeries.X ^ 2 * PowerSeries.derivative ℚ (L2PS c H) -
          PowerSeries.C (1 - 2 * c) * L2PS c H +
          PowerSeries.C (2 * (1 - 2 * c)) * (PowerSeries.X * L2PS c H) -
          PowerSeries.C (2 * a * b) * (PowerSeries.X * PowerSeries.derivative ℚ H) +
          PowerSeries.C (2 * a * b) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℚ H) := by
        unfold L3PS; dsimp only
        rw [show PowerSeries.C (2 * (1 - 2 * c)) = 2 * PowerSeries.C (1 - 2 * c) by rw [map_mul, map_ofNat]]
        ring
      have hL3_n : PowerSeries.coeff n (L3PS c H) = 0 := by rw [hL3, map_zero]
      rw [hL3_expand, map_add, map_sub, map_add, map_sub, map_sub,
        hcoeff_X, hcoeff_X2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hcoeff_X,
        PowerSeries.coeff_C_mul, hcoeff_X, PowerSeries.coeff_C_mul, hcoeff_X2] at hL3_n
      have ht1 : (if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ (L2PS c H))) =
          (n : ℚ) * PowerSeries.coeff n (L2PS c H) := by
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_derivative]
          push_cast; ring
      have ht2 : (if n < 2 then 0 else PowerSeries.coeff (n - 2) (PowerSeries.derivative ℚ (L2PS c H))) = 0 := by
        split_ifs with hn2
        · rfl
        · rw [PowerSeries.coeff_derivative, hL2_coeff_lt (n - 2 + 1) (by omega), zero_mul]
      have ht4 : (if n = 0 then 0 else PowerSeries.coeff (n - 1) (L2PS c H)) = 0 := by
        split_ifs with hn0
        · rfl
        · exact hL2_coeff_lt (n - 1) (by omega)
      have ht5 : (if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ H)) = 0 := by
        split_ifs with hn0
        · rfl
        · rw [PowerSeries.coeff_derivative, show n - 1 + 1 = n by omega, hprev n le_rfl, zero_mul]
      have ht6 : (if n < 2 then 0 else PowerSeries.coeff (n - 2) (PowerSeries.derivative ℚ H)) = 0 := by
        split_ifs with hn2
        · rfl
        · rw [PowerSeries.coeff_derivative, hprev (n - 2 + 1) (by omega), zero_mul]
      rw [ht1, ht2, ht4, ht5, ht6, hL2_coeff_n] at hL3_n
      have hfact : ((n : ℚ) + 2 * c - 1) * ((n : ℚ) + 1) * ((n : ℚ) + c) *
          PowerSeries.coeff (n + 1) H = 0 := by
        linarith
      have hne1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hne2 : (n : ℚ) + c ≠ 0 := by
        rw [add_comm]; exact cQ_add_nat_ne_zero hpodd n
      have hne3 : (n : ℚ) + 2 * c - 1 ≠ 0 := by
        intro h
        have h2 : (n + 1 : ℚ) = (p : ℚ) := by simp only [c, cQ] at h; linarith
        have hnat : n + 1 = p := by exact_mod_cast h2
        omega
      have hprod_ne : ((n : ℚ) + 2 * c - 1) * ((n : ℚ) + 1) * ((n : ℚ) + c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hne3 hne1) hne2
      exact (mul_eq_zero.mp hfact).resolve_left hprod_ne

@[category API, AMS 11]
private theorem sum_yQ_mul_eq_G_coeff {p : ℕ} (hpodd : p % 2 = 1) (d : ℕ) (hd : d < p) :
    let m := p / 2
    let F : Polynomial ℚ := ∑ r ∈ Finset.range (m + 1), Polynomial.C (AQ p r) * Polynomial.X ^ r
    let G : Polynomial ℚ := F.comp (4 * Polynomial.X * (1 - Polynomial.X))
    ∑ i ∈ Finset.range (d + 1), yQ p i * yQ p (d - i) = G.coeff d := by
  intro m F G
  set y : PowerSeries ℚ := PowerSeries.mk (yQ p)
  set H : PowerSeries ℚ := y ^ 2 - (G : PowerSeries ℚ)
  have hL3_y2 : L3PS (cQ p) (y ^ 2) = 0 := L3PS_sq_eq_zero (cQ p) y (yPS_satisfies_ode2 hpodd)
  have hL3_G : L3PS (cQ p) (G : PowerSeries ℚ) = 0 := L3PS_F_comp_eq_zero hpodd
  have hL3_H : L3PS (cQ p) H = 0 := by
    have hL2_sub : L2PS (cQ p) (y ^ 2 - (G : PowerSeries ℚ)) =
        L2PS (cQ p) (y ^ 2) - L2PS (cQ p) (G : PowerSeries ℚ) := by
      unfold L2PS; dsimp only; simp only [map_sub]; ring
    have hL3_sub : L3PS (cQ p) (y ^ 2 - (G : PowerSeries ℚ)) =
        L3PS (cQ p) (y ^ 2) - L3PS (cQ p) (G : PowerSeries ℚ) := by
      unfold L3PS; dsimp only; rw [hL2_sub]; simp only [map_sub]; ring
    rw [show H = y ^ 2 - (G : PowerSeries ℚ) from rfl, hL3_sub, hL3_y2, hL3_G, sub_self]
  have h0 : PowerSeries.coeff 0 H = 0 := by
    simp only [H, y, map_sub, sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_mk, yQ_zero, mul_one, Polynomial.coeff_coe]
    have hG0 : G.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [G, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, mul_zero, zero_mul]
      simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_eq_single 0]
      · simp [AQ_zero]
      · intro b _ hb0; simp [zero_pow hb0]
      · intro h; simp at h
    rw [hG0, sub_self]
  have hHd : PowerSeries.coeff d H = 0 := L3PS_unique_lt_p hpodd H hL3_H h0 d hd
  have hmul_eq : PowerSeries.coeff d (y ^ 2) =
      ∑ i ∈ Finset.range (d + 1), yQ p i * yQ p (d - i) := by
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i y * PowerSeries.coeff j y)]
    simp [y]
  have hsub : PowerSeries.coeff d (y ^ 2) - G.coeff d = 0 := by
    simpa [H, map_sub, Polynomial.coeff_coe] using hHd
  linarith

/-- Integer fraction representation of `yQ p k` for `k < p`. -/
@[category API, AMS 11]
private theorem yQ_eq_int_div {p k : ℕ} :
    yQ p k =
      ((∏ i ∈ Finset.range k, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ℚ) /
      (((8 : ℤ) ^ k * (k.factorial : ℤ) * ∏ i ∈ Finset.range k, (2 * (i : ℤ) + 2 - p) : ℤ) : ℚ) := by
  have hnum : poch (aQ p) k * poch (bQ p) k =
      ((∏ i ∈ Finset.range k, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ℚ) /
        (16 : ℚ) ^ k := by
    induction k with
    | zero => simp [poch_zero]
    | succ k ih =>
      rw [poch_succ, poch_succ]
      rw [show poch (aQ p) k * (aQ p + k) * (poch (bQ p) k * (bQ p + k)) =
        (poch (aQ p) k * poch (bQ p) k) * ((aQ p + k) * (bQ p + k)) by ring]
      rw [ih, Finset.prod_range_succ, Int.cast_mul, pow_succ]
      simp only [aQ, bQ, cQ]
      push_cast
      ring
  have hden : poch (cQ p) k =
      ((∏ i ∈ Finset.range k, (2 * (i : ℤ) + 2 - p) : ℤ) : ℚ) / (2 : ℚ) ^ k := by
    clear hnum
    induction k with
    | zero => simp [poch_zero]
    | succ k ih =>
      rw [poch_succ, ih, Finset.prod_range_succ, Int.cast_mul, pow_succ]
      simp only [cQ]
      push_cast
      ring
  unfold yQ
  rw [hnum, hden]
  push_cast
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h8 : (8 : ℚ) ^ k ≠ 0 := by positivity
  have h16 : (16 : ℚ) ^ k = (8 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  rw [h16]
  field_simp [h2, h8]

@[category API, AMS 11]
private theorem yQ_den_not_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k < p) :
    ¬ (p : ℤ) ∣ ((8 : ℤ) ^ k * (k.factorial : ℤ) * ∏ i ∈ Finset.range k, (2 * (i : ℤ) + 2 - p)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hd
  rcases hpZ.dvd_or_dvd hd with h12 | h3
  · rcases hpZ.dvd_or_dvd h12 with h8 | hf
    · have h8' : (p : ℤ) ∣ 8 := hpZ.dvd_of_dvd_pow h8
      have h8n : p ∣ 8 := Int.natCast_dvd_natCast.mp h8'
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by simpa using h8n)
      have := Nat.le_of_dvd (by decide) this
      have := hp.two_le
      omega
    · have hfn : p ∣ k.factorial := Int.natCast_dvd_natCast.mp hf
      have : p ≤ k := (hp.dvd_factorial).mp hfn
      omega
  · obtain ⟨i, hi, hdi⟩ := (hpZ.dvd_finsetProd_iff _).mp h3
    simp only [Finset.mem_range] at hi
    have h2i : (p : ℤ) ∣ 2 * ((i : ℤ) + 1) := by
      have : 2 * ((i : ℤ) + 1) = (2 * (i : ℤ) + 2 - p) + p := by ring
      rw [this]
      exact dvd_add hdi (dvd_refl _)
    have h2in : p ∣ 2 * (i + 1) := by exact_mod_cast h2i
    rcases hp.dvd_mul.mp h2in with h2 | hi1
    · have := Nat.le_of_dvd (by decide) h2
      have := hp.two_le; omega
    · have := Nat.le_of_dvd (by omega) hi1
      omega

@[category API, AMS 11]
private theorem pGood_yQ {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k < p) :
    pGood p (yQ p k) :=
  pGood_of_eq_div hp (yQ_den_not_dvd hp hp2 hk) yQ_eq_int_div

@[category API, AMS 11]
private theorem yQ_num_dvd_p {p k : ℕ} (hpodd : p % 2 = 1) (hk : p < 4 * k) :
    (p : ℤ) ∣ ∏ i ∈ Finset.range k, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) := by
  set i0 := p / 4
  have hi0_mem : i0 ∈ Finset.range k := by simp only [Finset.mem_range]; omega
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi0_mem)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · refine dvd_mul_of_dvd_left ?_ _
    have : 4 * (i0 : ℤ) + 1 - 2 * p = -p := by omega
    rw [this]; exact dvd_neg.mpr (dvd_refl _)
  · refine dvd_mul_of_dvd_right ?_ _
    have : 4 * (i0 : ℤ) + 3 - 2 * p = -p := by omega
    rw [this]; exact dvd_neg.mpr (dvd_refl _)

@[category API, AMS 11]
private theorem yQ_num_dvd_p_sq {p k : ℕ} (hp2 : 2 ≤ p) (hpodd : p % 2 = 1) (hk : 3 * p < 4 * k) :
    (p : ℤ) ^ 2 ∣ ∏ i ∈ Finset.range k, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) := by
  set i1 := p / 4
  set i2 := (3 * p) / 4
  have hi1_mem : i1 ∈ Finset.range k := by simp only [Finset.mem_range]; omega
  have hi2_mem : i2 ∈ Finset.range k := by simp only [Finset.mem_range]; omega
  have hne : i1 ≠ i2 := by omega
  have hd1 : (p : ℤ) ∣ (4 * (i1 : ℤ) + 1 - 2 * p) * (4 * (i1 : ℤ) + 3 - 2 * p) := by
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · refine dvd_mul_of_dvd_left ?_ _
      have : 4 * (i1 : ℤ) + 1 - 2 * p = -p := by omega
      rw [this]; exact dvd_neg.mpr (dvd_refl _)
    · refine dvd_mul_of_dvd_right ?_ _
      have : 4 * (i1 : ℤ) + 3 - 2 * p = -p := by omega
      rw [this]; exact dvd_neg.mpr (dvd_refl _)
  have hd2 : (p : ℤ) ∣ (4 * (i2 : ℤ) + 1 - 2 * p) * (4 * (i2 : ℤ) + 3 - 2 * p) := by
    have hmod : (3 * p) % 4 = 1 ∨ (3 * p) % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · refine dvd_mul_of_dvd_left ?_ _
      have : 4 * (i2 : ℤ) + 1 - 2 * p = p := by omega
      rw [this]
    · refine dvd_mul_of_dvd_right ?_ _
      have : 4 * (i2 : ℤ) + 3 - 2 * p = p := by omega
      rw [this]
  have hsub : ({i1, i2} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod_dvd := Finset.prod_dvd_prod_of_subset ({i1, i2} : Finset ℕ) (Finset.range k)
    (fun i : ℕ => ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p))) hsub
  rw [Finset.prod_pair hne] at hprod_dvd
  rw [sq]
  exact dvd_trans (mul_dvd_mul hd1 hd2) hprod_dvd

@[category API, AMS 11]
private theorem qToZMod_yQ_mul_eq_zero {p i j : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hi : i < p) (hj : j < p) (hij : p ≤ i + j) :
    qToZMod (p ^ 2) (yQ p i) * qToZMod (p ^ 2) (yQ p j) = 0 := by
  have hp2 : p ≠ 2 := by omega
  rw [qToZMod_eq_of_eq_div hp (yQ_den_not_dvd hp hp2 hi) yQ_eq_int_div,
    qToZMod_eq_of_eq_div hp (yQ_den_not_dvd hp hp2 hj) yQ_eq_int_div]
  set ni : ℤ := ∏ t ∈ Finset.range i, ((4 * (t : ℤ) + 1 - 2 * p) * (4 * (t : ℤ) + 3 - 2 * p))
  set nj : ℤ := ∏ t ∈ Finset.range j, ((4 * (t : ℤ) + 1 - 2 * p) * (4 * (t : ℤ) + 3 - 2 * p))
  have hninj : (p : ℤ) ^ 2 ∣ ni * nj := by
    by_cases h4i : p < 4 * i
    · by_cases h4j : p < 4 * j
      · rw [sq]; exact mul_dvd_mul (yQ_num_dvd_p hpodd h4i) (yQ_num_dvd_p hpodd h4j)
      · exact dvd_mul_of_dvd_left (yQ_num_dvd_p_sq hp.two_le hpodd (by omega)) nj
    · exact dvd_mul_of_dvd_right (yQ_num_dvd_p_sq hp.two_le hpodd (by omega)) ni
  have h0 : ((ni * nj : ℤ) : ZMod (p ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hninj
  have h0' : (ni : ZMod (p ^ 2)) * (nj : ZMod (p ^ 2)) = 0 := by simpa [Int.cast_mul] using h0
  rw [mul_mul_mul_comm, h0', zero_mul]

/-- Integer fraction representation of `AQ p r` for `r ≤ p / 2`. -/
@[category API, AMS 11]
private theorem AQ_eq_int_div {p r : ℕ} :
    AQ p r =
      ((∏ i ∈ Finset.range r,
          ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p) * (2 * (i : ℤ) + 1 - p)) : ℤ) : ℚ) /
      (((16 : ℤ) ^ r * (r.factorial : ℤ) *
          ∏ i ∈ Finset.range r, ((2 * (i : ℤ) + 2 - p) * ((i : ℤ) + 1 - p)) : ℤ) : ℚ) := by
  have hnum1 : poch (aQ p) r * poch (bQ p) r =
      ((∏ i ∈ Finset.range r, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ℚ) /
        (16 : ℚ) ^ r := by
    induction r with
    | zero => simp [poch_zero]
    | succ r ih =>
      rw [poch_succ, poch_succ]
      rw [show poch (aQ p) r * (aQ p + r) * (poch (bQ p) r * (bQ p + r)) =
        (poch (aQ p) r * poch (bQ p) r) * ((aQ p + r) * (bQ p + r)) by ring]
      rw [ih, Finset.prod_range_succ, Int.cast_mul, pow_succ]
      simp only [aQ, bQ, cQ]; push_cast; ring
  have hnum2 : poch (cQ p - 1 / 2) r =
      ((∏ i ∈ Finset.range r, (2 * (i : ℤ) + 1 - p) : ℤ) : ℚ) / (2 : ℚ) ^ r := by
    clear hnum1
    induction r with
    | zero => simp [poch_zero]
    | succ r ih =>
      rw [poch_succ, ih, Finset.prod_range_succ, Int.cast_mul, pow_succ]
      simp only [cQ]; push_cast; ring
  have hden1 : poch (cQ p) r =
      ((∏ i ∈ Finset.range r, (2 * (i : ℤ) + 2 - p) : ℤ) : ℚ) / (2 : ℚ) ^ r := by
    clear hnum1 hnum2
    induction r with
    | zero => simp [poch_zero]
    | succ r ih =>
      rw [poch_succ, ih, Finset.prod_range_succ, Int.cast_mul, pow_succ]
      simp only [cQ]; push_cast; ring
  have hden2 : poch (2 * cQ p - 1) r =
      ((∏ i ∈ Finset.range r, ((i : ℤ) + 1 - p) : ℤ) : ℚ) := by
    clear hnum1 hnum2 hden1
    induction r with
    | zero => simp [poch_zero]
    | succ r ih =>
      rw [poch_succ, ih, Finset.prod_range_succ, Int.cast_mul]
      simp only [cQ]; push_cast; ring
  unfold AQ
  rw [hnum1, hnum2, hden1, hden2]
  simp only [Finset.prod_mul_distrib]
  push_cast
  have h2 : (2 : ℚ) ^ r ≠ 0 := by positivity
  have h16 : (16 : ℚ) ^ r ≠ 0 := by positivity
  field_simp [h2, h16]

@[category API, AMS 11]
private theorem AQ_den_not_dvd {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≤ p / 2) :
    ¬ (p : ℤ) ∣ ((16 : ℤ) ^ r * (r.factorial : ℤ) *
      ∏ i ∈ Finset.range r, ((2 * (i : ℤ) + 2 - p) * ((i : ℤ) + 1 - p))) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hd
  rcases hpZ.dvd_or_dvd hd with h12 | h3
  · rcases hpZ.dvd_or_dvd h12 with h16 | hf
    · have h16' : (p : ℤ) ∣ 16 := hpZ.dvd_of_dvd_pow h16
      have h16n : p ∣ 16 := Int.natCast_dvd_natCast.mp h16'
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using h16n)
      have := Nat.le_of_dvd (by decide) this
      have := hp.two_le; omega
    · have hfn : p ∣ r.factorial := Int.natCast_dvd_natCast.mp hf
      have : p ≤ r := (hp.dvd_factorial).mp hfn
      have := hp.two_le; omega
  · obtain ⟨i, hi, hdi⟩ := (hpZ.dvd_finsetProd_iff _).mp h3
    simp only [Finset.mem_range] at hi
    rcases hpZ.dvd_or_dvd hdi with h1 | h2
    · have h2i : (p : ℤ) ∣ 2 * ((i : ℤ) + 1) := by
        have : 2 * ((i : ℤ) + 1) = (2 * (i : ℤ) + 2 - p) + p := by ring
        rw [this]; exact dvd_add h1 (dvd_refl _)
      have h2in : p ∣ 2 * (i + 1) := by exact_mod_cast h2i
      rcases hp.dvd_mul.mp h2in with hd2 | hi1
      · have := Nat.le_of_dvd (by decide) hd2
        have := hp.two_le; omega
      · have := Nat.le_of_dvd (by omega) hi1; omega
    · have hi1 : (p : ℤ) ∣ ((i : ℤ) + 1) := by
        have : (i : ℤ) + 1 = ((i : ℤ) + 1 - p) + p := by ring
        rw [this]; exact dvd_add h2 (dvd_refl _)
      have hi1n : p ∣ (i + 1) := by exact_mod_cast hi1
      have := Nat.le_of_dvd (by omega) hi1n; omega

@[category API, AMS 11]
private theorem pGood_AQ {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≤ p / 2) :
    pGood p (AQ p r) :=
  pGood_of_eq_div hp (AQ_den_not_dvd hp hp2 hr) AQ_eq_int_div

@[category API, AMS 11]
private theorem qToZMod_p_yQ_eq {p j : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1) (hj : j < p) :
    qToZMod p (yQ p j) =
      if j ≤ p / 4 then
        ((p / 2).choose (2 * j) : ZMod p) * (((2 * j).choose j : ZMod p)) * ((4 : ZMod p)⁻¹) ^ j
      else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hbase := qToZMod_p_eq_of_eq_div hp (yQ_den_not_dvd hp hp2 hj) yQ_eq_int_div
  rw [hbase]
  by_cases hj4 : j ≤ p / 4
  · simp only [hj4, ↓reduceIte]
    set m := p / 2
    have h2m1 : 2 * m + 1 = p := by omega
    have h4j : 4 * j < p := by omega
    have h2j_le_m : 2 * j ≤ m := by omega
    -- Denominator mod p is 16^j * (j!)^2
    have hden_eq :
        (((8 : ℤ) ^ j * (j.factorial : ℤ) * ∏ i ∈ Finset.range j, (2 * (i : ℤ) + 2 - p) : ℤ) : ZMod p) =
        (16 : ZMod p) ^ j * ((j.factorial : ZMod p)) ^ 2 := by
      have hprod2 : ∀ n : ℕ, (∏ i ∈ Finset.range n, ((2 * (i : ℤ) + 2 - p : ℤ) : ZMod p)) =
          (2 : ZMod p) ^ n * (n.factorial : ZMod p) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          simp only [ZMod.natCast_self, sub_zero]
          ring
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_prod, hprod2 j]
      have h16 : (16 : ZMod p) ^ j = (8 : ZMod p) ^ j * (2 : ZMod p) ^ j := by
        rw [← mul_pow]; norm_num
      rw [h16]; ring
    -- Numerator mod p is ∏_{t=0}^{2j-1} (2t + 1)
    have hnum_eq :
        ((∏ i ∈ Finset.range j, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ZMod p) =
        ∏ t ∈ Finset.range (2 * j), ((2 * t + 1 : ℕ) : ZMod p) := by
      have hgen : ∀ n : ℕ,
          ((∏ i ∈ Finset.range n, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ZMod p) =
          ∏ t ∈ Finset.range (2 * n), ((2 * t + 1 : ℕ) : ZMod p) := by
        intro n
        push_cast
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ]
          simp only [ZMod.natCast_self, mul_zero, sub_zero]
          push_cast; ring
      exact hgen j
    -- Key identity: (16^j * (j!)^2) * (m.choose (2j) * (2j).choose j * 4⁻¹^j) = ∏_{t=0}^{2j-1} (2t+1)
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h
      have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
      have := Nat.le_of_dvd (by decide) this
      have := hp.two_le; omega
    have hden_ne : (16 : ZMod p) ^ j * ((j.factorial : ZMod p)) ^ 2 ≠ 0 := by
      have h16ne : (16 : ZMod p) ≠ 0 := by
        rw [show (16 : ZMod p) = 4 * 4 by norm_num]; exact mul_ne_zero h4ne h4ne
      have hfne : (j.factorial : ZMod p) ≠ 0 := by
        intro h
        have : p ∣ j.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h
        have : p ≤ j := hp.dvd_factorial.mp this
        omega
      exact mul_ne_zero (pow_ne_zero j h16ne) (pow_ne_zero 2 hfne)
    have hprod_choose :
        ((m.choose (2 * j) : ZMod p) * ((2 * j).factorial : ZMod p)) =
        ∏ t ∈ Finset.range (2 * j), ((m : ZMod p) - (t : ZMod p)) := by
      have hnat : m.choose (2 * j) * (2 * j).factorial = Nat.descFactorial m (2 * j) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hdesc : ∀ n, (Nat.descFactorial m n : ZMod p) =
          ∏ t ∈ Finset.range n, ((m : ZMod p) - (t : ZMod p)) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
          by_cases hkm : k ≤ m
          · rw [Nat.cast_sub hkm]
          · have hlt : m < k := by omega
            have h0 : Nat.descFactorial m k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
            rw [h0, Nat.cast_zero] at ih
            rw [← ih, zero_mul, zero_mul]
      rw [← Nat.cast_mul, hnat, hdesc]
    have hodd_prod :
        (2 : ZMod p) ^ (2 * j) * ∏ t ∈ Finset.range (2 * j), ((m : ZMod p) - (t : ZMod p)) =
        ∏ t ∈ Finset.range (2 * j), ((2 * t + 1 : ℕ) : ZMod p) := by
      have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
        have h : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [h2m1, ZMod.natCast_self]
        push_cast at h
        linear_combination h
      have h1 : (2 : ZMod p) ^ (2 * j) * ∏ t ∈ Finset.range (2 * j), ((m : ZMod p) - (t : ZMod p)) =
          ∏ t ∈ Finset.range (2 * j), (-(2 * (t : ZMod p) + 1)) := by
        rw [show (2 : ZMod p) ^ (2 * j) = ∏ _t ∈ Finset.range (2 * j), (2 : ZMod p) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        linear_combination h2m
      rw [h1]
      have hneg : (∏ t ∈ Finset.range (2 * j), (-(2 * (t : ZMod p) + 1))) =
          (-1 : ZMod p) ^ (2 * j) * ∏ t ∈ Finset.range (2 * j), ((2 * t + 1 : ℕ) : ZMod p) := by
        rw [show (-1 : ZMod p) ^ (2 * j) = ∏ _t ∈ Finset.range (2 * j), (-1 : ZMod p) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        push_cast; ring
      rw [hneg, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2j_choose : ((2 * j).choose j : ZMod p) * ((j.factorial : ZMod p)) ^ 2 =
        ((2 * j).factorial : ZMod p) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      have h' : (2 * j).choose j * j.factorial ^ 2 = (2 * j).factorial := by
        simpa [show 2 * j - j = j by omega, mul_assoc, sq] using h
      have h'' := congrArg (Nat.cast (R := ZMod p)) h'
      push_cast at h''
      exact h''
    have hkey : ((16 : ZMod p) ^ j * ((j.factorial : ZMod p)) ^ 2) *
        ((m.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * ((4 : ZMod p)⁻¹) ^ j) =
        ∏ t ∈ Finset.range (2 * j), ((2 * t + 1 : ℕ) : ZMod p) := by
      have h16_4 : (16 : ZMod p) ^ j * ((4 : ZMod p)⁻¹) ^ j = (2 : ZMod p) ^ (2 * j) := by
        rw [← mul_pow, show (16 : ZMod p) = 4 * 4 by norm_num, mul_assoc,
          mul_inv_cancel₀ h4ne, mul_one, pow_mul]
        norm_num
      calc ((16 : ZMod p) ^ j * ((j.factorial : ZMod p)) ^ 2) *
            ((m.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * ((4 : ZMod p)⁻¹) ^ j)
          = ((16 : ZMod p) ^ j * ((4 : ZMod p)⁻¹) ^ j) *
            ((m.choose (2 * j) : ZMod p) * (((2 * j).choose j : ZMod p) * ((j.factorial : ZMod p)) ^ 2)) := by
              ring
        _ = (2 : ZMod p) ^ (2 * j) * ((m.choose (2 * j) : ZMod p) * ((2 * j).factorial : ZMod p)) := by
              rw [h16_4, h2j_choose]
        _ = (2 : ZMod p) ^ (2 * j) * ∏ t ∈ Finset.range (2 * j), ((m : ZMod p) - (t : ZMod p)) := by
              rw [hprod_choose]
        _ = ∏ t ∈ Finset.range (2 * j), ((2 * t + 1 : ℕ) : ZMod p) := hodd_prod
    rw [hnum_eq, hden_eq, ← hkey]
    rw [mul_comm ((16 : ZMod p) ^ j * _), mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  · simp only [hj4, ↓reduceIte]
    have h4j : p < 4 * j := by omega
    have hdvd : (p : ℤ) ∣ ∏ i ∈ Finset.range j, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) :=
      yQ_num_dvd_p hpodd h4j
    have h0 : ((∏ i ∈ Finset.range j, ((4 * (i : ℤ) + 1 - 2 * p) * (4 * (i : ℤ) + 3 - 2 * p)) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [h0, zero_mul]

@[category API, AMS 11]
private theorem coeff_f_pow_eq_sum_yQ {p : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1) :
    let R₁ := Quad5 (ZMod p)
    let w₁ : R₁ := Quad5.ofBase (4 : ZMod p)⁻¹ * (2 + Quad5.s)
    let f : PowerSeries R₁ :=
      PowerSeries.X * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + PowerSeries.C (2 + Quad5.s))
    PowerSeries.coeff (p - 1) (f ^ (p / 2)) =
      ∑ k ∈ Finset.range p, Quad5.ofBase (qToZMod p (yQ p k)) * w₁ ^ k := by
  intro R₁ w₁ f
  have : Fact p.Prime := ⟨hp⟩
  set m := p / 2
  have h2m : 2 * m = p - 1 := by omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
    have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
  have h4m : (4 : ZMod p) ^ m = 1 := by
    have h2p1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    calc (4 : ZMod p) ^ m = ((2 : ZMod p) ^ 2) ^ m := by norm_num
      _ = (2 : ZMod p) ^ (2 * m) := by rw [← pow_mul]
      _ = 1 := by rw [h2m, h2p1]
  have h2ps : (2 + Quad5.s : R₁) = Quad5.ofBase (4 : ZMod p) * w₁ := by
    simp only [w₁, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h4ne, map_one, one_mul]
  -- Expand coeff (p - 1) (f ^ m) = coeff m ((X^2 + 4*X + C(2+s))^m)
  have hf_pow : PowerSeries.coeff (p - 1) (f ^ m) =
      PowerSeries.coeff m ((PowerSeries.X ^ 2 + 4 * PowerSeries.X + PowerSeries.C (2 + Quad5.s : R₁)) ^ m) := by
    have h1 : f ^ m = PowerSeries.X ^ m * (PowerSeries.X ^ 2 + 4 * PowerSeries.X + PowerSeries.C (2 + Quad5.s : R₁)) ^ m := by
      simp only [f, mul_pow]
    rw [h1, PowerSeries.coeff_X_pow_mul']
    simp only [show m ≤ p - 1 by omega, ↓reduceIte, show p - 1 - m = m by omega]
  rw [hf_pow]
  have hsplit : PowerSeries.X ^ 2 + 4 * PowerSeries.X + PowerSeries.C (2 + Quad5.s : R₁) =
      (PowerSeries.X ^ 2 + PowerSeries.C (2 + Quad5.s : R₁)) + 4 * PowerSeries.X := by ring
  rw [hsplit, add_pow, map_sum]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      PowerSeries.coeff m
        ((PowerSeries.X ^ 2 + PowerSeries.C (2 + Quad5.s : R₁)) ^ i *
          (4 * PowerSeries.X) ^ (m - i) * (m.choose i : PowerSeries R₁)) =
      if i % 2 = 0 then
        (m.choose i : R₁) * (i.choose (i / 2) : R₁) * (4 : R₁) ^ (m - i) * (2 + Quad5.s : R₁) ^ (i / 2)
      else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [add_pow, Finset.sum_mul, Finset.sum_mul, map_sum]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        PowerSeries.coeff m
          ((PowerSeries.X ^ 2) ^ j * (PowerSeries.C (2 + Quad5.s : R₁)) ^ (i - j) *
            (i.choose j : PowerSeries R₁) * (4 * PowerSeries.X) ^ (m - i) *
            (m.choose i : PowerSeries R₁)) =
        if 2 * j = i then
          (m.choose i : R₁) * (i.choose j : R₁) * (4 : R₁) ^ (m - i) * (2 + Quad5.s : R₁) ^ (i - j)
        else 0 := by
      intro j hj
      simp only [Finset.mem_range] at hj
      have hre : (PowerSeries.X ^ 2) ^ j * (PowerSeries.C (2 + Quad5.s : R₁)) ^ (i - j) *
          (i.choose j : PowerSeries R₁) * (4 * PowerSeries.X) ^ (m - i) *
          (m.choose i : PowerSeries R₁) =
          PowerSeries.C ((m.choose i : R₁) * (i.choose j : R₁) * (4 : R₁) ^ (m - i) *
            (2 + Quad5.s : R₁) ^ (i - j)) * PowerSeries.X ^ (2 * j + (m - i)) := by
        rw [PowerSeries.C.map_mul, PowerSeries.C.map_mul, PowerSeries.C.map_mul,
          PowerSeries.C.map_pow, PowerSeries.C.map_pow, map_natCast, map_natCast, map_ofNat,
          mul_pow, ← pow_mul, pow_add]
        ring
      rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      have hiff : m = 2 * j + (m - i) ↔ 2 * j = i := by omega
      split_ifs with h1 h2 h2
      · simp
      · exfalso; exact h2 (hiff.mp h1)
      · exfalso; exact h1 (hiff.mpr h2)
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hj_mem : i / 2 ∈ Finset.range (i + 1) := by simp only [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (i / 2)]
      · simp only [show 2 * (i / 2) = i by omega, show i - i / 2 = i / 2 by omega, ↓reduceIte]
      · intro j _ hjne
        simp only [show ¬ (2 * j = i) by omega, ↓reduceIte]
      · intro h; exact absurd hj_mem h
    · simp only [hev, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      simp only [show ¬ (2 * j = i) by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner]
  -- Reindex even i = 2 * j for j ∈ range (p / 4 + 1)
  have hsum_even :
      (∑ i ∈ Finset.range (m + 1),
        if i % 2 = 0 then
          (m.choose i : R₁) * (i.choose (i / 2) : R₁) * (4 : R₁) ^ (m - i) * (2 + Quad5.s : R₁) ^ (i / 2)
        else 0) =
      ∑ j ∈ Finset.range (p / 4 + 1),
        (m.choose (2 * j) : R₁) * ((2 * j).choose j : R₁) * (4 : R₁) ^ (m - 2 * j) * (2 + Quad5.s : R₁) ^ j := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j1 _ j2 _ h; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro j _
      simp only [show 2 * j / 2 = j by omega]
  rw [hsum_even]
  -- Match RHS sum over k ∈ range p (terms with k > p / 4 vanish!)
  have hRHS_trunc :
      (∑ k ∈ Finset.range p, Quad5.ofBase (qToZMod p (yQ p k)) * w₁ ^ k) =
      ∑ j ∈ Finset.range (p / 4 + 1), Quad5.ofBase (qToZMod p (yQ p j)) * w₁ ^ j := by
    symm
    refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_range] at hj ⊢; omega) ?_
    intro k hk hk_not
    simp only [Finset.mem_range] at hk hk_not
    rw [qToZMod_p_yQ_eq hp hpodd hk]
    simp [show ¬ k ≤ p / 4 by omega]
  rw [hRHS_trunc]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hjp : j < p := by omega
  rw [qToZMod_p_yQ_eq hp hpodd hjp]
  simp only [show j ≤ p / 4 by omega, ↓reduceIte]
  rw [h2ps, mul_pow]
  have h4pow : (4 : R₁) ^ (m - 2 * j) * (Quad5.ofBase (4 : ZMod p)) ^ j =
      Quad5.ofBase (((4 : ZMod p)⁻¹) ^ j) := by
    have h4_eq : (4 : R₁) = Quad5.ofBase (4 : ZMod p) := by rw [map_ofNat]
    rw [h4_eq, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    have hle : 2 * j ≤ m := by omega
    have h1 : (4 : ZMod p) ^ (m - 2 * j) * (4 : ZMod p) ^ j * (4 : ZMod p) ^ j = 1 := by
      rw [← pow_add, ← pow_add, show m - 2 * j + j + j = m by omega, h4m]
    calc (4 : ZMod p) ^ (m - 2 * j) * (4 : ZMod p) ^ j
        = ((4 : ZMod p) ^ (m - 2 * j) * (4 : ZMod p) ^ j * (4 : ZMod p) ^ j) * ((4 : ZMod p)⁻¹) ^ j := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ h4ne, one_pow, mul_one]
      _ = ((4 : ZMod p)⁻¹) ^ j := by rw [h1, one_mul]
  calc (m.choose (2 * j) : R₁) * ((2 * j).choose j : R₁) * (4 : R₁) ^ (m - 2 * j) *
        (Quad5.ofBase (4 : ZMod p) ^ j * w₁ ^ j)
      = (m.choose (2 * j) : R₁) * ((2 * j).choose j : R₁) *
        ((4 : R₁) ^ (m - 2 * j) * Quad5.ofBase (4 : ZMod p) ^ j) * w₁ ^ j := by ring
    _ = (m.choose (2 * j) : R₁) * ((2 * j).choose j : R₁) *
        Quad5.ofBase (((4 : ZMod p)⁻¹) ^ j) * w₁ ^ j := by rw [h4pow]
    _ = Quad5.ofBase ((m.choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) * ((4 : ZMod p)⁻¹) ^ j) * w₁ ^ j := by
        simp only [map_mul, map_natCast]

@[category API, AMS 11]
private theorem sum_AQ_neg_quarter_eq_zero_mod_p2 {p : ℕ} (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ r ∈ Finset.range (p / 2 + 1),
      qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r = 0 := by
  have ⟨_, hp11, hpodd, hp2, _⟩ := p_mod_20_props h_mod
  set m := p / 2
  set R₂ := Quad5 (ZMod (p ^ 2))
  set w₂ : R₂ := Quad5.ofBase (4 : ZMod (p ^ 2))⁻¹ * (2 + Quad5.s)
  set S₂ : R₂ := ∑ k ∈ Finset.range p, Quad5.ofBase (qToZMod (p ^ 2) (yQ p k)) * w₂ ^ k
  have h4u2 : IsUnit (4 : ZMod (p ^ 2)) :=
    isUnit_natCast_zmod_pow hp (fun h => by
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
      have := Nat.le_of_dvd (by decide) this; omega)
  have h4_mul_inv : (4 : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2))⁻¹ = 1 := zmod_pow_mul_inv_cancel h4u2
  -- Step 1: red p S₂ = 0, so S₂ ^ 2 = 0
  have hred_S₂ : Quad5.red p S₂ = 0 := by
    have h4red : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (4 : ZMod (p ^ 2))⁻¹ = (4 : ZMod p)⁻¹ := by
      have : Fact p.Prime := ⟨hp⟩
      have h4ne : (4 : ZMod p) ≠ 0 := by
        intro h
        have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
        have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using this)
        have := Nat.le_of_dvd (by decide) this; omega
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) h4_mul_inv
      simp only [map_mul, map_ofNat, map_one] at h1
      calc ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (4 : ZMod (p ^ 2))⁻¹
          = (4 : ZMod p)⁻¹ * ((4 : ZMod p) *
              ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (4 : ZMod (p ^ 2))⁻¹) := by
            rw [← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
        _ = (4 : ZMod p)⁻¹ := by rw [h1, mul_one]
    have hw_red : Quad5.red p w₂ = Quad5.ofBase (4 : ZMod p)⁻¹ * (2 + Quad5.s) := by
      simp only [w₂, Quad5.red, map_mul, map_add, map_ofNat, Quad5.map_ofBase, Quad5.map_s, h4red]
    have hS_red : Quad5.red p S₂ =
        ∑ k ∈ Finset.range p, Quad5.ofBase (qToZMod p (yQ p k)) * (Quad5.ofBase (4 : ZMod p)⁻¹ * (2 + Quad5.s)) ^ k := by
      simp only [S₂, map_sum, map_mul, map_pow, hw_red]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [Quad5.red, Quad5.map_ofBase, zmod_castHom_qToZMod hp (pGood_yQ hp hp2 hk)]
    rw [hS_red, ← coeff_f_pow_eq_sum_yQ hp hpodd]
    exact coeff_p_sub_one_f_pow_eq_zero hp h_mod
  have hS₂_sq : S₂ ^ 2 = 0 := Quad5.red_eq_zero_sq p hp.ne_zero hred_S₂
  -- Step 2: Expand S₂ ^ 2 = ∑ r ≤ m, ofBase (qToZMod (p^2) (AQ p r)) * (4 * w₂ * (1 - w₂)) ^ r
  set F : Polynomial ℚ := ∑ r ∈ Finset.range (m + 1), Polynomial.C (AQ p r) * Polynomial.X ^ r
  set G : Polynomial ℚ := F.comp (4 * Polynomial.X * (1 - Polynomial.X))
  have hG_deg : G.natDegree < p := by
    have hF_deg : F.natDegree ≤ m := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun r hr => ?_⟩
      simp only [Finset.mem_range] at hr
      calc (Polynomial.C (AQ p r) * Polynomial.X ^ r).natDegree
          ≤ (Polynomial.C (AQ p r)).natDegree + (Polynomial.X ^ r).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + r := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ m := by omega
    have hz_deg : (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ).natDegree ≤ 2 := by
      compute_degree!
    have hcomp := Polynomial.natDegree_comp_le (p := F) (q := 4 * Polynomial.X * (1 - Polynomial.X))
    have hmul : F.natDegree * (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ).natDegree ≤ m * 2 :=
      Nat.mul_le_mul hF_deg hz_deg
    exact (hcomp.trans hmul).trans_lt (by omega)
  have hS₂_eq_G : S₂ ^ 2 =
      ∑ d ∈ Finset.range p, Quad5.ofBase (qToZMod (p ^ 2) (G.coeff d)) * w₂ ^ d := by
    rw [sq]
    simp only [S₂]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hdouble :
        (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
          Quad5.ofBase (qToZMod (p ^ 2) (yQ p i)) * w₂ ^ i *
            (Quad5.ofBase (qToZMod (p ^ 2) (yQ p j)) * w₂ ^ j)) =
        ∑ d ∈ Finset.range p,
          (∑ i ∈ Finset.range (d + 1),
            Quad5.ofBase (qToZMod (p ^ 2) (yQ p i) * qToZMod (p ^ 2) (yQ p (d - i)))) * w₂ ^ d := by
      have hterm : ∀ i j,
          Quad5.ofBase (qToZMod (p ^ 2) (yQ p i)) * w₂ ^ i *
            (Quad5.ofBase (qToZMod (p ^ 2) (yQ p j)) * w₂ ^ j) =
          Quad5.ofBase (qToZMod (p ^ 2) (yQ p i) * qToZMod (p ^ 2) (yQ p j)) * w₂ ^ (i + j) := by
        intro i j; rw [map_mul, pow_add]; ring
      simp_rw [hterm]
      rw [← Finset.sum_product']
      have hsplit :
          (∑ x ∈ Finset.range p ×ˢ Finset.range p,
            Quad5.ofBase (qToZMod (p ^ 2) (yQ p x.1) * qToZMod (p ^ 2) (yQ p x.2)) * w₂ ^ (x.1 + x.2)) =
          ∑ x ∈ (Finset.range p ×ˢ Finset.range p).filter (fun x => x.1 + x.2 < p),
            Quad5.ofBase (qToZMod (p ^ 2) (yQ p x.1) * qToZMod (p ^ 2) (yQ p x.2)) * w₂ ^ (x.1 + x.2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx_not => ?_
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, not_and, not_lt] at hx hx_not
        have hij : p ≤ x.1 + x.2 := hx_not hx
        rw [qToZMod_yQ_mul_eq_zero hp hpodd hx.1 hx.2 hij, map_zero, zero_mul]
      rw [hsplit]
      symm
      rw [Finset.sum_congr rfl (fun d _ => Finset.sum_mul _ _ _)]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hs ⊢
        omega
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hs1 hs2
        have h1 : s1.2 = s2.2 := congrArg Prod.fst heq
        have h2 : s1.1 - s1.2 = s2.1 - s2.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (by rw [h1])
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        exact ⟨⟨x.1 + x.2, x.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
          by ext <;> simp⟩
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        rw [show s.2 + (s.1 - s.2) = s.1 by omega]
    rw [hdouble]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at hd
    congr 1
    rw [← map_sum]
    congr 1
    rw [← sum_yQ_mul_eq_G_coeff hpodd d hd]
    rw [qToZMod_sum hp (Finset.range (d + 1)) (fun i => yQ p i * yQ p (d - i))
      (fun i hi => pGood_mul hp (pGood_yQ hp hp2 (by simp at hi; omega))
        (pGood_yQ hp hp2 (by simp at hi; omega)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact (qToZMod_mul hp (pGood_yQ hp hp2 (by omega)) (pGood_yQ hp hp2 (by omega))).symm
  -- Step 3: Show ∑ d < p, ofBase (qToZMod (p^2) (G.coeff d)) * w₂^d = ∑ r ≤ m, ofBase (qToZMod (p^2) (AQ p r)) * (4 * w₂ * (1 - w₂))^r
  have hG_eq_F :
      (∑ d ∈ Finset.range p, Quad5.ofBase (qToZMod (p ^ 2) (G.coeff d)) * w₂ ^ d) =
      ∑ r ∈ Finset.range (m + 1), Quad5.ofBase (qToZMod (p ^ 2) (AQ p r)) * (4 * w₂ * (1 - w₂)) ^ r := by
    -- Express G.coeff d as sum over r ≤ m of AQ p r * ((4*X*(1-X))^r).coeff d
    have hG_coeff_eq : ∀ d, G.coeff d =
        ∑ r ∈ Finset.range (m + 1), AQ p r * ((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) ^ r).coeff d := by
      intro d
      simp only [G, F, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    have hpoly_int : ∀ r d,
        (((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) ^ r).coeff d) =
        ((((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r).coeff d : ℤ) : ℚ) := by
      intro r d
      have hmap : Polynomial.map (Int.castRingHom ℚ) ((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r) =
          (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) ^ r := by
        simp [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat]
      rw [← hmap, Polynomial.coeff_map]; rfl
    have hG_term : ∀ d, qToZMod (p ^ 2) (G.coeff d) =
        ∑ r ∈ Finset.range (m + 1),
          qToZMod (p ^ 2) (AQ p r) *
            ((((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r).coeff d : ℤ) : ZMod (p ^ 2)) := by
      intro d
      rw [hG_coeff_eq d]
      rw [qToZMod_sum hp (Finset.range (m + 1)) _ (fun r hr => by
        simp only [Finset.mem_range] at hr
        rw [hpoly_int r d]
        exact pGood_mul hp (pGood_AQ hp hp2 (by omega)) (pGood_intCast p hp _))]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_range] at hr
      rw [hpoly_int r d, qToZMod_mul hp (pGood_AQ hp hp2 (by omega)) (pGood_intCast p hp _),
        qToZMod_intCast hp]
    simp_rw [hG_term, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hpull : (∑ d ∈ Finset.range p,
        Quad5.ofBase (qToZMod (p ^ 2) (AQ p r) *
          ((((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r).coeff d : ℤ) : ZMod (p ^ 2))) * w₂ ^ d) =
        Quad5.ofBase (qToZMod (p ^ 2) (AQ p r)) *
          ∑ d ∈ Finset.range p,
            ((((4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r).coeff d : ℤ) : R₂) * w₂ ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_intCast]; ring
    rw [hpull]
    congr 1
    set QZ : Polynomial ℤ := (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ) ^ r
    have hQZ_deg : QZ.natDegree < p := by
      have h1 : (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ).natDegree ≤ 2 := by
        compute_degree!
      have h2 := Polynomial.natDegree_pow_le (p := (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ)) (n := r)
      have h3 : r * (4 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℤ).natDegree ≤ r * 2 :=
        Nat.mul_le_mul_left r h1
      exact (h2.trans h3).trans_lt (by omega)
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' QZ hQZ_deg
    have heval := congrArg (Polynomial.aeval w₂) hsum
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X, eq_intCast,
      map_intCast] at heval
    have hlhs : Polynomial.aeval w₂ QZ = (4 * w₂ * (1 - w₂)) ^ r := by
      simp only [QZ, map_pow, map_mul, map_sub, map_one, map_ofNat, Polynomial.aeval_X]
    rw [hlhs] at heval
    exact heval.symm
  -- Step 4: Compute 4 * w₂ * (1 - w₂) = Quad5.ofBase (-(4 : ZMod (p^2))⁻¹)
  have h4w : 4 * w₂ * (1 - w₂) = Quad5.ofBase (-(4 : ZMod (p ^ 2))⁻¹) := by
    have h4_of : (4 : R₂) = Quad5.ofBase (4 : ZMod (p ^ 2)) := by rw [map_ofNat]
    have h4w_eq : 4 * w₂ = 2 + Quad5.s := by
      simp only [w₂, h4_of, ← mul_assoc, ← map_mul, h4_mul_inv, map_one, one_mul]
    have h1mw : 4 * (1 - w₂) = 2 - Quad5.s := by
      linear_combination -h4w_eq
    have hprod : (4 * w₂) * (4 * (1 - w₂)) = -1 := by
      rw [h4w_eq, h1mw]
      have : (2 + (Quad5.s : R₂)) * (2 - Quad5.s) = 4 - (Quad5.s : R₂) ^ 2 := by ring
      rw [this, Quad5.s_sq]; norm_num
    calc 4 * w₂ * (1 - w₂)
        = Quad5.ofBase (4 : ZMod (p ^ 2))⁻¹ * ((4 * w₂) * (4 * (1 - w₂))) := by
          have : Quad5.ofBase (4 : ZMod (p ^ 2))⁻¹ * (4 : R₂) = 1 := by
            rw [h4_of, ← map_mul, mul_comm, h4_mul_inv, map_one]
          linear_combination (4 * w₂ * (1 - w₂)) * this.symm
      _ = Quad5.ofBase (4 : ZMod (p ^ 2))⁻¹ * (-1) := by rw [hprod]
      _ = Quad5.ofBase (-(4 : ZMod (p ^ 2))⁻¹) := by rw [map_neg]; ring
  -- Conclude by taking .re
  have hzero : (∑ r ∈ Finset.range (m + 1),
      Quad5.ofBase (qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r)) = 0 := by
    calc (∑ r ∈ Finset.range (m + 1),
            Quad5.ofBase (qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r))
        = ∑ r ∈ Finset.range (m + 1), Quad5.ofBase (qToZMod (p ^ 2) (AQ p r)) * (4 * w₂ * (1 - w₂)) ^ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [h4w, map_mul, map_pow]
      _ = S₂ ^ 2 := by rw [← hG_eq_F, ← hS₂_eq_G]
      _ = 0 := hS₂_sq
  have hzero' : Quad5.ofBase (∑ r ∈ Finset.range (m + 1),
      qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r) = 0 := by
    rw [map_sum]; exact hzero
  have hre := congrArg Quad5.re hzero'
  simp only [Quad5.ofBase_re, Quad5.zero_re] at hre
  exact hre

end PerturbedClausen

/- ### Section 4: Binomial telescoping bridge to `OeisA179524.conjecture3` -/

private def U (N k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, (n.choose k : ℤ) ^ 2

private def S (p j : ℕ) : ℤ :=
  ((2 * j).choose j : ℤ) ^ 2 * U p (2 * j)

@[category API, AMS 11]
private theorem a_eq_sum_central (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n / 2 + 1),
      (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (n.choose (2 * j) : ℤ) ^ 2 := by
  unfold a
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) := by
    intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hmul : n.choose (2 * j) * (2 * j).choose j = n.choose j * (n - j).choose j := by
      have h := Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)
      simpa [show 2 * j - j = j by omega] using h
    have hmulZ : (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) =
        (n.choose j : ℤ) * ((n - j).choose j : ℤ) := by exact_mod_cast hmul
    calc (-4 : ℤ) ^ j * (n.choose j : ℤ) ^ 2 * ((n - j).choose j : ℤ) ^ 2
        = (-4 : ℤ) ^ j * ((n.choose j : ℤ) * ((n - j).choose j : ℤ)) ^ 2 := by ring
      _ = (-4 : ℤ) ^ j * ((n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hmulZ]
      _ = (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (n.choose (2 * j) : ℤ) ^ 2 := by ring
  · intro k hk hk_not
    simp only [Finset.mem_range] at hk hk_not
    have h0 : (n - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

@[category API, AMS 11]
private theorem sum_a_eq_sum_S (p : ℕ) :
    ∑ n ∈ Finset.range p, a n = ∑ j ∈ Finset.range (p / 2 + 1), (-4 : ℤ) ^ j * S p j := by
  have ha_ext : ∀ n ∈ Finset.range p,
      a n = ∑ j ∈ Finset.range (p / 2 + 1),
        (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * (n.choose (2 * j) : ℤ) ^ 2 := by
    intro n hn
    simp only [Finset.mem_range] at hn
    rw [a_eq_sum_central n]
    refine Finset.sum_subset (fun j hj => by simp only [Finset.mem_range] at hj ⊢; omega) ?_
    intro j hj hj_not
    simp only [Finset.mem_range] at hj hj_not
    have h0 : n.choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  rw [Finset.sum_congr rfl ha_ext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [S, U, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

@[category API, AMS 11]
private theorem choose_sq_telescope (n k : ℕ) :
    2 * (2 * (k : ℤ) + 3) * (n.choose (k + 1) : ℤ) ^ 2 - ((k : ℤ) + 1) * (n.choose k : ℤ) ^ 2 =
    (2 * ((n : ℤ) + 1) - 3 * (k : ℤ) - 3) * ((n + 1).choose (k + 1) : ℤ) ^ 2 -
      (2 * (n : ℤ) - 3 * (k : ℤ) - 3) * (n.choose (k + 1) : ℤ) ^ 2 := by
  have h1N : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have h1 : ((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ) = ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    have h : (((n + 1) * n.choose k : ℕ) : ℤ) = (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h1N
    push_cast at h; linarith
  have hadd : ((n + 1).choose (k + 1) : ℤ) = (n.choose k : ℤ) + (n.choose (k + 1) : ℤ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  have h2 : ((k : ℤ) + 1) * (n.choose (k + 1) : ℤ) = ((n : ℤ) - (k : ℤ)) * (n.choose k : ℤ) := by
    linear_combination h1 - ((k : ℤ) + 1) * hadd
  have hk_ne : ((k : ℤ) + 1) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk_ne
  linear_combination
    (2 * (n : ℤ) + (k : ℤ) + 3) *
      (((k : ℤ) + 1) * (n.choose (k + 1) : ℤ) + ((n : ℤ) - (k : ℤ)) * (n.choose k : ℤ)) * h2 -
    (2 * ((n : ℤ) + 1) - 3 * (k : ℤ) - 3) *
      (((k : ℤ) + 1) * ((n + 1).choose (k + 1) : ℤ) + ((n : ℤ) + 1) * (n.choose k : ℤ)) * h1

@[category API, AMS 11]
private theorem U_telescope (N k : ℕ) :
    2 * (2 * (k : ℤ) + 3) * U N (k + 1) - ((k : ℤ) + 1) * U N k =
    (2 * (N : ℤ) - 3 * (k : ℤ) - 3) * (N.choose (k + 1) : ℤ) ^ 2 := by
  induction N with
  | zero => simp [U, Nat.choose_zero_succ]
  | succ N ih =>
    simp only [U, Finset.sum_range_succ] at ih ⊢
    have ht := choose_sq_telescope N k
    push_cast
    linarith

@[category API, AMS 11]
private theorem U_recurrence_mod_p2 {p k : ℕ} (hp : p.Prime) (hk : k + 1 < p) :
    2 * (2 * (k : ZMod (p ^ 2)) + 3) * (U p (k + 1) : ZMod (p ^ 2)) =
    ((k : ZMod (p ^ 2)) + 1) * (U p k : ZMod (p ^ 2)) := by
  have htel := congrArg (Int.cast (R := ZMod (p ^ 2))) (U_telescope p k)
  push_cast at htel
  have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
  have hdvd2 : (p ^ 2 : ℤ) ∣ (p.choose (k + 1) : ℤ) ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : ℤ) ^ 2, ?_⟩
    have hcZ : (p.choose (k + 1) : ℤ) = (p : ℤ) * (c : ℤ) := by exact_mod_cast hc
    rw [hcZ]; ring
  have hzero : ((p.choose (k + 1) : ZMod (p ^ 2)) ^ 2) = 0 := by
    have hz : (((p.choose (k + 1) : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hdvd2
    simpa using hz
  rw [hzero, mul_zero] at htel
  exact sub_eq_zero.mp htel

@[category API, AMS 11]
private theorem central_choose_step (j : ℕ) :
    ((j : ℤ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℤ) =
    2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by
  have h1 : (2 * j + 2) * (2 * j + 1).choose j = (2 * j + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (2 * j + 1) j
  have h2 : (2 * j + 1) * (2 * j).choose j = (2 * j + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (2 * j) j
  have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym] at h2
  have h3 : (2 * j + 2).choose (j + 1) = 2 * (2 * j + 1).choose j := by
    have hmul : (j + 1) * (2 * j + 2).choose (j + 1) = (j + 1) * (2 * (2 * j + 1).choose j) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hN : (j + 1) * (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
    have h2j2 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h2j2, h3]
    linarith
  exact_mod_cast hN

@[category API, AMS 11]
private theorem S_recurrence_mod_p2 {p r : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1) (hr : r < p / 2) :
    16 * ((r : ZMod (p ^ 2)) + 1) * (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
        ((r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) * (S p (p / 2 - (r + 1)) : ZMod (p ^ 2)) =
    (4 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
        (4 * (r : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
        (2 * (r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) * (S p (p / 2 - r) : ZMod (p ^ 2)) := by
  set m := p / 2
  set j := m - (r + 1)
  have hj1 : j + 1 = m - r := by omega
  have h2j_lt : 2 * j + 2 < p := by omega
  have hU1 := U_recurrence_mod_p2 hp (k := 2 * j) (by omega)
  have hU2 := U_recurrence_mod_p2 hp (k := 2 * j + 1) (by omega)
  push_cast at hU1 hU2
  have hU2step :
      4 * (4 * (j : ZMod (p ^ 2)) + 3) * (4 * (j : ZMod (p ^ 2)) + 5) *
        (U p (2 * (j + 1)) : ZMod (p ^ 2)) =
      (2 * (j : ZMod (p ^ 2)) + 1) * (2 * (j : ZMod (p ^ 2)) + 2) *
        (U p (2 * j) : ZMod (p ^ 2)) := by
    have hidx : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [hidx]
    linear_combination 2 * (4 * (j : ZMod (p ^ 2)) + 3) * hU2 +
      (2 * (j : ZMod (p ^ 2)) + 2) * hU1
  have hC : ((j : ZMod (p ^ 2)) + 1) * ((2 * (j + 1)).choose (j + 1) : ZMod (p ^ 2)) =
      2 * (2 * (j : ZMod (p ^ 2)) + 1) * ((2 * j).choose j : ZMod (p ^ 2)) := by
    have h := congrArg (Int.cast (R := ZMod (p ^ 2))) (central_choose_step j)
    simpa using h
  have hCsq : ((j : ZMod (p ^ 2)) + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) : ZMod (p ^ 2)) ^ 2 =
      4 * (2 * (j : ZMod (p ^ 2)) + 1) ^ 2 * ((2 * j).choose j : ZMod (p ^ 2)) ^ 2 := by
    linear_combination
      (((j : ZMod (p ^ 2)) + 1) * ((2 * (j + 1)).choose (j + 1) : ZMod (p ^ 2)) +
        2 * (2 * (j : ZMod (p ^ 2)) + 1) * ((2 * j).choose j : ZMod (p ^ 2))) * hC
  have hS_pre :
      (4 * ((j : ZMod (p ^ 2)) + 1)) *
        ((4 * (j : ZMod (p ^ 2)) + 3) * (4 * (j : ZMod (p ^ 2)) + 5) * ((j : ZMod (p ^ 2)) + 1) *
          (S p (j + 1) : ZMod (p ^ 2))) =
      (4 * ((j : ZMod (p ^ 2)) + 1)) *
        (2 * (2 * (j : ZMod (p ^ 2)) + 1) ^ 3 * (S p j : ZMod (p ^ 2))) := by
    simp only [S, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination
      ((j : ZMod (p ^ 2)) + 1) ^ 2 * ((2 * (j + 1)).choose (j + 1) : ZMod (p ^ 2)) ^ 2 * hU2step +
      (2 * (j : ZMod (p ^ 2)) + 1) * (2 * (j : ZMod (p ^ 2)) + 2) * (U p (2 * j) : ZMod (p ^ 2)) * hCsq
  have h4u : IsUnit (4 : ZMod (p ^ 2)) :=
    isUnit_natCast_zmod_pow hp (fun h => by
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
      have := Nat.le_of_dvd (by decide) this; omega)
  have hj1u : IsUnit ((j : ZMod (p ^ 2)) + 1) := by
    have hnot : ¬ p ∣ (j + 1) := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    simpa using isUnit_natCast_zmod_pow (k := 2) hp hnot
  have hS_j :
      (4 * (j : ZMod (p ^ 2)) + 3) * (4 * (j : ZMod (p ^ 2)) + 5) * ((j : ZMod (p ^ 2)) + 1) *
        (S p (j + 1) : ZMod (p ^ 2)) =
      2 * (2 * (j : ZMod (p ^ 2)) + 1) ^ 3 * (S p j : ZMod (p ^ 2)) :=
    (h4u.mul hj1u).mul_left_cancel hS_pre
  have h2j_rel : 2 * (j : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 3 - 2 * (r : ZMod (p ^ 2)) := by
    have hnat : 2 * j + 3 + 2 * r = p := by omega
    have hz : ((2 * j + 3 + 2 * r : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) :=
      congrArg Nat.cast hnat
    push_cast at hz
    linear_combination hz
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have hz : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    simpa only [Nat.cast_pow] using hz
  rw [← hj1]
  -- Eliminate j in favor of p and r using 2*j = p - 3 - 2*r, and use p^2 = 0 in ZMod (p^2)
  have hS_2j :
      (2 * (2 * (j : ZMod (p ^ 2))) + 3) * (2 * (2 * (j : ZMod (p ^ 2))) + 5) *
          (2 * (j : ZMod (p ^ 2)) + 2) * (S p (j + 1) : ZMod (p ^ 2)) =
      4 * (2 * (j : ZMod (p ^ 2)) + 1) ^ 3 * (S p j : ZMod (p ^ 2)) := by
    linear_combination 2 * hS_j
  rw [h2j_rel] at hS_2j
  linear_combination -hS_2j.symm -
    4 * (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) * (S p j : ZMod (p ^ 2)) * hp2_zero

@[category API, AMS 11]
private theorem AQ_recurrence_mod_p2 {p r : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1) (hr : r < p / 2) :
    16 * ((r : ZMod (p ^ 2)) + 1) * (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
        ((r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) * qToZMod (p ^ 2) (AQ p (r + 1)) =
    (4 * (r : ZMod (p ^ 2)) + 1 - 2 * (p : ZMod (p ^ 2))) *
        (4 * (r : ZMod (p ^ 2)) + 3 - 2 * (p : ZMod (p ^ 2))) *
        (2 * (r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) * qToZMod (p ^ 2) (AQ p r) := by
  have hp2 : p ≠ 2 := by omega
  have hrec := AQ_recurrence hpodd hr
  have hQ :
      ((16 * ((r : ℤ) + 1) * (2 * (r : ℤ) + 2 - (p : ℤ)) * ((r : ℤ) + 1 - (p : ℤ)) : ℤ) : ℚ) *
        AQ p (r + 1) =
      (((4 * (r : ℤ) + 1 - 2 * (p : ℤ)) * (4 * (r : ℤ) + 3 - 2 * (p : ℤ)) *
        (2 * (r : ℤ) + 1 - (p : ℤ)) : ℤ) : ℚ) * AQ p r := by
    unfold aQ bQ cQ at hrec
    push_cast at hrec ⊢
    linear_combination 32 * hrec
  have hZ := congrArg (qToZMod (p ^ 2)) hQ
  rw [qToZMod_mul hp (pGood_intCast p hp _) (pGood_AQ hp hp2 (by omega)),
      qToZMod_mul hp (pGood_intCast p hp _) (pGood_AQ hp hp2 (by omega)),
      qToZMod_intCast hp, qToZMod_intCast hp] at hZ
  push_cast at hZ
  exact hZ

@[category API, AMS 11]
private theorem S_eq_S_top_mul_AQ {p r : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1) (hr : r ≤ p / 2) :
    (S p (p / 2 - r) : ZMod (p ^ 2)) =
    (S p (p / 2) : ZMod (p ^ 2)) * qToZMod (p ^ 2) (AQ p r) := by
  induction r with
  | zero =>
    simp [AQ_zero, qToZMod]
  | succ r ih =>
    have hr_lt : r < p / 2 := by omega
    have hS := S_recurrence_mod_p2 hp hpodd hr_lt
    have hA := AQ_recurrence_mod_p2 hp hpodd hr_lt
    have hcomb :
        (16 * ((r : ZMod (p ^ 2)) + 1) * (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
          ((r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          (S p (p / 2 - (r + 1)) : ZMod (p ^ 2)) =
        (16 * ((r : ZMod (p ^ 2)) + 1) * (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) *
          ((r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2)))) *
          ((S p (p / 2) : ZMod (p ^ 2)) * qToZMod (p ^ 2) (AQ p (r + 1))) := by
      rw [hS, ih (by omega)]
      linear_combination -(S p (p / 2) : ZMod (p ^ 2)) * hA
    have h16u : IsUnit (16 : ZMod (p ^ 2)) :=
      isUnit_natCast_zmod_pow hp (fun h => by
        have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using h)
        have := Nat.le_of_dvd (by decide) this; omega)
    have hr1u : IsUnit ((r : ZMod (p ^ 2)) + 1) := by
      have hnot : ¬ p ∣ (r + 1) := fun h => by
        have := Nat.le_of_dvd (by omega) h; omega
      simpa using isUnit_natCast_zmod_pow (k := 2) hp hnot
    have h2r2u : IsUnit (2 * (r : ZMod (p ^ 2)) + 2 - (p : ZMod (p ^ 2))) := by
      have hnot : ¬ (p : ℤ) ∣ (2 * (r : ℤ) + 2 - (p : ℤ)) := by
        intro hd
        have hd1 : (p : ℤ) ∣ (2 * (r : ℤ) + 2) := by
          have : 2 * (r : ℤ) + 2 = (2 * (r : ℤ) + 2 - (p : ℤ)) + (p : ℤ) := by ring
          rw [this]; exact dvd_add hd (dvd_refl _)
        have hdn : p ∣ (2 * r + 2) := by exact_mod_cast hd1
        have := Nat.le_of_dvd (by omega) hdn; omega
      simpa using isUnit_intCast_zmod_pow (k := 2) hp hnot
    have hr1pu : IsUnit ((r : ZMod (p ^ 2)) + 1 - (p : ZMod (p ^ 2))) := by
      have hnot : ¬ (p : ℤ) ∣ ((r : ℤ) + 1 - (p : ℤ)) := by
        intro hd
        have hd1 : (p : ℤ) ∣ ((r : ℤ) + 1) := by
          have : (r : ℤ) + 1 = ((r : ℤ) + 1 - (p : ℤ)) + (p : ℤ) := by ring
          rw [this]; exact dvd_add hd (dvd_refl _)
        have hdn : p ∣ (r + 1) := by exact_mod_cast hd1
        have := Nat.le_of_dvd (by omega) hdn; omega
      simpa using isUnit_intCast_zmod_pow (k := 2) hp hnot
    exact (((h16u.mul hr1u).mul h2r2u).mul hr1pu).mul_left_cancel hcomb

/--
If $p$ is a prime with $p \equiv 11, 13, 17, 19 \pmod{20}$,
then $\sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
@[category research solved, AMS 11]
theorem conjecture3 (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  have ⟨_, _, hpodd, _, _⟩ := p_mod_20_props h_mod
  set m := p / 2
  rw [Int.modEq_zero_iff_dvd]
  have hp2_cast : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by push_cast; ring
  rw [← hp2_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [sum_a_eq_sum_S p]
  push_cast
  have hrefl := Finset.sum_range_reflect
    (fun j => (-4 : ZMod (p ^ 2)) ^ j * (S p j : ZMod (p ^ 2))) (m + 1)
  rw [← hrefl]
  have h4u : IsUnit (4 : ZMod (p ^ 2)) :=
    isUnit_natCast_zmod_pow hp (fun h => by
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
      have := Nat.le_of_dvd (by decide) this; omega)
  have h4mul : (-4 : ZMod (p ^ 2)) * (-(4 : ZMod (p ^ 2))⁻¹) = 1 := by
    have h := zmod_pow_mul_inv_cancel h4u
    linear_combination h
  have hsum_eq :
      ∑ r ∈ Finset.range (m + 1),
        (-4 : ZMod (p ^ 2)) ^ (m + 1 - 1 - r) * (S p (m + 1 - 1 - r) : ZMod (p ^ 2)) =
      (-4 : ZMod (p ^ 2)) ^ m * (S p m : ZMod (p ^ 2)) *
        ∑ r ∈ Finset.range (m + 1),
          qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have hidx : m + 1 - 1 - r = m - r := by omega
    rw [hidx, S_eq_S_top_mul_AQ hp hpodd (by omega)]
    have hpow : (-4 : ZMod (p ^ 2)) ^ m * (-(4 : ZMod (p ^ 2))⁻¹) ^ r =
        (-4 : ZMod (p ^ 2)) ^ (m - r) := by
      calc (-4 : ZMod (p ^ 2)) ^ m * (-(4 : ZMod (p ^ 2))⁻¹) ^ r
          = (-4 : ZMod (p ^ 2)) ^ (m - r) * (-4 : ZMod (p ^ 2)) ^ r *
              (-(4 : ZMod (p ^ 2))⁻¹) ^ r := by
            rw [← pow_add, show m - r + r = m by omega]
        _ = (-4 : ZMod (p ^ 2)) ^ (m - r) *
              ((-4 : ZMod (p ^ 2)) * (-(4 : ZMod (p ^ 2))⁻¹)) ^ r := by
            rw [mul_assoc, ← mul_pow]
        _ = (-4 : ZMod (p ^ 2)) ^ (m - r) := by rw [h4mul, one_pow, mul_one]
    calc (-4 : ZMod (p ^ 2)) ^ (m - r) *
          ((S p m : ZMod (p ^ 2)) * qToZMod (p ^ 2) (AQ p r))
        = ((-4 : ZMod (p ^ 2)) ^ m * (-(4 : ZMod (p ^ 2))⁻¹) ^ r) *
          ((S p m : ZMod (p ^ 2)) * qToZMod (p ^ 2) (AQ p r)) := by rw [hpow]
      _ = (-4 : ZMod (p ^ 2)) ^ m * (S p m : ZMod (p ^ 2)) *
          (qToZMod (p ^ 2) (AQ p r) * (-(4 : ZMod (p ^ 2))⁻¹) ^ r) := by ring
  rw [hsum_eq, sum_AQ_neg_quarter_eq_zero_mod_p2 hp h_mod, mul_zero]


/--
$\sum_{k=0}^{n-1}(20k+17)a(k) \equiv 0 \pmod n$ for all $n=1,2,3,\dots$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
@[category research open, AMS 11]
theorem conjecture4 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k) := by
  sorry

/--
$\sum_{k=0}^{p-1}(20k+17)a(k) \equiv p(10(-1/p)+7) \pmod{p^2}$ for any odd prime $p$.
- _Zhi-Wei Sun_, Jul 01 2010
-/
@[category research open, AMS 11]
theorem conjecture5 (p : ℕ) [hp : Fact p.Prime] (_hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p, ((20 * (k : ℤ) + 17) * a k)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2] := by
  sorry

end OeisA179524
