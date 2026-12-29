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
# Imaginary part of $\prod_{k=0}^n (1 + k \cdot i)$, $i = \sqrt{-1}$

*References:*
- [A105751](https://oeis.org/A105751)
-/

@[expose] public section

open Complex Filter Topology Nat

namespace OeisA105751

/--
The primary defining sequence `a`.
a n is the imaginary part of $\prod_{k=0}^n (1 + k \cdot i)$, where $i = \sqrt{-1}$.
-/
noncomputable def a (n : ℕ) : ℤ :=
  let productTerm (k : ℕ) : ℂ := 1 + (k : ℂ) * I
  Int.floor (((Finset.range (n + 1)).prod productTerm).im)

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  delta a; norm_num [Finset.prod]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  delta a; norm_num [Finset.prod]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  delta a; norm_num [Finset.prod]

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by
  delta a; norm_num [Finset.prod]

@[category test, AMS 11]
theorem a_4 : a 4 = -40 := by
  delta a; norm_num [Finset.prod]

private def reIm : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (r, im) := reIm n
    (r - (n + 1 : ℤ) * im, im + (n + 1 : ℤ) * r)

/--
Numerical calculation suggests that a similar division holds in this case.
Type 1: primes p that do not divide any element of the sequence {$a(n)$}.
In this case, unlike in A105750, the set of type 1 primes is empty;
that is, every prime p divides some term of this sequence.

Note: The triangular number n*(n+1)/2 divides $a(n)$ (see A164652).
In particular, if $p$ is an odd prime then $p$ divides $a(p)$. For $p=2$, $2$ divides $a(4)=-40$.
-/
@[category textbook, AMS 11]
theorem prime_divides_some_term (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, a n ≠ 0 ∧ (p : ℤ) ∣ a n := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨4, by rw [a_4]; decide, by rw [a_4]; decide⟩
  · have prod_eq_reIm : ∀ n : ℕ,
        (Finset.range (n + 1)).prod (fun k : ℕ => (1 : ℂ) + (k : ℂ) * I) =
          ((reIm n).1 : ℂ) + ((reIm n).2 : ℂ) * I := by
      intro n
      induction n with
      | zero => simp [reIm]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih]
        simp only [reIm]
        push_cast
        linear_combination ((n : ℂ) + 1) * ((reIm n).2 : ℂ) * Complex.I_sq
    have a_eq_reIm_snd : ∀ n : ℕ, a n = (reIm n).2 := by
      intro n
      unfold a
      dsimp only
      rw [prod_eq_reIm]
      have him : (((reIm n).1 : ℂ) + ((reIm n).2 : ℂ) * I).im = ((reIm n).2 : ℝ) := by
        simp
      rw [him, Int.floor_intCast]
    have reIm_sq_pos : ∀ n : ℕ, 0 < (reIm n).1 ^ 2 + (reIm n).2 ^ 2 := by
      intro n
      induction n with
      | zero => simp [reIm]
      | succ n ih =>
        simp only [reIm]
        have h : ((reIm n).1 - ((n : ℤ) + 1) * (reIm n).2) ^ 2 +
            ((reIm n).2 + ((n : ℤ) + 1) * (reIm n).1) ^ 2 =
            (1 + ((n : ℤ) + 1) ^ 2) * ((reIm n).1 ^ 2 + (reIm n).2 ^ 2) := by ring
        rw [h]
        exact mul_pos (by positivity) ih
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    set m := p / 2
    have hpm : p = 2 * m + 1 := by omega
    let ImDiv : ℂ → Prop := fun z => ∃ x y : ℤ, z = (x : ℂ) + (((p : ℤ) * y : ℤ) : ℂ) * I
    have imDiv_one : ImDiv 1 := ⟨1, 0, by simp⟩
    have imDiv_mul : ∀ {z₁ z₂ : ℂ}, ImDiv z₁ → ImDiv z₂ → ImDiv (z₁ * z₂) := by
      rintro z₁ z₂ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
      refine ⟨x₁ * x₂ - (p : ℤ) * (p : ℤ) * y₁ * y₂, x₁ * y₂ + x₂ * y₁, ?_⟩
      push_cast
      linear_combination (p : ℂ) ^ 2 * (y₁ : ℂ) * (y₂ : ℂ) * Complex.I_sq
    have imDiv_pair : ∀ {k : ℕ}, k ≤ p →
        ImDiv (((1 : ℂ) + (k : ℂ) * I) * ((1 : ℂ) + ((p - k : ℕ) : ℂ) * I)) := by
      intro k hk
      refine ⟨1 - (k : ℤ) * ((p - k : ℕ) : ℤ), 1, ?_⟩
      have hpk : ((p - k : ℕ) : ℂ) = (p : ℂ) - (k : ℂ) := Nat.cast_sub hk
      push_cast
      rw [hpk]
      linear_combination ((k : ℂ) * ((p : ℂ) - (k : ℂ))) * Complex.I_sq
    have hdvd_prev : (p : ℤ) ∣ a (2 * m) := by
      rw [a_eq_reIm_snd]
      let f : ℕ → ℂ := fun k => (1 : ℂ) + (k : ℂ) * I
      have hprod : (Finset.range (2 * m + 1)).prod f =
          (Finset.range m).prod (fun k => f (k + 1) * f (p - (k + 1))) := by
        rw [Finset.prod_range_succ']
        simp only [f, Nat.cast_zero, zero_mul, add_zero, mul_one]
        rw [two_mul, Finset.prod_range_add, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_range_reflect (fun k => (1 : ℂ) + ((m + k + 1 : ℕ) : ℂ) * I) m]
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hidx : m + (m - 1 - k) + 1 = p - (k + 1) := by omega
        rw [hidx]
      have hdiv : ImDiv ((Finset.range (2 * m + 1)).prod f) := by
        rw [hprod]
        refine Finset.prod_induction _ ImDiv (fun _ _ ha hb => imDiv_mul ha hb) imDiv_one ?_
        intro k hk
        rw [Finset.mem_range] at hk
        exact imDiv_pair (by omega)
      rcases hdiv with ⟨x, y, hxy⟩
      have hre : (Finset.range (2 * m + 1)).prod f =
          ((reIm (2 * m)).1 : ℂ) + ((reIm (2 * m)).2 : ℂ) * I := prod_eq_reIm (2 * m)
      have him : (((reIm (2 * m)).1 : ℂ) + ((reIm (2 * m)).2 : ℂ) * I).im =
          ((x : ℂ) + ((((p : ℤ) * y : ℤ) : ℂ) * I)).im := by
        rw [← hre, hxy]
      simp only [add_im, intCast_im, mul_im, intCast_re, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero] at him
      exact ⟨y, by exact_mod_cast him⟩
    by_cases h0 : a (2 * m) = 0
    · refine ⟨2 * m + 1, ?_, ?_⟩
      · rw [a_eq_reIm_snd]
        simp only [reIm]
        have him0 : (reIm (2 * m)).2 = 0 := by rwa [a_eq_reIm_snd] at h0
        rw [him0, zero_add]
        have hpos := reIm_sq_pos (2 * m)
        rw [him0] at hpos
        have hrne : (reIm (2 * m)).1 ≠ 0 := by
          intro hr
          rw [hr] at hpos
          norm_num at hpos
        exact mul_ne_zero (by positivity) hrne
      · rw [a_eq_reIm_snd]
        simp only [reIm]
        have him0 : (reIm (2 * m)).2 = 0 := by rwa [a_eq_reIm_snd] at h0
        rw [him0, zero_add, hpm]
        exact ⟨(reIm (2 * m)).1, by push_cast; ring⟩
    · exact ⟨2 * m, h0, hdvd_prev⟩

set_option linter.style.formal_proof_palomar false in
/--
Moll's conjecture 5.5 extends to this sequence and takes the form:
(i) the $2$-adic valuation $\nu_2(a(n)) \sim n/4$ as n -> oo.
-/
@[category research solved, AMS 11,
  formal_proof using formal_conjectures at
    "https://github.com/KitaKen1/oeis-a105751-two-adic/blob/a9692d90078c4dff1478acaaa70be2fba06a3ef9/lean/OeisA105751TwoAdicFC.lean#L980-L985"]
theorem conjecture :
    Tendsto (fun n ↦ (4 : ℚ) * (padicValInt 2 (a n) : ℚ) / (n : ℚ)) atTop (nhds 1) := by
  sorry

/--
Moll's conjecture 5.5 extends to this sequence and takes the form:
(ii) for the other primes of type $2$, the p-adic valuation
$\nu_p(a(n)) \sim n/(p - 1)$ as $n \rightarrow \infty$.

(Type 2 primes consists of primes p == 1 (mod 4))
-/
@[category research open, AMS 11]
theorem conjecture.variants.moll_p_mod_4_eq_1 {p : ℕ} (hp : p.Prime) (h_mod : p % 4 = 1) :
    Tendsto (fun n ↦ ((p - 1 : ℚ) * (padicValInt p (a n) : ℚ)) / (n : ℚ)) atTop (nhds 1) := by
  sorry

end OeisA105751
