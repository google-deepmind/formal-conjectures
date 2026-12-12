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
# Ben Green's Open Problem 67

For $k \ge 2$ and a prime $p$ with $k < p < 2k$, how many $k$-th powers suffice to represent every
polynomial $f \in \mathbb{F}_p[T]$ of sufficiently large degree $d$ as $\sum_{i=1}^s a_i^k$
with $\deg a_i \le \lceil d / k \rceil$?

*Degree convention:* If Green's printed bound $\deg a_i \le d/k$ were read literally as
$\lfloor d / k \rfloor$, then every summand $a_i^k$ would have degree at most
$k \lfloor d / k \rfloor < d$ whenever $k \nmid d$, so no sum of $k$-th powers could represent a
polynomial of degree $d$ in that case. Liu and Wooley [LW10, pp. 2–3] (see also [Sa, Problem 1.1])
explicitly use the ceiling $\lceil d / k \rceil$ in this characteristic range.

*References:*
- [Gr26] [Ben Green's Open Problem 67](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.67)
- [LW10] Y.-R. Liu and T. D. Wooley,
  [Waring's problem in function fields](https://doi.org/10.1515/crelle.2010.001),
  pp. 2–3 and Theorem 1.1.
- [Sa] W. Sawin,
  [The asymptotic in Waring's problem over function fields via a singular locus in the circle method](https://arxiv.org/abs/2412.14053),
  Problem 1.1, Theorem 1.2, and Lemma 3.11.
- [HL] M. Hase-Liu,
  [The asymptotic in Waring's problem over function fields beyond twice the degree](https://arxiv.org/abs/2609.11888),
  Theorem 1.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace Green67

/-- A representation by $s$ powers whose roots have degree at most $e$. -/
def Represents {F : Type*} [Field F] (k s e : ℕ) (f : Polynomial F) : Prop :=
  ∃ a : Fin s → Polynomial F, (∀ i, (a i).natDegree ≤ e) ∧ (∑ i, (a i) ^ k) = f

/-- Every polynomial of sufficiently large degree $d$ has a representation by $s$ powers
with root degrees at most $\lceil d/k\rceil$. For positive $k$, zero roots allow padding. -/
def IsStrictBasis (F : Type*) [Field F] (k s : ℕ) : Prop :=
  ∃ D : ℕ, ∀ f : Polynomial F, D ≤ f.natDegree →
    Represents k s ((f.natDegree + k - 1) / k) f

/-- A sum of $k$-th powers of polynomials of degree at most $e$ has degree at most $ke$. -/
@[category API, AMS 11]
theorem natDegree_le_of_represents {F : Type*} [Field F] {k s e : ℕ} {f : Polynomial F}
    (h : Represents k s e f) : f.natDegree ≤ k * e := by
  obtain ⟨a, ha, rfl⟩ := h
  exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_pow (a i) k).le.trans (Nat.mul_le_mul_left k (ha i))

/-- If $k>0$ is coprime to $p-1$, every element of the prime field is a single $k$-th power. -/
@[category API, AMS 11]
theorem coeff_basis_one_of_coprime (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (h : k.Coprime (p - 1)) :
    (Set.range (fun x : ZMod p ↦ x ^ k)).IsAddBasisOfOrder 1 := by
  intro x
  change x ∈ (1 : ℕ) • Set.range (fun v : ZMod p ↦ v ^ k)
  rw [one_nsmul]
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx, hk.ne']⟩
  · have hc : (Nat.card (ZMod p)ˣ).Coprime k := by
      simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using h.symm
    obtain ⟨u, hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 x hx)
    exact ⟨u, congrArg (fun v : (ZMod p)ˣ ↦ (v : ZMod p)) hu⟩

/-- Four fourth powers suffice for all constants in $\mathbb F_5$, and every smaller
number of summands misses a residue. -/
@[category test, AMS 11]
theorem fourth_powers_mod_five :
    let P := (Finset.univ : Finset (ZMod 5)).image (fun x ↦ x ^ 4)
    (List.replicate 4 P).sum = Finset.univ ∧
      ∀ s : Fin 4, (List.replicate s.val P).sum ≠ Finset.univ := by
  decide

/-- Three cubes suffice for all constants in $\mathbb F_7$, and every smaller number of
summands misses a residue. -/
@[category test, AMS 11]
theorem cubes_mod_seven :
    let P := (Finset.univ : Finset (ZMod 7)).image (fun x ↦ x ^ 3)
    (List.replicate 3 P).sum = Finset.univ ∧
      ∀ s : Fin 3, (List.replicate s.val P).sum ≠ Finset.univ := by
  decide

/-- Over $\mathbb F_3$, the polynomial $T$ needs exactly three squares of affine polynomials. -/
@[category test, AMS 11]
theorem affine_squares_mod_three :
    Represents 2 3 1 (X : Polynomial (ZMod 3)) ∧
      ∀ s < 3, ¬ Represents 2 s 1 (X : Polynomial (ZMod 3)) := by
  constructor
  · refine ⟨![X + C 1, X - C 1, X - C 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact (natDegree_X_add_C _).le | exact (natDegree_X_sub_C _).le
    · rw [Fin.sum_univ_three]
      change (X + C (1 : ZMod 3)) ^ 2 + (X - C 1) ^ 2 + (X - C 1) ^ 2 = X
      simp only [map_one]
      have h3 : (3 : Polynomial (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
      linear_combination (X ^ 2 - X + 1) * h3
  · have no_pair (a b : Polynomial (ZMod 3)) (h : a ^ 2 + b ^ 2 = X) : False := by
      have h0 := congrArg (eval (0 : ZMod 3)) h
      simp only [eval_add, eval_pow, eval_X] at h0
      have sq_zero : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
      obtain ⟨ha, hb⟩ := sq_zero _ _ h0
      have hd := congrArg (fun f : Polynomial (ZMod 3) ↦ f.derivative.eval 0) h
      simp [pow_two, derivative_mul, ha, hb] at hd
    intro s hs ⟨a, _, ha⟩
    interval_cases s
    · exact no_pair 0 0 (by simpa using ha)
    · exact no_pair (a 0) 0 (by simpa using ha)
    · exact no_pair (a 0) (a 1) (by simpa [Fin.sum_univ_two] using ha)

def green_67.answer : ℕ → ℕ → ℕ := sorry

/-- For $k \ge 2$ and a prime $p$ with $k < p < 2k$, what is the least number of $k$-th powers
needed to strictly represent every polynomial of sufficiently large degree over $\mathbb{F}_p$
[Gr26, Problem 67]? -/
@[category research open, question value, AMS 11]
theorem green_67 (k : ℕ) (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p) (hp2k : p < 2 * k) :
    IsLeast {s : ℕ | IsStrictBasis (ZMod p) k s} (green_67.answer k p) := by
  sorry

/-- For fields of characteristic $p\ge 2k$ and sufficiently large cardinality in terms of $k$,
Sawin's theorem gives a uniform linear bound on the number of powers [Sa, Theorem 1.2]. -/
@[category research solved, AMS 11]
theorem green_67.variants.sawin :
    ∃ C > (0 : ℕ), ∀ k : ℕ, 2 ≤ k → ∃ Q : ℕ,
      ∀ (p : ℕ) (F : Type*) [Field F] [Fintype F] [CharP F p],
        2 * k ≤ p → Q ≤ Fintype.card F → IsStrictBasis F k (C * k) := by
  sorry

/-- Liu and Wooley give a $(1+o(1))k\log k$ bound for prime fields of characteristic
greater than $k$ [LW10, Theorem 1.1]. -/
@[category research solved, AMS 11]
theorem green_67.variants.liu_wooley :
    ∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ max k₀ 2, ∀ (p : ℕ) [Fact p.Prime],
      k < p → ∃ s : ℕ, (s : ℝ) ≤ (1 + ε) * k * Real.log k ∧
        IsStrictBasis (ZMod p) k s := by
  sorry

/-- For $k\ge 3$ and $p>(k-1)^2$, specializing [HL, Theorem 1] to $s=2k+1$ gives a
strict basis over all sufficiently large fields of characteristic $p$. -/
@[category research solved, AMS 11]
theorem green_67.variants.hase_liu :
    ∀ k : ℕ, 3 ≤ k → ∃ Q : ℕ, ∀ (p : ℕ) (F : Type*) [Field F] [Fintype F] [CharP F p],
      (k - 1) ^ 2 < p → Q ≤ Fintype.card F →
      IsStrictBasis F k (2 * k + 1) := by
  sorry

/-- Does a uniform linear bound hold over the prime field for every $k<p<2k$?
This open strengthening isolates Green's original prime window [Gr26, Problem 67]. -/
@[category research open, question, AMS 11]
theorem green_67.variants.small_prime_linear :
    ∃ C > (0 : ℕ), ∀ k : ℕ, 2 ≤ k → ∀ (p : ℕ) [Fact p.Prime],
      k < p → p < 2 * k → IsStrictBasis (ZMod p) k (C * k) := by
  sorry

end Green67
