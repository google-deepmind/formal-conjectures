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
# Erdős Problem 888

*References:*
- [erdosproblems.com/888](https://www.erdosproblems.com/888)
- [Er98] Erdős, Paul, Some of my new and almost new problems and results in combinatorial number
  theory. Number theory (Eger, 1996) (1998), 169-180.
-/

@[expose] public section

open Filter

namespace Erdos888

/--
Condition on the sets $A$ appearing in Erdős 888. Namely, let $A$ be a subset
of ${1,...,n}$ such that if $a ≤ b ≤ c ≤ d ∈ A$ and $abcd$ square then $ad=bc$.
-/
def RequiredCondition (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.Ioc 0 n ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A) (d ∈ A),
  a ≤ b → b ≤ c → c ≤ d → IsSquare (a * b * c * d) → a * d = b * c

/--
Proposition that for a specific $n$ an $A$ with the above defined condition and cardinality $k$
exists.
-/
def p (n : ℕ) (k : ℕ) : Prop := ∃ A : Finset ℕ, RequiredCondition A n ∧ A.card = k

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
What is the size of the largest $A\subseteq \{1,\ldots,n\}$ such that if
$a\leq b\leq c\leq d\in A$ are such that $abcd$ is a square then $ad=bc$?

This was proved by GPT-5.5 Pro (prompted by Chojecki).
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/dfe2d78128b493c572cf525b1b8edf4897fb7664/src/latest/ErdosProblems/Erdos888.lean#L47"]
theorem erdos_888 :
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n) / Real.log n) := by
  sorry

open scoped Classical in
/--
Erdős claims that Sárközy proved that $\lvert A\rvert =o(n)$ (a proof of this
bound is provided by Tao in the comments).
-/
@[category research solved, AMS 11]
theorem erdos_888.variants.sarkozy :
    (fun n ↦ (Nat.findGreatest (p n) n : ℝ)) =o[atTop] (Nat.cast : ℕ → ℝ) := by
  sorry

/-- In a square, every prime occurs to an even power. -/
@[category API, AMS 11]
private lemma even_factorization_of_isSquare {m : ℕ} (hm : IsSquare m) (q : ℕ) :
    Even (m.factorization q) := by
  obtain ⟨r, rfl⟩ := hm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  rw [Nat.factorization_mul hr.ne' hr.ne']
  exact ⟨_, rfl⟩

/-- The factorization of a product of four primes. -/
@[category API, AMS 11]
private lemma factorization_four {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (q : ℕ) : (a * b * c * d).factorization q =
      (if a = q then 1 else 0) + (if b = q then 1 else 0) + (if c = q then 1 else 0) +
        (if d = q then 1 else 0) := by
  rw [Nat.factorization_mul (by positivity [ha.pos, hb.pos, hc.pos]) hd.ne_zero,
    Nat.factorization_mul (by positivity [ha.pos, hb.pos]) hc.ne_zero,
    Nat.factorization_mul ha.ne_zero hb.ne_zero]
  simp only [Finsupp.add_apply, ha.factorization, hb.factorization, hc.factorization,
    hd.factorization, Finsupp.single_apply]

/-- The primes in `(0, n]` satisfy the condition of the problem. -/
@[category API, AMS 11]
private lemma primes_condition (n : ℕ) :
    RequiredCondition ((Finset.Ioc 0 n).filter Nat.Prime) n := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hsq
  simp only [Finset.mem_filter] at ha hb hc hd
  have hf := fun q => (factorization_four ha.2 hb.2 hc.2 hd.2 q) ▸
    even_factorization_of_isSquare hsq q
  rcases hab.lt_or_eq with hab | rfl
  · have := hf a
    simp [hab.ne', (hab.trans_le hbc).ne', (hab.trans_le (hbc.trans hcd)).ne'] at this
  rcases hcd.lt_or_eq with hcd | rfl
  · have := hf d
    simp [(hbc.trans_lt hcd).ne, hcd.ne] at this
  · ring

open scoped Classical in
/-- The extremal size is at least `π n`. -/
@[category API, AMS 11]
private lemma pi_le_findGreatest (n : ℕ) : Nat.primeCounting n ≤ Nat.findGreatest (p n) n := by
  have hcard : ((Finset.Ioc 0 n).filter Nat.Prime).card = Nat.primeCounting n := by
    rw [← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]
  apply Nat.le_findGreatest
  · rw [← hcard]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · exact ⟨_, primes_condition n, hcard⟩

/-- Eventually `log (n + 1) ≤ (log 2 / 2) * n`. -/
@[category API, AMS 11]
private lemma log_succ_le_half_log_two_mul :
    ∀ᶠ n : ℕ in atTop, Real.log (n + 1) ≤ Real.log 2 / 2 * n := by
  have h2 : (0 : ℝ) < Real.log 2 / 4 := by positivity
  have hlo : (fun n : ℕ => Real.log ((n : ℝ) + 1)) =o[atTop] (fun n : ℕ => (n : ℝ) + 1) :=
    Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hlo.bound h2, eventually_ge_atTop 1] with n hn h1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg hpos] at hn
  calc Real.log ((n : ℝ) + 1) ≤ ‖Real.log ((n : ℝ) + 1)‖ := Real.le_norm_self _
    _ ≤ Real.log 2 / 4 * ((n : ℝ) + 1) := hn
    _ ≤ Real.log 2 / 2 * n := by nlinarith

open scoped Classical in
/--
The primes show that $\lvert A\rvert \gg n/\log n$ is possible.
-/
@[category research solved, AMS 11]
theorem erdos_888.variants.primes :
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) ≫ (fun n : ℕ ↦ (n : ℝ) / Real.log n) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_
  filter_upwards [log_succ_le_half_log_two_mul, eventually_ge_atTop 2] with n hn h2
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge n
  have hfg : (Nat.primeCounting n : ℝ) ≤ Nat.findGreatest (p n) n := by
    exact_mod_cast pi_le_findGreatest n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  -- `π n ≥ (n log 2 - log (n + 1)) / log n ≥ (log 2 / 2) * n / log n`
  have key : Real.log 2 / 2 * (n / Real.log n) ≤ Nat.findGreatest (p n) n := by
    refine le_trans ?_ (hpi.trans hfg)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hlog]
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith

open scoped Classical in
/--
Cambie and Weisenberg have noted in the comments that the set of semiprimes
also works, showing $(1+o(1))\frac{\log\log n}{\log n}n \leq \lvert A\rvert$ is achievable.
-/
@[category research solved, AMS 11]
theorem erdos_888.variants.semiprimes :
    ∃ c : ℕ → ℝ, c =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (1 + c n) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ Nat.findGreatest (p n) n := by
  sorry

end Erdos888
