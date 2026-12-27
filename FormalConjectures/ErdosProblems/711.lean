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
# Erdős Problem 711

*References:*
- [erdosproblems.com/711](https://www.erdosproblems.com/711)
- [ErPo80] Erdős, P. and Pomerance, C.,
  *Matching the natural numbers up to $n$ with distinct multiples in another interval* (1980).
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*.
  Hardy-Ramanujan J. (1992), 34–50.
- [vD26] van Doorn, W.,
  [*On the length of an interval that contains distinct multiples of the first $n$ positive
  integers*](https://arxiv.org/abs/2601.16972). Integers 26 (2026), #A7.
-/

@[expose] public section

namespace Erdos711

open Filter Asymptotics

/-- There are distinct $a_1,\ldots,a_n$ in the open interval $(m,m+L)$ such that
$i \mid a_i$ for every $1 \leq i \leq n$. -/
def HasDivisibleDistinctTuple (n m L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ,
    Function.Injective a ∧
      ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

/-- $L$ is the minimal interval length for the parameters $(n,m)$. -/
def IsMinimalIntervalLength (n m L : ℕ) : Prop :=
  HasDivisibleDistinctTuple n m L ∧
    ∀ L', HasDivisibleDistinctTuple n m L' → L ≤ L'

/-- Let $f(n,m)$ be minimal such that $(m,m+f(n,m))$ contains distinct integers
$a_1,\ldots,a_n$ with $k \mid a_k$ for $1 \leq k \leq n$. Prove that
$\max_m f(n,m) \leq n^{1+o(1)}$. -/
@[category research open, question, AMS 11]
theorem erdos_711.parts.i : ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop, ∀ m, ∃ L,
      HasDivisibleDistinctTuple n m L ∧ (L : ℝ) ≤ Real.rpow n (1 + error n) := by
  sorry

/-- Prove that $\max_m (f(n,m)-f(n,n)) \to \infty$.

This was proved by van Doorn [vD26], who obtained the stronger lower bound
$f(n,m)-f(n,n) \gg n\log n/\log\log n$ for a suitable $m=m(n)$ and all large $n$. -/
@[category research solved, question, AMS 11]
theorem erdos_711.parts.ii : ∀ B : ℕ, ∀ᶠ n in atTop,
    ∃ m Lm Ln : ℕ, IsMinimalIntervalLength n m Lm ∧
      IsMinimalIntervalLength n n Ln ∧ B ≤ Lm - Ln := by
  intro B
  filter_upwards [eventually_ge_atTop (60 * (2 * B + 120))] with n hn
  have ex (m : ℕ) : ∃ l, IsMinimalIntervalLength n m l := by
    let s := {l | HasDivisibleDistinctTuple n m l}
    refine ⟨_, Nat.sInf_mem (s := s) ?_, fun _ => Nat.sInf_le (s := s)⟩
    refine ⟨n * (m + 1) + 1, fun i => (i.val + 1) * (m + 1), ?_, fun i => ?_⟩
    · exact fun i j e => Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by omega) e))
    · exact ⟨by nlinarith, by nlinarith [i.isLt], dvd_mul_right _ _⟩
  obtain ⟨l, hl⟩ := ex n
  obtain ⟨k, hk⟩ := ex (4 * n)
  by_cases h : B ≤ k - l
  · exact ⟨_, _, _, hk, hl, h⟩
  -- For i ≤ n/2 halve the multiple of 2i above 4n. For larger i use 2i itself.
  obtain ⟨a, ha, H⟩ := hk.1
  have step (i : Fin n) : ∃ x, (n < x ∧ x < n + (n + k / 2 + 1) ∧ i.val + 1 ∣ x) ∧
      (x = 2 * (i.val + 1) ∨ ∃ j : Fin n, j.val = 2 * i.val + 1 ∧ a j = 2 * x) := by
    by_cases hi : 2 * (i.val + 1) ≤ n
    · let j : Fin n := ⟨2 * i.val + 1, by omega⟩
      obtain ⟨h₁, h₂, h₃⟩ := H j
      rw [show j.val + 1 = 2 * (i.val + 1) by simp [j, mul_add, add_assoc]] at h₃
      have he := dvd_trans (dvd_mul_right 2 _) h₃
      exact ⟨a j / 2, ⟨by omega, by omega, (Nat.dvd_div_iff_mul_dvd he).2 h₃⟩,
        Or.inr ⟨j, rfl, (Nat.mul_div_cancel' he).symm⟩⟩
    exact ⟨_, ⟨by omega, by omega, dvd_mul_left _ 2⟩, Or.inl rfl⟩
  choose f hf hg using step
  have bound := hl.2 _ ⟨f, by grind [Function.Injective], hf⟩
  -- If both gaps are small, dividing by d sends six distinct multiples into five values.
  let d := n / 60
  obtain ⟨r, hr⟩ := ex (2604 * d)
  refine ⟨_, _, _, hr, hl, le_of_not_gt fun small => ?_⟩
  obtain ⟨g, hginj, G⟩ := hr.1
  let S : Finset ℕ := {42, 48, 49, 54, 55, 60}
  let T : Finset ℕ := {2640, 2646, 2688, 2695, 2700}
  have check : ∀ i ∈ S, 1 ≤ i ∧ i ≤ 60 ∧
      ∀ z ∈ Finset.Ioc 2604 2725, i ∣ z → z ∈ T := by decide +kernel
  have hd : 0 < d := by omega
  have map (i : ↥S) : ∃ z : ↥T, ∃ j : Fin n, j.val + 1 = d * i.val ∧ g j = d * z.val := by
    obtain ⟨h₁, h₂, h₃⟩ := check _ i.property
    have lo := Nat.mul_le_mul_left d h₁
    have hi := Nat.mul_le_mul_left d h₂
    let j : Fin n := ⟨d * i.val - 1, by omega⟩
    have e : j.val + 1 = d * i.val := Nat.sub_add_cancel (by omega)
    obtain ⟨u, v, t, ht⟩ := G j
    rw [e, mul_assoc] at ht
    rw [ht, mul_comm 2604] at u v
    refine ⟨⟨_, h₃ _ (Finset.mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left u,
      Nat.le_of_mul_le_mul_left (by omega) hd⟩) (dvd_mul_right _ _)⟩, j, e, ht⟩
  choose p j hj hp using map
  apply (show T.card < S.card by decide).not_ge
  refine Finset.card_le_card_of_injective (f := p) fun x y hxy => Subtype.ext ?_
  exact Nat.eq_of_mul_eq_mul_left hd (by grind [Function.Injective])

-- TODO: Formalize the Erdős–Pomerance bounds and van Doorn's stronger quantitative theorem.

end Erdos711
