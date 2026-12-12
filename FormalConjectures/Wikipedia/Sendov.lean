/-
Copyright 2025 The Formal Conjectures Authors.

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
public import Sendov.Conjecture

/-!
# Sendov's conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sendov%27s_conjecture)
- Lech Mazur, *A Computer-Assisted Proof of Sendov's Conjecture*,
  [ProofAtlas, August 5, 2026](https://www.proofatlas.ai/papers/sendov-conjecture/SENDOV_CONJECTURE_PROOF_AUGUST_5_2026.pdf).
- Terence Tao, [*A digestion of the proof of Sendov's conjecture*](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/).
- [Tao's Lean formalization of the digested proof](https://github.com/teorth/sendov).

Tags: Sendov Conjecture, Ilieff's Conjecture.

-/

@[expose] public section

open Polynomial

namespace Sendov

open Sendov

/-- The predicate that a polynomial satisfies the hypotheses of Sendov's conjecture.

`f.IsSendov` holds if `f` has degree at least 2 and all roots of `f` lie in the unit disc
of the complex plane. -/
def Polynomial.IsSendov (f : ℂ[X]) : Prop :=
  2 ≤ f.natDegree ∧ (f.rootSet ℂ ⊆ Metric.closedBall 0 1)

/-- `SatisfiesSendovConjecture n` states that Sendov's conjecture is true for every polynomial of
degree `n`. -/
def Nat.SatisfiesSendovConjecture (n : ℕ) : Prop :=
  ∀ (f : ℂ[X]), f.IsSendov → f.natDegree = n →
    ∀ z, z ∈ f.rootSet ℂ → Metric.infDist z (f.derivative.rootSet ℂ) ≤ 1

/-- Tao's form of Sendov's conjecture at fixed degree `n` (mirror of
`Sendov.sendov` in the vendored library, without the `2 ≤ n` hypothesis). -/
def TaoSendovAt (n : ℕ) : Prop :=
  ∀ {p : ℂ[X]}, p.natDegree = n → (∀ w ∈ p.roots, ‖w‖ ≤ 1) →
    ∀ {a : ℂ}, p.eval a = 0 → ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ ≤ 1

section Bridge

variable {p : ℂ[X]} {a : ℂ}

lemma ne_zero_of_deg_ge_two (hpdeg : 2 ≤ p.natDegree) : p ≠ 0 := by
  intro h
  rw [h, natDegree_zero] at hpdeg
  omega

lemma derivative_ne_zero (hpdeg : 2 ≤ p.natDegree) : derivative p ≠ 0 := by
  rw [ne_eq, derivative_eq_zero]
  omega

/-- `aeval` on `ℂ[X]` evaluated at a complex number equals `eval`. -/
lemma aeval_eq_eval_complex (q : ℂ[X]) (x : ℂ) : aeval x q = q.eval x := by
  simp [coe_aeval_eq_eval]

/-- Tao's conclusion (existence of a critical point) is equivalent to the
`infDist` conclusion above, once `2 ≤ deg p`. -/
lemma exists_iff_infDist (hpdeg : 2 ≤ p.natDegree) (_hpa : p.eval a = 0) :
    (∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - a‖ ≤ 1) ↔
      Metric.infDist a ((derivative p).rootSet ℂ) ≤ 1 := by
  have hder := derivative_ne_zero hpdeg
  constructor
  · rintro ⟨ζ, hζ, hle⟩
    have hmem : ζ ∈ (derivative p).rootSet ℂ := by
      rw [mem_rootSet_of_ne hder, aeval_eq_eval_complex]
      exact hζ
    refine le_trans (Metric.infDist_le_dist_of_mem hmem) ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact hle
  · intro hle
    have hdegpos : 0 < (derivative p).degree := by
      have h1 : (derivative p).natDegree = p.natDegree - 1 := natDegree_derivative p
      rw [degree_eq_natDegree hder, h1]
      exact_mod_cast (by omega : 0 < p.natDegree - 1)
    obtain ⟨ζ₀, hζ₀⟩ := Complex.exists_root hdegpos
    have hne : ((derivative p).rootSet ℂ).Nonempty := by
      refine ⟨ζ₀, ?_⟩
      rw [mem_rootSet_of_ne hder, aeval_eq_eval_complex]
      exact hζ₀
    obtain ⟨ζ, hζmem, hdist⟩ :=
      (rootSet_finite (derivative p) ℂ).isCompact.exists_infDist_eq_dist hne a
    refine ⟨ζ, ?_, ?_⟩
    · have h2 := aeval_eq_zero_of_mem_rootSet hζmem
      rwa [aeval_eq_eval_complex] at h2
    · have hnorm : ‖ζ - a‖ = dist a ζ := by rw [dist_eq_norm, norm_sub_rev]
      rw [hnorm, ← hdist]
      exact hle

/-- The root hypothesis above (`rootSet ⊆ closedBall 0 1`) is equivalent to
Tao's `∀ w ∈ roots, ‖w‖ ≤ 1`, once `2 ≤ deg p`. -/
lemma rootSet_subset_iff_roots (hpdeg : 2 ≤ p.natDegree) :
    (p.rootSet ℂ ⊆ Metric.closedBall 0 1) ↔ (∀ w ∈ p.roots, ‖w‖ ≤ 1) := by
  have hp0 := ne_zero_of_deg_ge_two hpdeg
  constructor
  · intro hsub w hw
    have hev : p.eval w = 0 := (mem_roots'.1 hw).2
    have hmem : w ∈ p.rootSet ℂ := by
      rw [mem_rootSet_of_ne hp0, aeval_eq_eval_complex]
      exact hev
    have := hsub hmem
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at this
    exact this
  · intro hroots w hw
    have hev : p.eval w = 0 := by
      have h2 := aeval_eq_zero_of_mem_rootSet hw
      rwa [aeval_eq_eval_complex] at h2
    have hmem : w ∈ p.roots := mem_roots'.2 ⟨hp0, hev⟩
    have := hroots w hmem
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact this

/-- Bridge (portage direction): Tao's form implies the statement above. -/
theorem fc_of_tao (hTao : ∀ n, 2 ≤ n → TaoSendovAt n) (n : ℕ) (hn : 2 ≤ n) :
    n.SatisfiesSendovConjecture := by
  intro f hf hfn z hz
  have hfdeg : 2 ≤ f.natDegree := hf.1
  have hroots : ∀ w ∈ f.roots, ‖w‖ ≤ 1 :=
    (rootSet_subset_iff_roots hfdeg).1 hf.2
  have hzeval : f.eval z = 0 := by
    have h2 := aeval_eq_zero_of_mem_rootSet hz
    rwa [aeval_eq_eval_complex] at h2
  obtain ⟨ζ, hζ, hle⟩ := hTao n hn hfn hroots hzeval
  exact (exists_iff_infDist hfdeg hzeval).1 ⟨ζ, hζ, hle⟩

/-- Reverse bridge: the statement above implies Tao's form. -/
theorem tao_of_fc (hFC : ∀ n, 2 ≤ n → n.SatisfiesSendovConjecture)
    (n : ℕ) (hn : 2 ≤ n) : TaoSendovAt n := by
  intro p hdeg hroots a hpa
  have hpdeg : 2 ≤ p.natDegree := by rw [hdeg]; exact hn
  have hsub : p.rootSet ℂ ⊆ Metric.closedBall 0 1 :=
    (rootSet_subset_iff_roots hpdeg).2 hroots
  have hmem : a ∈ p.rootSet ℂ := by
    rw [mem_rootSet_of_ne (ne_zero_of_deg_ge_two hpdeg), aeval_eq_eval_complex]
    exact hpa
  have hinf := hFC n hn p ⟨hpdeg, hsub⟩ hdeg a hmem
  exact (exists_iff_infDist hpdeg hpa).2 hinf

/-- The two forms of Sendov's conjecture are equivalent for every `n ≥ 2`. -/
theorem fc_iff_tao :
    (∀ n, 2 ≤ n → n.SatisfiesSendovConjecture) ↔ (∀ n, 2 ≤ n → TaoSendovAt n) :=
  ⟨fun h n hn => tao_of_fc h n hn, fun h n hn => fc_of_tao h n hn⟩

/-- The `le_eight` and `eventually_true` variants follow from Tao's form. -/
theorem variants_of_tao (hTao : ∀ n, 2 ≤ n → TaoSendovAt n) :
    (∀ n ∈ Set.Icc 2 8, n.SatisfiesSendovConjecture) ∧
      ∀ᶠ (n : ℕ) in Filter.atTop, n.SatisfiesSendovConjecture := by
  refine ⟨fun n hn => fc_of_tao hTao n hn.1, ?_⟩
  exact Filter.eventually_atTop.2 ⟨2, fun n hn => fc_of_tao hTao n hn⟩

end Bridge

/-- Tao's theorem `Sendov.sendov` in the vendored library, in `TaoSendovAt` form. -/
theorem tao_statement : ∀ n, 2 ≤ n → TaoSendovAt n := by
  intro n hn p hdeg hroots a hpa
  exact _root_.Sendov.sendov hn hdeg hroots hpa

set_option linter.style.formal_proof_palomar false in
/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point. -/
@[category research solved, AMS 12 30 52,
  formal_proof using lean4 at
    "https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Conjecture.lean#L156-L167"]
theorem sendov_conjecture (n : ℕ) (hn : 2 ≤ n) : n.SatisfiesSendovConjecture :=
  fc_of_tao tao_statement n hn

/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point.

It has been shown that Sendov's conjecture holds when the degree $n$ is at most $8$.
-/
@[category research solved, AMS 12 30 52]
theorem sendov_conjecture.variants.le_eight (n : ℕ) (hn : n ∈ Set.Icc 2 8) :
    n.SatisfiesSendovConjecture :=
  (variants_of_tao tao_statement).1 n hn

/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point.

It has been shown that Sendov's conjecture holds for polynomials of sufficiently large degree.
-/
@[category research solved, AMS 12 30 52]
theorem sendov_conjecture.variants.eventually_true :
    ∀ᶠ (n : ℕ) in Filter.atTop, n.SatisfiesSendovConjecture :=
  (variants_of_tao tao_statement).2

end Sendov
