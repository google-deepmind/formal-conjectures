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
# Erdős Problem 650

*References:*
- [erdosproblems.com/650](https://www.erdosproblems.com/650)
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [Er86c] Erdős, P., *Some problems on number theory*. (1986), 53-67.
- [Er95c] Erdős, Paul, *Some problems in number theory*. Octogon Math. Mag. (1995), 3-5.
- [ErSu59] Erdős, Pál and Surányi, János, *Bemerkungen zu einer Aufgabe eines mathematischen
  Wettbewerbs*. Mat. Lapok (1959), 39-48.
- [VLT26] W. Van Doorn, Y. Li, and Q. Tang, *Optimal bounds for an Erdős problem on matching
  integers to distinct multiples*. arXiv:2603.28636 (2026).
-/

@[expose] public section

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

set_option linter.style.formal_proof_palomar false in
/--
Let $f(m)$ be such that if $A\subseteq \{1,\ldots,N\}$ has $\lvert A\rvert=m$ then every interval
in $[1,\infty)$ of length $2N$ contains $\geq f(m)$ many distinct integers $b_1,\ldots,b_r$ where
each $b_i$ is divisible by some $a_i\in A$, where $a_1,\ldots,a_r$ are distinct.

Estimate $f(m)$.

GPT 5.4 Pro (prompted by He, Li, and Tang) proved $f(m)\leq \lceil 2\sqrt{m}\rceil$. A
corresponding lower bound was given by GPT 5.4 Pro and Aristotle; it is now known (see the paper
of van Doorn, Li, and Tang [VLT26]) that
$$f(m) = \min(m, \lceil 2\sqrt{m}\rceil)$$
for all $m$.

This was formalized in Lean by van Doorn using Aristotle.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
"https://github.com/Woett/Lean-files/blob/main/ErdosProblem650.lean"]
theorem erdos_650.parts.i (m : ℕ) : f m = min m ⌈2 * Real.sqrt m⌉₊ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Let $f(m)$ be such that if $A\subseteq \{1,\ldots,N\}$ has $\lvert A\rvert=m$ then every interval
in $[1,\infty)$ of length $2N$ contains $\geq f(m)$ many distinct integers $b_1,\ldots,b_r$ where
each $b_i$ is divisible by some $a_i\in A$, where $a_1,\ldots,a_r$ are distinct.

In particular is it true that $f(m)\leq \sqrt{m}$?

GPT 5.4 Pro (prompted by He, Li, and Tang) proved $f(m)\leq \lceil 2\sqrt{m}\rceil$. A
corresponding lower bound was given by GPT 5.4 Pro and Aristotle; it is now known (see the paper
of van Doorn, Li, and Tang [VLT26]) that
$$f(m) = \min(m, \lceil 2\sqrt{m}\rceil)$$
for all $m$.

This was formalized in Lean by van Doorn using Aristotle.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
"https://github.com/Woett/Lean-files/blob/main/ErdosProblem650.lean"]
theorem erdos_650.parts.ii : ¬ ∀ m : ℕ, (f m : ℝ) ≤ Real.sqrt m := by
  sorry

/--
Erdős and Surányi [ErSu59] proved that $f(m)\geq\sqrt{m}$.
-/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000087"]
theorem erdos_650.variants.erdos_suranyi (m : ℕ) : Real.sqrt m ≤ (f m : ℝ) := by
  sorry

/--
Erdős and Selfridge proved (see [Er78] and [Er86c]) that $f(m^2)\leq 2m$, which implies
$f(m)\leq 2\lceil \sqrt{m}\rceil$ for all $m$.
-/
@[category research solved, AMS 5 11]
theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  sorry

/-- A matching of $r$ distinct labels to distinct multiples in an open window of width $w$. -/
def WindowMatching (A : Finset ℕ) (r w : ℕ) (x : ℝ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + (w : ℝ))) ∧
    (∀ i, a i ∣ b i)

/-- For integral width, checking integer starts suffices for all real starts. -/
@[category API, AMS 5 11]
theorem windowMatching_real_iff_nat (A : Finset ℕ) (r w : ℕ) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, 1 ≤ x → WindowMatching A r w (x : ℝ) := by
  constructor
  · intro h x hx
    exact h x (by exact_mod_cast hx)
  · intro h x hx
    have hx0 : 0 ≤ x := by linarith
    have hfloor : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 (by simpa using hx)
    obtain ⟨a, b, ha, hb, hA, hmem, hdvd⟩ := h ⌊x⌋₊ hfloor
    refine ⟨a, b, ha, hb, hA, ?_, hdvd⟩
    intro i
    have hlo : ⌊x⌋₊ < b i := by exact_mod_cast (hmem i).1
    have hnext : (⌊x⌋₊ : ℝ) + 1 ≤ b i := by
      have : ⌊x⌋₊ + 1 ≤ b i := hlo
      exact_mod_cast this
    exact ⟨(Nat.lt_floor_add_one x).trans_le hnext,
      (hmem i).2.trans_le (by linarith only [Nat.floor_le hx0])⟩

/-- For a fixed set of labels, only one period of starting points needs to be checked.
Any positive common multiple of the labels can serve as the period. -/
@[category API, AMS 5 11]
theorem windowMatching_real_iff_finite (A : Finset ℕ) (r w period : ℕ)
    (hperiod : 0 < period) (hd : ∀ a ∈ A, a ∣ period) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 period → WindowMatching A r w (x : ℝ) := by
  rw [windowMatching_real_iff_nat]
  constructor
  · intro h x hx
    exact h x (Finset.mem_Icc.1 hx).1
  · intro h x hx
    let y := (x - 1) % period + 1
    let k := period * ((x - 1) / period)
    have hy : y ∈ Finset.Icc 1 period :=
      Finset.mem_Icc.2 ⟨by dsimp [y]; omega, Nat.mod_lt _ hperiod⟩
    have hxy : y + k = x := by
      have he := Nat.mod_add_div (x - 1) period
      dsimp [y, k]
      omega
    obtain ⟨a, b, ha, hb, hA, hmem, hdiv⟩ := h y hy
    refine ⟨a, fun i => b i + k, ha, ?_, hA, ?_, ?_⟩
    · intro i j hij
      exact hb (Nat.add_right_cancel hij)
    · intro i
      have he : (y : ℝ) + (k : ℝ) = (x : ℝ) := by exact_mod_cast hxy
      have hbi := hmem i
      change (y : ℝ) < (b i : ℝ) ∧ (b i : ℝ) < (y : ℝ) + (w : ℝ) at hbi
      change (x : ℝ) < ((b i + k : ℕ) : ℝ) ∧
        ((b i + k : ℕ) : ℝ) < (x : ℝ) + (w : ℝ)
      push_cast
      constructor <;> linarith only [he, hbi.1, hbi.2]
    · intro i
      exact Nat.dvd_add (hdiv i) ((hd (a i) (hA i)).trans
        (dvd_mul_right period ((x - 1) / period)))

/-- The least common multiple of the positive labels gives a finite test with no choice of period. -/
@[category API, AMS 5 11]
theorem windowMatching_real_iff_lcm (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r w (x : ℝ) :=
  windowMatching_real_iff_finite A r w (A.lcm id)
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun a ha => (hA a ha).ne'))
    (fun a ha => show a ∣ A.lcm id from Finset.dvd_lcm ha)

/-- The real-window definition of `f` can be tested on a finite set of starts for each label set. -/
@[category API, AMS 5 11]
theorem f_eq_sSup_finite_starts (m : ℕ) :
    f m = sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m →
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) → WindowMatching A r (2 * N) (x : ℝ)} := by
  unfold f
  apply congrArg sSup
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h N A hA hcard
    apply (windowMatching_real_iff_lcm A r (2 * N)
      (fun a ha => (Finset.mem_Icc.1 (hA ha)).1)).1
    simpa only [WindowMatching, Nat.cast_mul, Nat.cast_ofNat] using h N A hA hcard
  · intro h N A hA hcard
    have hreal := (windowMatching_real_iff_lcm A r (2 * N)
      (fun a ha => (Finset.mem_Icc.1 (hA ha)).1)).2 (h N A hA hcard)
    simpa only [WindowMatching, Nat.cast_mul, Nat.cast_ofNat] using hreal

/-- Only the first start and starts at a multiple of a label need to be tested. -/
@[category API, AMS 5 11]
theorem windowMatching_real_iff_event_starts (A : Finset ℕ) (r w : ℕ)
    (hA : ∀ a ∈ A, 0 < a) :
    (∀ x : ℝ, 1 ≤ x → WindowMatching A r w x) ↔
      ∀ x : ℕ, x ∈ Finset.Icc 1 (A.lcm id) →
        (x = 1 ∨ ∃ a ∈ A, a ∣ x) → WindowMatching A r w (x : ℝ) := by
  classical
  rw [windowMatching_real_iff_lcm A r w hA]
  refine ⟨fun h x hx _ => h x hx, ?_⟩
  intro h x hx
  have hx' := Finset.mem_Icc.1 hx
  let S := insert 1 ((Finset.Icc 1 x).filter fun j => ∃ a ∈ A, a ∣ j)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let y := S.max' hS
  have hy := Finset.mem_insert.1 (Finset.max'_mem S hS)
  have hyx : 1 ≤ y ∧ y ≤ x := by
    rcases hy with hy | hy
    · exact ⟨hy.ge, hy.le.trans hx'.1⟩
    · exact Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1
  have hyEvent : y = 1 ∨ ∃ a ∈ A, a ∣ y := by
    rcases hy with he | he
    · exact Or.inl he
    · have hh := Finset.mem_filter.1 he
      exact Or.inr hh.2
  obtain ⟨a, b, ha, hb, haA, hby, hab⟩ :=
    h y (Finset.mem_Icc.2 ⟨hyx.1, hyx.2.trans hx'.2⟩) hyEvent
  refine ⟨a, b, ha, hb, haA, ?_, hab⟩
  intro i
  have hi := hby i
  change (y : ℝ) < (b i : ℝ) ∧ (b i : ℝ) < (y : ℝ) + (w : ℝ) at hi
  have hybi : y < b i := by exact_mod_cast hi.1
  have hxbi : x < b i := by
    by_contra! hc
    have hm : b i ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hyx.1.trans hybi.le, hc⟩, a i, haA i, hab i⟩)
    exact (not_le_of_gt hybi) (Finset.le_max' S _ hm)
  refine ⟨by exact_mod_cast hxbi, hi.2.trans_le ?_⟩
  exact add_le_add_left (show (y : ℝ) ≤ (x : ℝ) by exact_mod_cast hyx.2) _

end Erdos650
