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
# Erdős Problem 709

*References:*
- [erdosproblems.com/709](https://www.erdosproblems.com/709)
- [ErSu59] P. Erdős and J. Surányi, Bemerkungen zu einer Aufgabe eines mathematischen
  Wettbewerbs, Mat. Lapok 10 (1959), 39–48.
- [Er92c] P. Erdős, Some of my forgotten problems in number theory, Hardy–Ramanujan J. 15
  (1992), 34–50.
- [vD26] W. van Doorn, On the length of an interval that contains distinct multiples of the
  first $n$ positive integers, Integers (2026), #A7.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos709

/-- The block of `length` consecutive positive integers immediately after `start`. -/
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

/-- A block contains distinct multiples of all elements of `A`. -/
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ,
    Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a

/-- The multiplier `k` works for all `n`-element inputs and all starting points.
`M` is required to be the largest element of `A`. -/
def Works (n k : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (M : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, a ≤ M) → (∀ a ∈ A, 2 ≤ a) →
    ∀ start : ℕ, HasDistinctMultiples A start (k * M)

/-- `k` is the least multiplier that works for inputs of size `n`. -/
def IsOptimal (n k : ℕ) : Prop := Works n k ∧ ∀ j < k, ¬ Works n j

/-- A matching in a shorter block remains a matching in any longer block. -/
@[category API, AMS 5 11]
theorem matching_mono_length
    (A : Finset ℕ) (start small large : ℕ) (hsmall : small ≤ large)
    (h : HasDistinctMultiples A start small) : HasDistinctMultiples A start large := by
  obtain ⟨choice, hinj, hchoice⟩ := h
  refine ⟨choice, hinj, ?_⟩
  intro a ha
  obtain ⟨hmem, hdvd⟩ := hchoice a ha
  refine ⟨?_, hdvd⟩
  simp only [window, Finset.mem_Icc] at hmem ⊢
  constructor
  · exact hmem.1
  · omega

/-- If multiplier `k` works, every larger multiplier also works. -/
@[category API, AMS 5 11]
theorem works_mono (n k l : ℕ) (hkl : k ≤ l) (h : Works n k) : Works n l := by
  intro A M hcard hmax hbound htwo start
  exact matching_mono_length A start (k * M) (l * M) (Nat.mul_le_mul_right M hkl)
    (h A M hcard hmax hbound htwo start)

/-- Every interval of `M` consecutive positive integers contains a multiple of `a` when
`0 < a ≤ M`. -/
@[category API, AMS 5 11]
theorem exists_multiple_in_window
    (a M start : ℕ) (ha : 0 < a) (haM : a ≤ M) :
    ∃ b ∈ window start M, a ∣ b := by
  let r := start % a
  let b := start + (a - r)
  have hr : r < a := Nat.mod_lt start ha
  have heq : start % a + a * (start / a) = start := by
    simpa [Nat.mul_comm] using Nat.mod_add_div start a
  have hbdiv : b = a * (start / a + 1) := by
    have haux : b = a * (start / a) + a := by
      dsimp [b, r]
      omega
    calc
      b = a * (start / a) + a := haux
      _ = a * (start / a + 1) := by ring
  refine ⟨b, ?_, ?_⟩
  · simp only [window, Finset.mem_Icc]
    constructor
    · dsimp [b]
      omega
    · dsimp [b]
      omega
  · exact ⟨start / a + 1, hbdiv⟩

/-- Erdős Problem 709 holds for a singleton input: the multiplier `1` suffices. -/
@[category textbook, AMS 5 11]
theorem erdos_709.variants.singleton : Works 1 1 := by
  intro A M hcard hM hbound htwo start
  have hA : A = {M} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hMz : M = z := Finset.mem_singleton.mp (hz ▸ hM)
    simpa [hMz] using hz
  obtain ⟨b, hb, hd⟩ :=
    exists_multiple_in_window M M start (by have := htwo M hM; omega) le_rfl
  refine ⟨fun _ => b, ?_, ?_⟩
  · intro u hu v hv _
    rw [hA] at hu hv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact hu.trans hv.symm
  · intro a ha
    rw [hA] at ha
    have hEq : a = M := Finset.mem_singleton.mp ha
    subst a
    simpa using And.intro hb hd

/-- For singleton inputs, every multiplier at least `1` works. -/
@[category API, AMS 5 11]
theorem works_one_of_one_le (k : ℕ) (hk : 1 ≤ k) : Works 1 k :=
  works_mono 1 1 k hk erdos_709.variants.singleton

/-- `IsAdmissible n c` says that for every set $A \subseteq [2,\infty)$ of $n$ natural numbers,
every block of at least $c \max(A)$ consecutive positive integers contains distinct multiples of
the elements of $A$. Restricting to positive integers loses nothing: translating a block by a
multiple of $\operatorname{lcm}(A)$ does not change which of its elements each $a \in A$ divides.
`Works` above is the same condition with an integer multiplier. -/
def IsAdmissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ start length : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (length : ℝ) →
      HasDistinctMultiples A start length

/-- $f(n)$ is the infimum of the admissible $c$. Since $c\max(A)$ need not be an integer, "an
interval of $c\max(A)$ consecutive integers" is read as "at least $c\max(A)$ consecutive
integers" (a longer interval contains a shorter one). For $n \geq 1$ the set of admissible $c$
contains $n$ and is bounded below by $0$, so `sInf` is the true infimum. The value $f(0)=0$ is
a junk value and plays no role. -/
noncomputable def f (n : ℕ) : ℝ := sInf {c : ℝ | IsAdmissible n c}

/-- The integers $5, 6, 7$ contain no distinct multiples of $2$ and $3$, since $6$ is the only
multiple of each. So three consecutive integers are not enough for $A=\{2,3\}$. -/
@[category test, AMS 11]
theorem not_hasDistinctMultiples_two_three : ¬ HasDistinctMultiples {2, 3} 4 3 := by
  rintro ⟨x, hinj, h⟩
  obtain ⟨h2w, h2d⟩ := h 2 (by simp)
  obtain ⟨h3w, h3d⟩ := h 3 (by simp)
  simp only [window, Finset.mem_Icc] at h2w h3w
  have h23 : x 2 = x 3 := by omega
  have := hinj (by simp) (by simp) h23
  omega

def erdos_709.answer : ℕ → ℝ := sorry

/--
Let $f(n)$ be minimal such that, for any $A=\{a_1,\ldots,a_n\}\subseteq [2,\infty)\cap\mathbb{N}$
of size $n$, in any interval $I$ of $f(n)\max(A)$ consecutive integers there exist distinct
$x_1,\ldots,x_n\in I$ such that $a_i\mid x_i$.

Obtain good bounds for $f(n)$, or even an asymptotic formula.

We read "good bounds" as determining the order of magnitude of $f(n)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_709 : f =Θ[atTop] erdos_709.answer := by
  sorry

/--
A problem of Erdős and Surányi [ErSu59], who proved
$$(\log n)^c \ll f(n) \ll n^{1/2}$$
for some constant $c>0$.

This is the lower bound.
-/
@[category research solved, AMS 11]
theorem erdos_709.variants.ersu_lower :
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ Real.log n ^ c) =O[atTop] f := by
  sorry

/-- Lower midpoint-straddling multiple of `a` inside `window start M`. -/
def straddleU (start M a : ℕ) : ℕ := ((start + M) / a) * a

/-- Upper midpoint-straddling multiple of `a` inside `window (start + M) M`. -/
def straddleV (start M a : ℕ) : ℕ := ((start + M) / a + 1) * a

/-- The two straddling multiples differ by `a`. -/
@[category API, AMS 5 11]
theorem straddleV_eq_add (start M a : ℕ) :
    straddleV start M a = straddleU start M a + a := by
  unfold straddleV straddleU
  ring

/-- Bounds and divisibility for `straddleU`. -/
@[category API, AMS 5 11]
theorem straddleU_bounds {start M a : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    start + 1 ≤ straddleU start M a ∧ straddleU start M a ≤ start + M ∧
      a ∣ straddleU start M a := by
  have hdiv : (start + M) % a + a * ((start + M) / a) = start + M :=
    Nat.mod_add_div (start + M) a
  have hmod : (start + M) % a < a := Nat.mod_lt (start + M) (by omega)
  have hcomm : a * ((start + M) / a) = straddleU start M a := by
    unfold straddleU
    ring
  refine ⟨by omega, by omega, ⟨(start + M) / a, ?_⟩⟩
  unfold straddleU
  ring

/-- Bounds and divisibility for `straddleV`. -/
@[category API, AMS 5 11]
theorem straddleV_bounds {start M a : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    start + M + 1 ≤ straddleV start M a ∧ straddleV start M a ≤ start + 2 * M ∧
      a ∣ straddleV start M a := by
  have hdiv : (start + M) % a + a * ((start + M) / a) = start + M :=
    Nat.mod_add_div (start + M) a
  have hmod : (start + M) % a < a := Nat.mod_lt (start + M) (by omega)
  have hexp : straddleV start M a = a * ((start + M) / a) + a := by
    unfold straddleV
    ring
  refine ⟨by omega, by omega, ⟨(start + M) / a + 1, ?_⟩⟩
  unfold straddleV
  ring

/-- Every finite `T` has a section of size `(T.image g).card` on which `g` is injective. -/
@[category API, AMS 5]
theorem exists_injOn_section (T : Finset ℕ) (g : ℕ → ℕ) :
    ∃ S ⊆ T, S.card = (T.image g).card ∧ Set.InjOn g (S : Set ℕ) := by
  classical
  let W := T.image g
  let sec : ℕ → ℕ := fun w => if hw : w ∈ W then (Finset.mem_image.mp hw).choose else 0
  have hsec : ∀ w ∈ W, sec w ∈ T ∧ g (sec w) = w := by
    intro w hw
    simp only [sec, hw, ↓reduceDIte]
    exact (Finset.mem_image.mp hw).choose_spec
  refine ⟨W.image sec, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact (hsec w hw).1
  · apply Finset.card_image_of_injOn
    intro w1 hw1 w2 hw2 heq
    have h1 := (hsec w1 hw1).2
    have h2 := (hsec w2 hw2).2
    rw [← h1, ← h2, heq]
  · intro x1 hx1 x2 hx2 hgx
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := (hsec w1 hw1).2
    have h2 := (hsec w2 hw2).2
    have hw : w1 = w2 := by rw [← h1, ← h2, hgx]
    rw [hw]

/-- Simultaneous `(U, V)` midpoint-straddling peeling across a block of length `2 * M`. -/
@[category API, AMS 5 11]
theorem peel_step_two_blocks (R : Finset ℕ) (M start : ℕ)
    (hpos : ∀ a ∈ R, 1 ≤ a) (hbound : ∀ a ∈ R, a ≤ M) :
    ∃ R' ⊆ R, HasDistinctMultiples (R \ R') start (2 * M) ∧
      ∃ p q : ℕ, R.card ≤ p * (q + 1) ∧ R'.card + p + q = R.card := by
  classical
  obtain ⟨S1, hS1, hcard1, hinj1⟩ := exists_injOn_section R (straddleU start M)
  let R1 := R \ S1
  obtain ⟨S2, hS2, hcard2, hinj2⟩ := exists_injOn_section R1 (straddleV start M)
  let R' := R1 \ S2
  have hR1_sub : R1 ⊆ R := Finset.sdiff_subset
  have hR'_sub : R' ⊆ R := Finset.sdiff_subset.trans hR1_sub
  have hsum1 : R1.card + S1.card = R.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hS1]
  have hsum2 : R'.card + S2.card = R1.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hS2]
  have hdiff_eq : R \ R' = S1 ∪ S2 := by
    ext a
    simp only [R', R1, Finset.mem_sdiff, Finset.mem_union]
    have ha1 : a ∈ S1 → a ∈ R := fun h => hS1 h
    have ha2 : a ∈ S2 → a ∈ R ∧ a ∉ S1 := fun h => Finset.mem_sdiff.mp (hS2 h)
    tauto
  refine ⟨R', hR'_sub, ?_, S1.card, S2.card, ?_, by omega⟩
  · refine ⟨fun a => if a ∈ S1 then straddleU start M a else straddleV start M a, ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, hdiff_eq, Finset.mem_union] at ha hb
      by_cases haS1 : a ∈ S1 <;> by_cases hbS1 : b ∈ S1
      · simp only [haS1, hbS1, ↓reduceIte] at hab
        exact hinj1 haS1 hbS1 hab
      · simp only [haS1, hbS1, ↓reduceIte] at hab
        have hbS2 : b ∈ S2 := hb.resolve_left hbS1
        have hUa : a ∈ R := hS1 haS1
        have hU := (straddleU_bounds (start := start) (hpos a hUa) (hbound a hUa)).2.1
        have hBR : b ∈ R := hR1_sub (hS2 hbS2)
        have hV := (straddleV_bounds (start := start) (hpos b hBR) (hbound b hBR)).1
        omega
      · simp only [haS1, hbS1, ↓reduceIte] at hab
        have haS2 : a ∈ S2 := ha.resolve_left haS1
        have hAR : a ∈ R := hR1_sub (hS2 haS2)
        have hV := (straddleV_bounds (start := start) (hpos a hAR) (hbound a hAR)).1
        have hUb : b ∈ R := hS1 hbS1
        have hU := (straddleU_bounds (start := start) (hpos b hUb) (hbound b hUb)).2.1
        omega
      · simp only [haS1, hbS1, ↓reduceIte] at hab
        exact hinj2 (ha.resolve_left haS1) (hb.resolve_left hbS1) hab
    · intro a ha
      rw [hdiff_eq, Finset.mem_union] at ha
      by_cases haS1 : a ∈ S1
      · simp only [haS1, ↓reduceIte]
        have hUa : a ∈ R := hS1 haS1
        have hU := straddleU_bounds (start := start) (hpos a hUa) (hbound a hUa)
        have hU1 := hU.1
        have hU2 := hU.2.1
        refine ⟨?_, hU.2.2⟩
        simp only [window, Finset.mem_Icc]
        omega
      · simp only [haS1, ↓reduceIte]
        have haS2 : a ∈ S2 := ha.resolve_left haS1
        have hAR : a ∈ R := hR1_sub (hS2 haS2)
        have hV := straddleV_bounds (start := start) (hpos a hAR) (hbound a hAR)
        have hV1 := hV.1
        have hV2 := hV.2.1
        refine ⟨?_, hV.2.2⟩
        simp only [window, Finset.mem_Icc]
        omega
  · have hprod : R1.card ≤ (R.image (straddleU start M)).card *
        (R1.image (straddleV start M)).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun a => (straddleU start M a, straddleV start M a)) ?_ ?_
      · intro a ha
        rw [Finset.mem_coe] at ha
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨Finset.mem_image_of_mem _ (hR1_sub ha), Finset.mem_image_of_mem _ ha⟩
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        have h1 := straddleV_eq_add start M a
        have h2 := straddleV_eq_add start M b
        omega
    rw [← hcard1, ← hcard2] at hprod
    nlinarith

/-- Matchings on adjacent disjoint blocks concatenate to a matching on their union. -/
@[category API, AMS 5 11]
theorem glue_disjoint_windows {R R' : Finset ℕ} {start len1 len2 : ℕ}
    (h1 : HasDistinctMultiples (R \ R') start len1)
    (h2 : HasDistinctMultiples R' (start + len1) len2) :
    HasDistinctMultiples R start (len1 + len2) := by
  classical
  obtain ⟨c1, hinj1, hc1⟩ := h1
  obtain ⟨c2, hinj2, hc2⟩ := h2
  refine ⟨fun a => if a ∈ R' then c2 a else c1 a, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    by_cases haR : a ∈ R' <;> by_cases hbR : b ∈ R'
    · simp only [haR, hbR, ↓reduceIte] at hab
      exact hinj2 haR hbR hab
    · simp only [haR, hbR, ↓reduceIte] at hab
      have h2a := (hc2 a haR).1
      have h1b := (hc1 b (Finset.mem_sdiff.mpr ⟨hb, hbR⟩)).1
      simp only [window, Finset.mem_Icc] at h2a h1b
      omega
    · simp only [haR, hbR, ↓reduceIte] at hab
      have h1a := (hc1 a (Finset.mem_sdiff.mpr ⟨ha, haR⟩)).1
      have h2b := (hc2 b hbR).1
      simp only [window, Finset.mem_Icc] at h1a h2b
      omega
    · simp only [haR, hbR, ↓reduceIte] at hab
      exact hinj1 (Finset.mem_sdiff.mpr ⟨ha, haR⟩) (Finset.mem_sdiff.mpr ⟨hb, hbR⟩) hab
  · intro a ha
    by_cases haR : a ∈ R'
    · simp only [haR, ↓reduceIte]
      obtain ⟨hw2, hd2⟩ := hc2 a haR
      refine ⟨?_, hd2⟩
      simp only [window, Finset.mem_Icc] at hw2 ⊢
      exact ⟨by omega, by omega⟩
    · simp only [haR, ↓reduceIte]
      obtain ⟨hw1, hd1⟩ := hc1 a (Finset.mem_sdiff.mpr ⟨ha, haR⟩)
      refine ⟨?_, hd1⟩
      simp only [window, Finset.mem_Icc] at hw1 ⊢
      exact ⟨hw1.1, by omega⟩

/-- Elementary AM-GM bound `4 * (x * y) ≤ (x + y) ^ 2` on natural numbers. -/
@[category API, AMS 5 11]
theorem four_mul_le_add_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]

/-- Cardinality step reducing `(m + 1) * (m + 2)` to `m * (m + 1)`. -/
@[category API, AMS 5 11]
theorem peel_card_step_even {r r' p q m : ℕ}
    (hr : r ≤ (m + 1) * (m + 2)) (hpq : r ≤ p * (q + 1)) (hsum : r' + p + q = r) :
    r' ≤ m * (m + 1) := by
  have hsq : 4 * (p * (q + 1)) ≤ (p + (q + 1)) ^ 2 := four_mul_le_add_sq p (q + 1)
  by_cases h1 : p + q ≤ 2 * m
  · have hb : p + (q + 1) ≤ 2 * m + 1 := by omega
    have hsq2 : (p + (q + 1)) ^ 2 ≤ (2 * m + 1) ^ 2 := Nat.pow_le_pow_left hb 2
    have h4 : 4 * r ≤ 4 * (m * (m + 1)) + 1 := by nlinarith
    omega
  · by_cases h2 : p + q = 2 * m + 1
    · have hb : p + (q + 1) = 2 * (m + 1) := by omega
      have h4 : 4 * r ≤ 4 * ((m + 1) ^ 2) := by
        rw [hb] at hsq
        nlinarith
      have hr2 : r ≤ (m + 1) ^ 2 := by omega
      zify [h2, hr2] at hsum ⊢
      nlinarith
    · have hge : 2 * m + 2 ≤ p + q := by omega
      zify [hge, hr] at hsum ⊢
      nlinarith

/-- Every subset `R` of `[1, M]` of size at most `m * (m + 1)` has distinct multiples in `2*m*M`. -/
@[category API, AMS 5 11]
theorem hasDistinctMultiples_of_card_le_mul_succ :
    ∀ (m : ℕ) (R : Finset ℕ) (M start : ℕ),
      (∀ a ∈ R, 1 ≤ a) → (∀ a ∈ R, a ≤ M) → R.card ≤ m * (m + 1) →
      HasDistinctMultiples R start (2 * m * M)
  | 0, R, M, start, _, _, hcard => by
      have hR : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hR
      exact ⟨id, fun _ hx => absurd hx (by simp),
        fun _ ha => absurd ha (Finset.notMem_empty _)⟩
  | m + 1, R, M, start, hpos, hbound, hcard => by
      obtain ⟨R', hR'sub, hblock1, p, q, hpq, hsum⟩ :=
        peel_step_two_blocks R M start hpos hbound
      have hcard' : R'.card ≤ m * (m + 1) := peel_card_step_even hcard hpq hsum
      have h2 := hasDistinctMultiples_of_card_le_mul_succ m R' M (start + 2 * M)
        (fun a ha => hpos a (hR'sub ha)) (fun a ha => hbound a (hR'sub ha)) hcard'
      have hlen : 2 * M + 2 * m * M = 2 * (m + 1) * M := by ring
      rw [← hlen]
      exact glue_disjoint_windows hblock1 h2

/-- Multiplier `2 * m` works whenever `n ≤ m * (m + 1)`. -/
@[category API, AMS 5 11]
theorem works_of_le_mul_succ {n m : ℕ} (h : n ≤ m * (m + 1)) : Works n (2 * m) := by
  intro A M hcard _ hbound htwo start
  exact hasDistinctMultiples_of_card_le_mul_succ m A M start
    (fun a ha => by have := htwo a ha; omega) hbound (by omega)

/-- Every admissible multiplier for `1 ≤ n` is non-negative. -/
@[category API, AMS 5 11]
theorem isAdmissible_nonneg {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : IsAdmissible n c) :
    0 ≤ c := by
  by_contra hneg
  have hneg' : c < 0 := lt_of_not_ge hneg
  let A := Finset.Icc 2 (n + 1)
  have hcard : A.card = n := by
    simp only [A, Nat.card_Icc]
    omega
  have htwo : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    simp only [A, Finset.mem_Icc] at ha
    exact ha.1
  have h2mem : 2 ∈ A := by
    simp only [A, Finset.mem_Icc]
    omega
  have hsup_pos : (0 : ℝ) < ((A.sup id : ℕ) : ℝ) := by
    have h2le : 2 ≤ A.sup id := Finset.le_sup (f := id) h2mem
    exact_mod_cast (by omega : 0 < A.sup id)
  have hlen : c * ((A.sup id : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) := by
    simp only [Nat.cast_zero]
    exact le_of_lt (mul_neg_of_neg_of_pos hneg' hsup_pos)
  obtain ⟨_, _, hchoice⟩ := hc A hcard htwo 0 0 hlen
  have hw := (hchoice 2 h2mem).1
  simp only [window, Finset.mem_Icc] at hw
  omega

/-- Every working integer multiplier `k` is admissible as a real constant for `1 ≤ n`. -/
@[category API, AMS 5 11]
theorem isAdmissible_of_works {n k : ℕ} (hn : 1 ≤ n) (hW : Works n k) :
    IsAdmissible n (k : ℝ) := by
  intro A hcard htwo start length hlen
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hne
  have hMmem : M ∈ A := Finset.max'_mem A hne
  have hbound : ∀ a ∈ A, a ≤ M := fun a ha => Finset.le_max' A a ha
  have hsup : A.sup id = M := by
    apply le_antisymm
    · exact Finset.sup_le fun a ha => hbound a ha
    · exact Finset.le_sup (f := id) hMmem
  rw [hsup] at hlen
  have hlen_nat : k * M ≤ length := by
    exact_mod_cast hlen
  exact matching_mono_length A start (k * M) length hlen_nat
    (hW A M hcard hMmem hbound htwo start)

/-- `f n` is non-negative for every `1 ≤ n`. -/
@[category API, AMS 5 11]
theorem f_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ f n := by
  apply le_csInf
  · exact ⟨((2 * (Nat.sqrt n + 1) : ℕ) : ℝ),
      isAdmissible_of_works hn (works_of_le_mul_succ (m := Nat.sqrt n + 1)
        (by have := Nat.lt_succ_sqrt n; nlinarith))⟩
  · intro c hc
    exact isAdmissible_nonneg hn hc

/-- `f n` is bounded above by any working integer multiplier `k` for `1 ≤ n`. -/
@[category API, AMS 5 11]
theorem f_le_of_works {n k : ℕ} (hn : 1 ≤ n) (hW : Works n k) : f n ≤ (k : ℝ) := by
  apply csInf_le
  · exact ⟨0, fun c hc => isAdmissible_nonneg hn hc⟩
  · exact isAdmissible_of_works hn hW


/--
A problem of Erdős and Surányi [ErSu59], who proved
$$(\log n)^c \ll f(n) \ll n^{1/2}$$
for some constant $c>0$.

This is the upper bound.
-/
@[category research solved, AMS 11]
theorem erdos_709.variants.ersu_upper :
    f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  let m := Nat.sqrt n + 1
  have hW : Works n (2 * m) := works_of_le_mul_succ (by
    dsimp [m]
    have := Nat.lt_succ_sqrt n
    nlinarith)
  have hf0 : 0 ≤ f n := f_nonneg_of_one_le hn
  have hfle : f n ≤ ((2 * m : ℕ) : ℝ) := f_le_of_works hn hW
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hone_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hm_le : ((2 * m : ℕ) : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
    dsimp [m]
    push_cast
    linarith
  rw [Real.norm_of_nonneg hf0,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ← Real.sqrt_eq_rpow]
  linarith

/--
The lower bound here can be improved, using van Doorn's lower bound for [711] from [vD26], to
$$\frac{\log n}{\log\log n}\ll f(n).$$
-/
@[category research solved, AMS 11]
theorem erdos_709.variants.van_doorn_lower :
    (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop] f := by
  sorry

end Erdos709
