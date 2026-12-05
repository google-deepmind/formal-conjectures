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
# Erdős Problem 1066

*References:*
- [erdosproblems.com/1066](https://www.erdosproblems.com/1066)
- [Cs98] Csizmadia, G., *On the independence number of minimum distance graphs*.
  Discrete Comput. Geom. 20 (1998), 179-187.
- [Er87b] Erdős, P., *Some combinatorial and metric problems in geometry*.
  Intuitive geometry (Siófok, 1985) (1987), 167-177.
- [PaTo96] Pach, J. and Tóth, G., *On the independence number of coin graphs*.
  Geombinatorics 6 (1996), 30-33.
- [Po85] Pollack, R., *Increasing the minimum distance of a set of points*.
  J. Combin. Theory Ser. A 40 (1985), 450.
- [Sw02] Swanepoel, K. J., *Independence numbers of planar contact graphs*.
  Discrete Comput. Geom. 28 (2002), 649-670.
-/

@[expose] public section

open Filter SimpleGraph
open scoped EuclideanGeometry Topology

namespace Erdos1066

/-- $g(n)$: the largest $m$ such that, for every set $X$ of $n$ points of $\mathbb{R}^2$ with any
two distinct points at distance at least $1$, the graph on $X$ joining points at distance exactly
$1$ has an independent set with at least $m$ vertices. The set of such $m$ contains $0$ and is
bounded by $n$, so `sSup` is a true maximum. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset ℝ², X.card = n →
    (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      m ≤ (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum}

/-- For every admissible point set `X`, $g(|X|)$ is at most the independence number of its unit
distance graph. -/
@[category API, AMS 5 52]
theorem g_le (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    g X.card ≤ (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum := by
  refine csSup_le ⟨0, fun _ _ _ => Nat.zero_le _⟩ ?_
  intro m hm
  exact hm X rfl hX

/-- $g_d(n)$: the largest $m$ such that every set $X$ of $n$ points of $\mathbb{R}^d$ with any two
distinct points at distance at least $1$ contains at least $m$ points with pairwise distances
greater than $1$. For $d \geq 1$ the set of such $m$ contains $0$ and is bounded by $n$, so `sSup`
is a true maximum. -/
noncomputable def gDim (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset (ℝ^d), X.card = n →
    (X : Set (ℝ^d)).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      ∃ Y ⊆ X, m ≤ Y.card ∧ (Y : Set (ℝ^d)).Pairwise (fun x y ↦ 1 < dist x y)}

def erdos_1066.answer : ℝ := sorry

/--
Let $G$ be a graph given by $n$ points in $\mathbb{R}^2$, where any two distinct points are at
least distance $1$ apart, and we draw an edge between two points if they are distance $1$ apart.

Let $g(n)$ be maximal such that any such graph always has an independent set on at least $g(n)$
vertices. Estimate $g(n)$, or perhaps $\lim \frac{g(n)}{n}$.

We ask for $\lim g(n)/n$. The limit exists by Fekete's lemma, since placing two configurations far
apart shows $g(a+b) \leq g(a)+g(b)$.
-/
@[category research open, question value, AMS 5 52]
theorem erdos_1066 :
    Tendsto (fun n : ℕ ↦ (g n : ℝ) / n) atTop (𝓝 erdos_1066.answer) := by
  sorry

/--
Such graphs are always planar. Pollack [Po85] noted that the Four colour theorem implies
$g(n)\geq n/4$, since the graph is planar.
-/
@[category research solved, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000001"]
theorem erdos_1066.variants.pollack (n : ℕ) : (n : ℝ) / 4 ≤ (g n : ℝ) := by
  sorry

/--
This lower bound has been improved to $\frac{9}{35}n$ by Csizmadia [Cs98] and then
$\frac{8}{31}n$ by Swanepoel [Sw02].
-/
@[category research solved, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000001"]
theorem erdos_1066.variants.swanepoel (n : ℕ) : (8 / 31 : ℝ) * n ≤ (g n : ℝ) := by
  sorry

/--
Erdős initially thought that $g(n)=n/3$, but Chung and Graham, and independently Pach, gave a
construction that shows $g(n)\leq \frac{6}{19}n$. Pach and Tóth [PaTo96] improved this to
$g(n)\leq \frac{5}{16}n$.

Since $g(1) = 1$, the bound cannot hold for all $n$, so it is stated for infinitely many $n$,
with $5/16$ replaced by $5/16+\varepsilon$ for every $\varepsilon > 0$.
-/
@[category research solved, AMS 5 52]
theorem erdos_1066.variants.pach_toth :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n := by
  sorry

namespace HigherDimDisproof

open scoped BigOperators RealInnerProductSpace

noncomputable section

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The finite field `GF(2^(2*t + 1))`. -/
private abbrev F (t : ℕ) : Type := GaloisField 2 (2 * t + 1)

private local instance (t : ℕ) : Fintype (F t) := Fintype.ofFinite (F t)
private local instance (t : ℕ) : DecidableEq (F t) := Classical.decEq (F t)

/-- The `2^(2*t + 2)`-element vector space `F × ZMod 2` over `F₂`. -/
private abbrev V (t : ℕ) : Type := F t × ZMod 2

/-- Canonical ring homomorphism `ZMod 2 →+* F t`. -/
private def zmodToF {t : ℕ} : ZMod 2 →+* F t := ZMod.castHom (dvd_refl 2) (F t)

private lemma card_F (t : ℕ) : Fintype.card (F t) = 2 ^ (2 * t + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (2 * t + 1) (Nat.succ_ne_zero _)

private lemma card_V (t : ℕ) : Fintype.card (V t) = 2 ^ (2 * t + 2) := by
  rw [Fintype.card_prod, card_F, ZMod.card]
  ring

private lemma charTwo_add_self {t : ℕ} (a : F t) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

/-- Field trace `GF(2^(2*t+1)) → GF(2)` valued inside `F t`. -/
private def tr {t : ℕ} (x : F t) : F t :=
  ∑ k ∈ Finset.range (2 * t + 1), x ^ (2 ^ k)

private lemma tr_add {t : ℕ} (x y : F t) : tr (x + y) = tr x + tr y := by
  unfold tr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact add_pow_char_pow x y 2 k

private lemma tr_zero {t : ℕ} : tr (0 : F t) = 0 := by
  unfold tr
  refine Finset.sum_eq_zero fun k _ => ?_
  exact zero_pow (pow_ne_zero k two_ne_zero)

private lemma tr_one {t : ℕ} : tr (1 : F t) = 1 := by
  unfold tr
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  have h2 : (2 : F t) = 0 := CharP.cast_eq_zero (F t) 2
  simp [h2]

private lemma pow_card_F {t : ℕ} (x : F t) : x ^ (2 ^ (2 * t + 1)) = x := by
  have h := FiniteField.pow_card x
  rwa [card_F] at h

private lemma tr_sq {t : ℕ} (x : F t) : tr (x ^ 2) = tr x := by
  unfold tr
  have h1 : ∀ k, (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := fun k => by
    rw [← pow_mul, pow_succ']
  simp_rw [h1]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_zero, pow_one]
  rw [pow_card_F, add_comm]

private lemma tr_pow_two_pow {t : ℕ} (r : ℕ) (x : F t) : tr (x ^ (2 ^ r)) = tr x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, tr_sq, ih]

private lemma sum_sq_charTwo {t : ℕ} {ι : Type*} (s : Finset ι) (f : ι → F t) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char _ _ 2, ih]

private lemma tr_sq_eq_self {t : ℕ} (x : F t) : (tr x) ^ 2 = tr x := by
  have h : (tr x) ^ 2 = ∑ k ∈ Finset.range (2 * t + 1), (x ^ (2 ^ k)) ^ 2 := by
    unfold tr
    exact sum_sq_charTwo _ _
  rw [h]
  have h2 : ∀ k, (x ^ (2 ^ k)) ^ 2 = (x ^ 2) ^ (2 ^ k) := fun k => by
    rw [← pow_mul, ← pow_mul, mul_comm (2 ^ k) 2]
  simp_rw [h2]
  exact tr_sq x

/-- An element `a : F t` lies in the prime subfield `{0, 1}`. -/
private def IsBit {t : ℕ} (a : F t) : Prop := a = 0 ∨ a = 1

private lemma isBit_zero {t : ℕ} : IsBit (0 : F t) := Or.inl rfl
private lemma isBit_one {t : ℕ} : IsBit (1 : F t) := Or.inr rfl

private lemma isBit_add {t : ℕ} {a b : F t} (ha : IsBit a) (hb : IsBit b) : IsBit (a + b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact Or.inl (charTwo_add_self 1)

private lemma isBit_mul {t : ℕ} {a b : F t} (ha : IsBit a) (hb : IsBit b) : IsBit (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [IsBit]

private lemma isBit_sum {t : ℕ} {ι : Type*} (s : Finset ι) (f : ι → F t)
    (hf : ∀ i ∈ s, IsBit (f i)) : IsBit (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBit_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBit_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isBit_tr {t : ℕ} (x : F t) : IsBit (tr x) := by
  have h : tr x * (tr x - 1) = 0 := by
    have hsq := tr_sq_eq_self x
    calc tr x * (tr x - 1) = (tr x) ^ 2 - tr x := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma isBit_zmodToF {t : ℕ} (b : ZMod 2) : IsBit (zmodToF (t := t) b) := by
  fin_cases b
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

private lemma tr_mul_isBit {t : ℕ} {c : F t} (hc : IsBit c) (x : F t) : tr (c * x) = c * tr x := by
  rcases hc with rfl | rfl
  · simp [tr_zero]
  · simp

private lemma tr_nondeg {t : ℕ} (x : F t) (hx : ∀ y : F t, tr (x * y) = 0) : x = 0 := by
  by_contra hne
  have h := hx x⁻¹
  rw [mul_inv_cancel₀ hne, tr_one] at h
  exact one_ne_zero h

/-- The base quadratic form `q0(z) = ∑_{k=1}^t tr(z^(2^k + 1))` on `F t`. -/
private def q0 {t : ℕ} (z : F t) : F t :=
  ∑ k ∈ Finset.Ico 1 (t + 1), tr (z ^ (2 ^ k + 1))

private lemma isBit_q0 {t : ℕ} (z : F t) : IsBit (q0 z) :=
  isBit_sum _ _ fun _ _ => isBit_tr _

private lemma q0_polar {t : ℕ} (z w : F t) :
    q0 (z + w) + q0 z + q0 w = tr (z * w) + tr z * tr w := by
  have hterm : ∀ k ∈ Finset.Ico 1 (t + 1),
      tr ((z + w) ^ (2 ^ k + 1)) + tr (z ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1)) =
        tr (z ^ (2 ^ k) * w) + tr (z ^ (2 ^ (2 * t + 1 - k)) * w) := by
    intro k hk
    have hk_le : k ≤ 2 * t + 1 := by
      have := (Finset.mem_Ico.mp hk).2
      omega
    have hexp : (z + w) ^ (2 ^ k + 1) =
        z ^ (2 ^ k + 1) + w ^ (2 ^ k + 1) + z ^ (2 ^ k) * w + z * w ^ (2 ^ k) := by
      rw [pow_succ, add_pow_char_pow z w 2 k]
      ring
    rw [hexp, tr_add, tr_add, tr_add]
    have hcancel :
        tr (z ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1)) + tr (z ^ (2 ^ k) * w) + tr (z * w ^ (2 ^ k)) +
          tr (z ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1)) =
        tr (z ^ (2 ^ k) * w) + tr (z * w ^ (2 ^ k)) := by
      have hz := charTwo_add_self (tr (z ^ (2 ^ k + 1)))
      have hw := charTwo_add_self (tr (w ^ (2 ^ k + 1)))
      calc tr (z ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1)) + tr (z ^ (2 ^ k) * w) +
              tr (z * w ^ (2 ^ k)) + tr (z ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1))
          = (tr (z ^ (2 ^ k + 1)) + tr (z ^ (2 ^ k + 1))) +
            (tr (w ^ (2 ^ k + 1)) + tr (w ^ (2 ^ k + 1))) +
            (tr (z ^ (2 ^ k) * w) + tr (z * w ^ (2 ^ k))) := by ring
        _ = tr (z ^ (2 ^ k) * w) + tr (z * w ^ (2 ^ k)) := by rw [hz, hw, zero_add, zero_add]
    rw [hcancel]
    congr 1
    rw [← tr_pow_two_pow (2 * t + 1 - k) (z * w ^ (2 ^ k))]
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hk_le, pow_card_F]
  have hsum :
      q0 (z + w) + q0 z + q0 w =
        ∑ k ∈ Finset.Ico 1 (t + 1),
          (tr (z ^ (2 ^ k) * w) + tr (z ^ (2 ^ (2 * t + 1 - k)) * w)) := by
    unfold q0
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum, Finset.sum_add_distrib]
  have hbij :
      ∑ k ∈ Finset.Ico 1 (t + 1), tr (z ^ (2 ^ (2 * t + 1 - k)) * w) =
        ∑ j ∈ Finset.Ico (t + 1) (2 * t + 1), tr (z ^ (2 ^ j) * w) := by
    refine Finset.sum_nbij' (fun k => 2 * t + 1 - k) (fun j => 2 * t + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      omega
    · intro k _; rfl
  rw [hbij, Finset.sum_Ico_consecutive (fun j => tr (z ^ (2 ^ j) * w)) (by omega) (by omega)]
  have hrange :
      ∑ j ∈ Finset.range (2 * t + 1), tr (z ^ (2 ^ j) * w) =
        tr (z * w) + ∑ j ∈ Finset.Ico 1 (2 * t + 1), tr (z ^ (2 ^ j) * w) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega)]
    simp
  have htr_all :
      ∑ j ∈ Finset.range (2 * t + 1), tr (z ^ (2 ^ j) * w) = tr z * tr w := by
    have hlin :
        ∑ j ∈ Finset.range (2 * t + 1), tr (z ^ (2 ^ j) * w) =
          tr (∑ j ∈ Finset.range (2 * t + 1), z ^ (2 ^ j) * w) := by
      clear hrange hbij hsum hterm
      induction (Finset.range (2 * t + 1)) using Finset.induction_on with
      | empty => simp [tr_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add, ih]
    rw [hlin, ← Finset.sum_mul]
    exact tr_mul_isBit (isBit_tr z) w
  have h1 : tr (z * w) + ∑ j ∈ Finset.Ico 1 (2 * t + 1), tr (z ^ (2 ^ j) * w) = tr z * tr w := by
    rw [← hrange, htr_all]
  calc ∑ j ∈ Finset.Ico 1 (2 * t + 1), tr (z ^ (2 ^ j) * w)
      = (tr (z * w) + tr (z * w)) + ∑ j ∈ Finset.Ico 1 (2 * t + 1), tr (z ^ (2 ^ j) * w) := by
        rw [charTwo_add_self, zero_add]
    _ = tr (z * w) + (tr (z * w) + ∑ j ∈ Finset.Ico 1 (2 * t + 1), tr (z ^ (2 ^ j) * w)) := by
        ring
    _ = tr (z * w) + tr z * tr w := by rw [h1]

/-- The Kantor–Kerdock quadratic form `Q u : V t → F t` (valued in `{0, 1}`). -/
private def Q {t : ℕ} (u : F t) (z : V t) : F t :=
  q0 (u * z.1) + zmodToF z.2 * tr (u * z.1)

private lemma isBit_Q {t : ℕ} (u : F t) (z : V t) : IsBit (Q u z) :=
  isBit_add (isBit_q0 _) (isBit_mul (isBit_zmodToF _) (isBit_tr _))

/-- Polarization of `Q u`: an alternating bilinear form on `V t`. -/
private def B {t : ℕ} (u : F t) (z w : V t) : F t :=
  tr (u ^ 2 * z.1 * w.1) + tr (u * z.1) * tr (u * w.1) +
    zmodToF z.2 * tr (u * w.1) + zmodToF w.2 * tr (u * z.1)

private lemma isBit_B {t : ℕ} (u : F t) (z w : V t) : IsBit (B u z w) :=
  isBit_add (isBit_add (isBit_add (isBit_tr _) (isBit_mul (isBit_tr _) (isBit_tr _)))
    (isBit_mul (isBit_zmodToF _) (isBit_tr _)))
    (isBit_mul (isBit_zmodToF _) (isBit_tr _))

private lemma Q_polar {t : ℕ} (u : F t) (z w : V t) :
    Q u (z + w) + Q u z + Q u w = B u z w := by
  unfold Q B
  have h1 : u * (z + w).1 = u * z.1 + u * w.1 := by
    simp [mul_add]
  have h2 : zmodToF (t := t) (z + w).2 = zmodToF z.2 + zmodToF w.2 :=
    map_add zmodToF z.2 w.2
  rw [h1, h2, tr_add]
  have hp := q0_polar (u * z.1) (u * w.1)
  have hmul : u * z.1 * (u * w.1) = u ^ 2 * z.1 * w.1 := by ring
  rw [hmul] at hp
  have hq : q0 (u * z.1 + u * w.1) + q0 (u * z.1) + q0 (u * w.1) =
      tr (u ^ 2 * z.1 * w.1) + tr (u * z.1) * tr (u * w.1) := hp
  have hc1 := charTwo_add_self (zmodToF z.2 * tr (u * z.1))
  have hc2 := charTwo_add_self (zmodToF w.2 * tr (u * w.1))
  calc q0 (u * z.1 + u * w.1) + (zmodToF z.2 + zmodToF w.2) * (tr (u * z.1) + tr (u * w.1)) +
        (q0 (u * z.1) + zmodToF z.2 * tr (u * z.1)) +
        (q0 (u * w.1) + zmodToF w.2 * tr (u * w.1))
      = (q0 (u * z.1 + u * w.1) + q0 (u * z.1) + q0 (u * w.1)) +
        (zmodToF z.2 * tr (u * z.1) + zmodToF z.2 * tr (u * z.1)) +
        (zmodToF w.2 * tr (u * w.1) + zmodToF w.2 * tr (u * w.1)) +
        zmodToF z.2 * tr (u * w.1) + zmodToF w.2 * tr (u * z.1) := by ring
    _ = tr (u ^ 2 * z.1 * w.1) + tr (u * z.1) * tr (u * w.1) +
        zmodToF z.2 * tr (u * w.1) + zmodToF w.2 * tr (u * z.1) := by
      rw [hq, hc1, hc2, add_zero, add_zero]

private lemma B_add_left {t : ℕ} (u : F t) (z₁ z₂ w : V t) :
    B u (z₁ + z₂) w = B u z₁ w + B u z₂ w := by
  unfold B
  have h1 : u ^ 2 * (z₁ + z₂).1 * w.1 = u ^ 2 * z₁.1 * w.1 + u ^ 2 * z₂.1 * w.1 := by
    simp [mul_add, add_mul]
  have h2 : u * (z₁ + z₂).1 = u * z₁.1 + u * z₂.1 := by simp [mul_add]
  have h3 : zmodToF (t := t) (z₁ + z₂).2 = zmodToF z₁.2 + zmodToF z₂.2 :=
    map_add zmodToF z₁.2 z₂.2
  rw [h1, h2, h3, tr_add, tr_add]
  ring

/-- The 6-line non-degeneracy proof for `B u₁ + B u₂` when `u₁ ≠ u₂`. -/
private lemma B_diff_nondeg {t : ℕ} {u₁ u₂ : F t} (hu : u₁ ≠ u₂) {h : V t} (hh : h ≠ 0) :
    ∃ z : V t, B u₁ z h + B u₂ z h = 1 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ z : V t, B u₁ z h + B u₂ z h = 0 := by
    intro z
    rcases isBit_add (isBit_B u₁ z h) (isBit_B u₂ z h) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone z)
  have hu_add : u₁ + u₂ ≠ 0 := by
    intro heq
    apply hu
    calc u₁ = u₁ + (u₂ + u₂) := by rw [charTwo_add_self, add_zero]
      _ = (u₁ + u₂) + u₂ := by ring
      _ = u₂ := by rw [heq, zero_add]
  -- Step 1: set z = (0, 1) to get tr ((u₁ + u₂) * h.1) = 0.
  have hstep1 : tr ((u₁ + u₂) * h.1) = 0 := by
    have hz := hall (0, 1)
    unfold B at hz
    simp only [mul_zero, zero_mul, tr_zero, zero_add, add_zero, map_one, one_mul] at hz
    rw [add_mul, tr_add]
    exact hz
  -- Step 2: set z = (y, 0) for arbitrary y to deduce (u₁ + u₂)^2 * h.1 = c₁ * u₁ + c₂ * u₂.
  set c₁ : F t := tr (u₁ * h.1) + zmodToF h.2
  set c₂ : F t := tr (u₂ * h.1) + zmodToF h.2
  have hstep2 : (u₁ + u₂) ^ 2 * h.1 + c₁ * u₁ + c₂ * u₂ = 0 := by
    apply tr_nondeg
    intro y
    have hz := hall (y, 0)
    have hsq_add : (u₁ + u₂) ^ 2 = u₁ ^ 2 + u₂ ^ 2 := add_pow_char u₁ u₂ 2
    have hlin :
        tr (((u₁ + u₂) ^ 2 * h.1 + c₁ * u₁ + c₂ * u₂) * y) =
          B u₁ (y, 0) h + B u₂ (y, 0) h := by
      unfold B
      simp only [map_zero, zero_mul, add_zero]
      rw [hsq_add, add_mul, add_mul, add_mul, add_mul, tr_add, tr_add, tr_add]
      have hc1_bit : IsBit c₁ := isBit_add (isBit_tr _) (isBit_zmodToF _)
      have hc2_bit : IsBit c₂ := isBit_add (isBit_tr _) (isBit_zmodToF _)
      rw [mul_assoc c₁, tr_mul_isBit hc1_bit, mul_assoc c₂, tr_mul_isBit hc2_bit]
      have hmul1 : u₁ ^ 2 * h.1 * y = u₁ ^ 2 * y * h.1 := by ring
      have hmul2 : u₂ ^ 2 * h.1 * y = u₂ ^ 2 * y * h.1 := by ring
      rw [hmul1, hmul2]
      dsimp only [c₁, c₂]
      ring
    rw [hlin, hz]
  -- Step 3: c₁ = c₂ since c₁ + c₂ = tr ((u₁ + u₂) * h.1) = 0.
  have hc_eq : c₁ = c₂ := by
    have hsum : c₁ + c₂ = 0 := by
      dsimp only [c₁, c₂]
      have hh2 := charTwo_add_self (zmodToF (t := t) h.2)
      calc tr (u₁ * h.1) + zmodToF h.2 + (tr (u₂ * h.1) + zmodToF h.2)
          = (tr (u₁ * h.1) + tr (u₂ * h.1)) + (zmodToF h.2 + zmodToF h.2) := by ring
        _ = tr ((u₁ + u₂) * h.1) + 0 := by rw [← tr_add, ← add_mul, hh2]
        _ = 0 := by rw [hstep1, add_zero]
    calc c₁ = c₁ + (c₂ + c₂) := by rw [charTwo_add_self, add_zero]
      _ = (c₁ + c₂) + c₂ := by ring
      _ = c₂ := by rw [hsum, zero_add]
  -- Step 4: (u₁ + u₂) * h.1 = c₁, so c₁ = tr(c₁) = tr((u₁ + u₂) * h.1) = 0.
  have hprod : (u₁ + u₂) * h.1 = c₁ := by
    rw [← hc_eq] at hstep2
    have hfac : (u₁ + u₂) * ((u₁ + u₂) * h.1 + c₁) = 0 := by
      calc (u₁ + u₂) * ((u₁ + u₂) * h.1 + c₁)
          = (u₁ + u₂) ^ 2 * h.1 + c₁ * u₁ + c₁ * u₂ := by ring
        _ = 0 := hstep2
    have hzero := (mul_eq_zero.mp hfac).resolve_left hu_add
    calc (u₁ + u₂) * h.1 = (u₁ + u₂) * h.1 + (c₁ + c₁) := by rw [charTwo_add_self, add_zero]
      _ = ((u₁ + u₂) * h.1 + c₁) + c₁ := by ring
      _ = c₁ := by rw [hzero, zero_add]
  have hc1_zero : c₁ = 0 := by
    have hc1_bit : IsBit c₁ := isBit_add (isBit_tr _) (isBit_zmodToF _)
    have htrc : tr c₁ = 0 := by rw [← hprod, hstep1]
    rcases hc1_bit with h0 | h1
    · exact h0
    · rw [h1, tr_one] at htrc
      exact absurd htrc one_ne_zero
  -- Step 5: h.1 = 0 and h.2 = 0, contradicting h ≠ 0.
  have hh1 : h.1 = 0 := by
    rw [hc1_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hu_add
  have hh2 : h.2 = 0 := by
    dsimp only [c₁] at hc1_zero
    rw [hh1, mul_zero, tr_zero, zero_add] at hc1_zero
    by_contra hne
    have h1 : h.2 = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) h.2 hne
    rw [h1, map_one] at hc1_zero
    exact one_ne_zero hc1_zero
  exact hh (Prod.ext hh1 hh2)

/-- Sign character `0 ↦ 1`, `1 ↦ -1` on `F t`. -/
private def sgn {t : ℕ} (a : F t) : ℝ :=
  if a = 0 then 1 else -1

private lemma sgn_zero {t : ℕ} : sgn (0 : F t) = 1 := by simp [sgn]

private lemma sgn_one {t : ℕ} : sgn (1 : F t) = -1 := by simp [sgn]

private lemma sgn_add {t : ℕ} {a b : F t} (ha : IsBit a) (hb : IsBit b) :
    sgn (a + b) = sgn a * sgn b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [sgn]
  · simp [sgn]
  · simp [sgn]
  · simp [sgn, charTwo_add_self]

/-- Linear functional on `V t` parameterized by `a : V t`. -/
private def lin {t : ℕ} (a z : V t) : F t :=
  tr (a.1 * z.1) + zmodToF (a.2 * z.2)

private lemma isBit_lin {t : ℕ} (a z : V t) : IsBit (lin a z) :=
  isBit_add (isBit_tr _) (isBit_zmodToF _)

private lemma lin_add_right {t : ℕ} (a z w : V t) : lin a (z + w) = lin a z + lin a w := by
  unfold lin
  have h1 : a.1 * (z + w).1 = a.1 * z.1 + a.1 * w.1 := by simp [mul_add]
  have h2 : zmodToF (t := t) (a.2 * (z + w).2) = zmodToF (a.2 * z.2) + zmodToF (a.2 * w.2) := by
    change zmodToF (a.2 * (z.2 + w.2)) = _
    rw [mul_add, map_add]
  rw [h1, tr_add, h2]
  ring

private lemma lin_add_left {t : ℕ} (a b z : V t) : lin (a + b) z = lin a z + lin b z := by
  unfold lin
  have h1 : (a + b).1 * z.1 = a.1 * z.1 + b.1 * z.1 := by simp [add_mul]
  have h2 : zmodToF (t := t) ((a + b).2 * z.2) = zmodToF (a.2 * z.2) + zmodToF (b.2 * z.2) := by
    change zmodToF ((a.2 + b.2) * z.2) = _
    rw [add_mul, map_add]
  rw [h1, tr_add, h2]
  ring

/-- Character sum over a finite `F₂`-vector space vanishes for any nontrivial additive map. -/
private lemma sum_sgn_eq_zero_of_add {t : ℕ} (f : V t → F t) (hf_bit : ∀ z, IsBit (f z))
    (hf_add : ∀ z w, f (z + w) = f z + f w) (h_exists : ∃ z₀, f z₀ = 1) :
    ∑ z : V t, sgn (f z) = 0 := by
  rcases h_exists with ⟨z₀, hz₀⟩
  have hshift : ∑ z : V t, sgn (f (z + z₀)) = ∑ z : V t, sgn (f z) :=
    Equiv.sum_comp (Equiv.addRight z₀) (fun z => sgn (f z))
  have hneg : ∑ z : V t, sgn (f (z + z₀)) = -(∑ z : V t, sgn (f z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hf_add, hz₀, sgn_add (hf_bit z) isBit_one, sgn_one, mul_neg_one]
  linarith

/-- Unnormalized MUB basis vector `v u a : V t → ℝ` with entries in `{-1, +1}`. -/
private def mubVec {t : ℕ} (u : F t) (a z : V t) : ℝ :=
  sgn (Q u z + lin a z)

private lemma mubVec_same_eq {t : ℕ} (u : F t) (a : V t) :
    ∑ z : V t, mubVec u a z * mubVec u a z = (2 ^ (2 * t + 2) : ℝ) := by
  have h : ∀ z : V t, mubVec u a z * mubVec u a z = 1 := by
    intro z
    unfold mubVec sgn
    split_ifs <;> norm_num
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V]
  norm_cast

private lemma mubVec_same_ne {t : ℕ} (u : F t) {a b : V t} (hab : a ≠ b) :
    ∑ z : V t, mubVec u a z * mubVec u b z = 0 := by
  have hprod : ∀ z : V t, mubVec u a z * mubVec u b z = sgn (lin (a + b) z) := by
    intro z
    unfold mubVec
    rw [← sgn_add (isBit_add (isBit_Q u z) (isBit_lin a z))
      (isBit_add (isBit_Q u z) (isBit_lin b z))]
    congr 1
    rw [lin_add_left]
    have hq := charTwo_add_self (Q u z)
    calc Q u z + lin a z + (Q u z + lin b z)
        = (Q u z + Q u z) + (lin a z + lin b z) := by ring
      _ = lin a z + lin b z := by rw [hq, zero_add]
  simp_rw [hprod]
  apply sum_sgn_eq_zero_of_add (lin (a + b)) (fun z => isBit_lin _ z) (lin_add_right _)
  by_cases h2 : a.2 ≠ b.2
  · refine ⟨(0, 1), ?_⟩
    unfold lin
    simp only [mul_zero, tr_zero, zero_add, mul_one]
    change zmodToF (a.2 + b.2) = 1
    have hxy1 : a.2 + b.2 = 1 :=
      (by decide : ∀ x y : ZMod 2, x ≠ y → x + y = 1) a.2 b.2 h2
    rw [hxy1, map_one]
  · push Not at h2
    have h1 : a.1 ≠ b.1 := fun heq => hab (Prod.ext heq h2)
    have hadd : a.1 + b.1 ≠ 0 := by
      intro heq
      apply h1
      calc a.1 = a.1 + (b.1 + b.1) := by rw [charTwo_add_self, add_zero]
        _ = (a.1 + b.1) + b.1 := by ring
        _ = b.1 := by rw [heq, zero_add]
    refine ⟨((a.1 + b.1)⁻¹, 0), ?_⟩
    unfold lin
    simp only [mul_zero, map_zero, add_zero]
    change tr ((a.1 + b.1) * (a.1 + b.1)⁻¹) = 1
    rw [mul_inv_cancel₀ hadd, tr_one]

/-- Key Parseval/bentness theorem: distinct Kantor–Kerdock bases have dot products `± 2^(t+1)`. -/
private lemma mubVec_diff_sq {t : ℕ} {u₁ u₂ : F t} (hu : u₁ ≠ u₂) (a b : V t) :
    (∑ z : V t, mubVec u₁ a z * mubVec u₂ b z) ^ 2 = ((2 ^ (t + 1) : ℝ)) ^ 2 := by
  set f : V t → F t := fun z => Q u₁ z + Q u₂ z + lin (a + b) z
  have hf_bit : ∀ z, IsBit (f z) := fun z =>
    isBit_add (isBit_add (isBit_Q u₁ z) (isBit_Q u₂ z)) (isBit_lin _ z)
  have hprod : ∀ z : V t, mubVec u₁ a z * mubVec u₂ b z = sgn (f z) := by
    intro z
    unfold mubVec
    rw [← sgn_add (isBit_add (isBit_Q u₁ z) (isBit_lin a z))
      (isBit_add (isBit_Q u₂ z) (isBit_lin b z))]
    congr 1
    dsimp only [f]
    rw [lin_add_left]
    ring
  simp_rw [hprod]
  rw [sq, Finset.sum_mul_sum]
  have hreindex' :
      ∑ z : V t, ∑ w : V t, sgn (f z) * sgn (f w) =
        ∑ h : V t, ∑ z : V t, sgn (f z + f (z + h)) := by
    have hstep :
        ∑ z : V t, ∑ w : V t, sgn (f z) * sgn (f w) =
          ∑ z : V t, ∑ h : V t, sgn (f z) * sgn (f (z + h)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      exact (Equiv.sum_comp (Equiv.addLeft z) (fun w => sgn (f z) * sgn (f w))).symm
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ => ?_
    exact (sgn_add (hf_bit z) (hf_bit (z + h))).symm
  rw [hreindex']
  have hinner : ∀ h : V t,
      ∑ z : V t, sgn (f z + f (z + h)) = if h = 0 then (2 ^ (2 * t + 2) : ℝ) else 0 := by
    intro h
    split_ifs with hh
    · subst hh
      simp_rw [add_zero, charTwo_add_self, sgn_zero]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_V]
      norm_cast
    · have hdiff : ∀ z : V t, f z + f (z + h) = (B u₁ z h + B u₂ z h) + f h := by
        intro z
        dsimp only [f]
        have hq1 := Q_polar u₁ z h
        have hq2 := Q_polar u₂ z h
        have hl := lin_add_right (a + b) z h
        have hlin_c := charTwo_add_self (lin (a + b) z)
        have hq1_c := charTwo_add_self (Q u₁ h)
        have hq2_c := charTwo_add_self (Q u₂ h)
        calc Q u₁ z + Q u₂ z + lin (a + b) z +
              (Q u₁ (z + h) + Q u₂ (z + h) + lin (a + b) (z + h))
            = (Q u₁ (z + h) + Q u₁ z + Q u₁ h) + (Q u₂ (z + h) + Q u₂ z + Q u₂ h) +
              (lin (a + b) z + lin (a + b) z) +
              (Q u₁ h + Q u₂ h + lin (a + b) h) - (Q u₁ h + Q u₁ h) - (Q u₂ h + Q u₂ h) := by
                rw [hl]; ring
          _ = (B u₁ z h + B u₂ z h) + (Q u₁ h + Q u₂ h + lin (a + b) h) := by
                rw [hq1, hq2, hlin_c, hq1_c, hq2_c, add_zero, sub_zero, sub_zero]
      have hfactor : ∑ z : V t, sgn (f z + f (z + h)) =
          sgn (f h) * ∑ z : V t, sgn (B u₁ z h + B u₂ z h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hdiff z, sgn_add (isBit_add (isBit_B u₁ z h) (isBit_B u₂ z h)) (hf_bit h), mul_comm]
      rw [hfactor]
      have hzero : ∑ z : V t, sgn (B u₁ z h + B u₂ z h) = 0 := by
        apply sum_sgn_eq_zero_of_add (fun z => B u₁ z h + B u₂ z h)
          (fun z => isBit_add (isBit_B u₁ z h) (isBit_B u₂ z h))
        · intro z₁ z₂
          rw [B_add_left, B_add_left]
          ring
        · exact B_diff_nondeg hu hh
      rw [hzero, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (0 : V t)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hpow : (2 ^ (2 * t + 2) : ℝ) = ((2 ^ (t + 1) : ℝ)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  exact hpow

private lemma mubVec_diff_eq {t : ℕ} {u₁ u₂ : F t} (hu : u₁ ≠ u₂) (a b : V t) :
    ∑ z : V t, mubVec u₁ a z * mubVec u₂ b z = (2 ^ (t + 1) : ℝ) ∨
      ∑ z : V t, mubVec u₁ a z * mubVec u₂ b z = -(2 ^ (t + 1) : ℝ) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (mubVec_diff_sq hu a b)

/- ### De Caen simplex lifting in `EuclideanSpace ℝ (V t ⊕ F t)` -/

/-- Index type for ambient Euclidean space of dimension `d = N + r = 3 * 2^(2*t + 1)`. -/
private abbrev Idx (t : ℕ) : Type := V t ⊕ F t

private lemma card_Idx (t : ℕ) : Fintype.card (Idx t) = 3 * 2 ^ (2 * t + 1) := by
  rw [Fintype.card_sum, card_V, card_F]
  have h : 2 ^ (2 * t + 2) = 2 * 2 ^ (2 * t + 1) := by ring
  omega

/-- The lifted point `pt t (u, a) ∈ EuclideanSpace ℝ (V t ⊕ F t)`. -/
private def pt (t : ℕ) (p : F t × V t) : EuclideanSpace ℝ (Idx t) :=
  WithLp.toLp 2 fun i =>
    match i with
    | Sum.inl z => mubVec p.1 p.2 z / (Real.sqrt 2 * (2 ^ (t + 1) : ℝ))
    | Sum.inr j =>
        ((if j = p.1 then (1 : ℝ) else 0) - 1 / (2 ^ (2 * t + 1) : ℝ)) /
          (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ))

private lemma inner_pt_decomp (t : ℕ) (p q : F t × V t) :
    inner ℝ (pt t p) (pt t q) =
      (∑ z : V t, mubVec p.1 p.2 z * mubVec q.1 q.2 z) / (2 * (2 ^ (2 * t + 2) : ℝ)) +
        ((if p.1 = q.1 then (1 : ℝ) else 0) - 1 / (2 ^ (2 * t + 1) : ℝ)) /
          (2 * (2 ^ (t + 1) : ℝ)) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sum_type]
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hpow_pos : (0 : ℝ) ≤ (2 ^ (t + 1) : ℝ) := by positivity
  have hleft :
      ∑ z : V t, (pt t q) (Sum.inl z) * (pt t p) (Sum.inl z) =
        (∑ z : V t, mubVec p.1 p.2 z * mubVec q.1 q.2 z) / (2 * (2 ^ (2 * t + 2) : ℝ)) := by
    have hterm : ∀ z : V t,
        (pt t q) (Sum.inl z) * (pt t p) (Sum.inl z) =
          (mubVec p.1 p.2 z * mubVec q.1 q.2 z) / (2 * (2 ^ (2 * t + 2) : ℝ)) := by
      intro z
      change (mubVec q.1 q.2 z / (Real.sqrt 2 * (2 ^ (t + 1) : ℝ))) *
          (mubVec p.1 p.2 z / (Real.sqrt 2 * (2 ^ (t + 1) : ℝ))) = _
      rw [div_mul_div_comm]
      have hden :
          (Real.sqrt 2 * (2 ^ (t + 1) : ℝ)) * (Real.sqrt 2 * (2 ^ (t + 1) : ℝ)) =
            2 * (2 ^ (2 * t + 2) : ℝ) := by
        calc (Real.sqrt 2 * (2 ^ (t + 1) : ℝ)) * (Real.sqrt 2 * (2 ^ (t + 1) : ℝ))
            = (Real.sqrt 2 * Real.sqrt 2) * ((2 ^ (t + 1) : ℝ) ^ 2) := by ring
          _ = 2 * (2 ^ (2 * t + 2) : ℝ) := by
              rw [Real.mul_self_sqrt h2pos, ← pow_mul]
              congr 2; ring
      rw [hden, mul_comm (mubVec q.1 q.2 z)]
    simp_rw [hterm]
    rw [Finset.sum_div]
  have hright :
      ∑ j : F t, (pt t q) (Sum.inr j) * (pt t p) (Sum.inr j) =
        ((if p.1 = q.1 then (1 : ℝ) else 0) - 1 / (2 ^ (2 * t + 1) : ℝ)) /
          (2 * (2 ^ (t + 1) : ℝ)) := by
    set r : ℝ := (2 ^ (2 * t + 1) : ℝ)
    have hr_ne : r ≠ 0 := by positivity
    have hden :
        (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ)) *
          (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ)) = 2 * (2 ^ (t + 1) : ℝ) := by
      calc (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ)) *
              (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ))
          = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sqrt (2 ^ (t + 1) : ℝ) * Real.sqrt (2 ^ (t + 1) : ℝ)) := by ring
        _ = 2 * (2 ^ (t + 1) : ℝ) := by
            rw [Real.mul_self_sqrt h2pos, Real.mul_self_sqrt hpow_pos]
    have hterm : ∀ j : F t,
        (pt t q) (Sum.inr j) * (pt t p) (Sum.inr j) =
          (((if j = q.1 then (1 : ℝ) else 0) - 1 / r) *
            ((if j = p.1 then (1 : ℝ) else 0) - 1 / r)) / (2 * (2 ^ (t + 1) : ℝ)) := by
      intro j
      change (((if j = q.1 then (1 : ℝ) else 0) - 1 / r) /
            (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ))) *
          (((if j = p.1 then (1 : ℝ) else 0) - 1 / r) /
            (Real.sqrt 2 * Real.sqrt (2 ^ (t + 1) : ℝ))) = _
      rw [div_mul_div_comm, hden]
    simp_rw [hterm]
    rw [← Finset.sum_div]
    congr 1
    have hexp : ∀ j : F t,
        ((if j = q.1 then (1 : ℝ) else 0) - 1 / r) *
          ((if j = p.1 then (1 : ℝ) else 0) - 1 / r) =
        (if j = q.1 then (1 : ℝ) else 0) * (if j = p.1 then (1 : ℝ) else 0) -
          (1 / r) * (if j = q.1 then (1 : ℝ) else 0) -
          (1 / r) * (if j = p.1 then (1 : ℝ) else 0) + (1 / r) ^ 2 := fun j => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ j : F t, (if j = q.1 then (1 : ℝ) else 0) * (if j = p.1 then (1 : ℝ) else 0) =
          if p.1 = q.1 then 1 else 0 := by
      have hite : ∀ j : F t,
          (if j = q.1 then (1 : ℝ) else 0) * (if j = p.1 then (1 : ℝ) else 0) =
            if j = q.1 then (if p.1 = q.1 then 1 else 0) else 0 := by
        intro j
        by_cases h1 : j = q.1 <;> by_cases h2 : j = p.1 <;> simp_all [eq_comm]
      simp_rw [hite]
      simp
    have h2 : ∑ j : F t, (1 / r) * (if j = q.1 then (1 : ℝ) else 0) = 1 / r := by
      rw [← Finset.mul_sum]
      simp
    have h3 : ∑ j : F t, (1 / r) * (if j = p.1 then (1 : ℝ) else 0) = 1 / r := by
      rw [← Finset.mul_sum]
      simp
    have h4 : ∑ _j : F t, (1 / r) ^ 2 = 1 / r := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_F]
      have hcast : ((2 ^ (2 * t + 1) : ℕ) : ℝ) = r := by dsimp [r]; norm_cast
      rw [hcast]
      field_simp
    rw [h1, h2, h3, h4]
    ring
  rw [hleft, hright]

private lemma norm_sq_pt (t : ℕ) (p : F t × V t) :
    ‖pt t p‖ ^ 2 =
      (1 : ℝ) / 2 + (1 - 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_pt_decomp, mubVec_same_eq]
  simp only [↓reduceIte]
  have hne : (2 ^ (2 * t + 2) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma inner_pt_cases (t : ℕ) {p q : F t × V t} (hpq : p ≠ q) :
    inner ℝ (pt t p) (pt t q) =
        (1 - 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ)) ∨
      inner ℝ (pt t p) (pt t q) =
        -(1 + 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ)) := by
  rw [inner_pt_decomp]
  by_cases hu : p.1 = q.1
  · left
    have hab : p.2 ≠ q.2 := fun h => hpq (Prod.ext hu h)
    rw [hu, mubVec_same_ne q.1 hab]
    simp
  · have hmul : (2 ^ (2 * t + 2) : ℝ) = (2 ^ (t + 1) : ℝ) * (2 ^ (t + 1) : ℝ) := by
      rw [← pow_add]; congr 1; omega
    have hne : (2 ^ (t + 1) : ℝ) ≠ 0 := by positivity
    simp only [hu, ↓reduceIte, zero_sub]
    rcases mubVec_diff_eq hu p.2 q.2 with hpos | hneg
    · left
      rw [hpos, hmul]
      field_simp
      ring
    · right
      rw [hneg, hmul]
      field_simp
      ring

private lemma dist_pt_cases (t : ℕ) {p q : F t × V t} (hpq : p ≠ q) :
    dist (pt t p) (pt t q) = 1 ∨
      (dist (pt t p) (pt t q) > 1 ∧
        inner ℝ (pt t p) (pt t q) =
          -(1 + 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ))) := by
  have hdist_sq : dist (pt t p) (pt t q) ^ 2 =
      ‖pt t p‖ ^ 2 - 2 * inner ℝ (pt t p) (pt t q) + ‖pt t q‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  rcases inner_pt_cases t hpq with h1 | h2
  · left
    have hsq1 : dist (pt t p) (pt t q) ^ 2 = 1 := by
      rw [hdist_sq, norm_sq_pt, norm_sq_pt, h1]
      ring
    nlinarith [dist_nonneg (x := pt t p) (y := pt t q)]
  · right
    refine ⟨?_, h2⟩
    have hsq2 : dist (pt t p) (pt t q) ^ 2 = 1 + 2 / (2 ^ (t + 1) : ℝ) := by
      rw [hdist_sq, norm_sq_pt, norm_sq_pt, h2]
      have hne1 : (2 ^ (t + 1) : ℝ) ≠ 0 := by positivity
      have hne2 : (2 ^ (2 * t + 1) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hpos : (0 : ℝ) < 2 / (2 ^ (t + 1) : ℝ) := by positivity
    nlinarith [dist_nonneg (x := pt t p) (y := pt t q)]

private lemma pt_injective (t : ℕ) : Function.Injective (pt t) := by
  intro p q heq
  by_contra hpq
  have hd : dist (pt t p) (pt t q) = 0 := by rw [heq, _root_.dist_self]
  rcases dist_pt_cases t hpq with h1 | ⟨hgt, _⟩ <;> linarith

private lemma pt_pairwise_ge_one (t : ℕ) :
    (Set.range (pt t)).Pairwise (fun x y => 1 ≤ dist x y) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
  have hpq : p ≠ q := fun h => hne (congrArg (pt t) h)
  rcases dist_pt_cases t hpq with h1 | ⟨hgt, _⟩
  · exact le_of_eq h1.symm
  · exact le_of_lt hgt

/-- Three-line norm-squared-of-sum bound on any independent set `Y ⊆ range (pt t)`. -/
private lemma indep_card_le (t : ℕ) (Y : Finset (EuclideanSpace ℝ (Idx t)))
    (hY_sub : ∀ x ∈ Y, x ∈ Set.range (pt t))
    (hY_gt : (Y : Set (EuclideanSpace ℝ (Idx t))).Pairwise (fun x y => 1 < dist x y)) :
    Y.card ≤ 2 ^ (t + 1) + 2 := by
  by_cases hY0 : Y.card = 0
  · rw [hY0]
    exact Nat.zero_le _
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
  set a : ℝ := (1 : ℝ) / 2 + (1 - 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ))
  set b : ℝ := (1 + 1 / (2 ^ (2 * t + 1) : ℝ)) / (2 * (2 ^ (t + 1) : ℝ))
  have hdiag : ∀ x ∈ Y, inner ℝ x x = a := by
    intro x hx
    rcases hY_sub x hx with ⟨p, rfl⟩
    rw [real_inner_self_eq_norm_sq, norm_sq_pt]
  have hoff : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → inner ℝ x y = -b := by
    intro x hx y hy hxy
    rcases hY_sub x hx with ⟨p, rfl⟩
    rcases hY_sub y hy with ⟨q, rfl⟩
    have hpq : p ≠ q := fun h => hxy (congrArg (pt t) h)
    have hgt : 1 < dist (pt t p) (pt t q) := hY_gt hx hy hxy
    rcases dist_pt_cases t hpq with h1 | ⟨_, hinner⟩
    · linarith
    · rw [hinner]
      dsimp only [b]
      ring
  have hnonneg : (0 : ℝ) ≤ ‖∑ x ∈ Y, x‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnonneg
  have hsum :
      ∑ x ∈ Y, inner ℝ x (∑ y ∈ Y, y) =
        (Y.card : ℝ) * a - (Y.card : ℝ) * ((Y.card : ℝ) - 1) * b := by
    have hinner_x : ∀ x ∈ Y, inner ℝ x (∑ y ∈ Y, y) = a - ((Y.card : ℝ) - 1) * b := by
      intro x hx
      rw [inner_sum, ← Finset.add_sum_erase Y _ hx, hdiag x hx]
      have herase : ∑ y ∈ Y.erase x, inner ℝ x y = -(((Y.card : ℝ) - 1) * b) := by
        have hcongr : ∑ y ∈ Y.erase x, inner ℝ x y = ∑ _y ∈ Y.erase x, (-b) :=
          Finset.sum_congr rfl fun y hy =>
            hoff x hx y (Finset.mem_of_mem_erase hy) (Ne.symm (Finset.ne_of_mem_erase hy))
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
        have hcard : ((Y.card - 1 : ℕ) : ℝ) = (Y.card : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hY0), Nat.cast_one]
        rw [hcard]
        ring
      rw [herase]
      ring
    rw [Finset.sum_congr rfl hinner_x, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum] at hnonneg
  have hdiv : ((Y.card : ℝ) - 1) * b ≤ a := by nlinarith
  -- Multiply by 2 * r * 2^(t+1) > 0:
  set r : ℝ := (2 ^ (2 * t + 1) : ℝ)
  set s : ℝ := (2 ^ (t + 1) : ℝ)
  have hr_pos : 0 < r := by positivity
  have hs_pos : 0 < s := by positivity
  have hmul : ((Y.card : ℝ) - 1) * (r + 1) ≤ r * s + r - 1 := by
    have hb_eq : b = (r + 1) / (2 * r * s) := by
      dsimp only [b, r, s]; field_simp
    have ha_eq : a = (r * s + r - 1) / (2 * r * s) := by
      dsimp only [a, r, s]; field_simp; ring
    rw [hb_eq, ha_eq, ← mul_div_assoc] at hdiv
    have hden_pos : 0 < 2 * r * s := by positivity
    exact (div_le_div_iff_of_pos_right hden_pos).mp hdiv
  have hlt : (Y.card : ℝ) < s + 2 := by
    nlinarith
  have hcast : (Y.card : ℝ) < ((2 ^ (t + 1) + 2 : ℕ) : ℝ) := by
    simpa [s] using hlt
  exact le_of_lt (Nat.cast_lt.mp hcast)

/-- Transport the configuration to `EuclideanSpace ℝ (Fin (3 * 2^(2*t + 1)))` and bound `gDim`. -/
private lemma gDim_bound (t : ℕ) :
    gDim (3 * 2 ^ (2 * t + 1)) (2 ^ (4 * t + 3)) ≤ 2 ^ (t + 1) + 2 := by
  set d := 3 * 2 ^ (2 * t + 1)
  set n := 2 ^ (4 * t + 3)
  let eIdx : Idx t ≃ Fin d :=
    (Fintype.equivFin (Idx t)).trans (finCongr (card_Idx t))
  let iso : EuclideanSpace ℝ (Idx t) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx
  let X : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image (fun p : F t × V t => iso (pt t p))
  have hX_card : X.card = n := by
    rw [show X = Finset.univ.image (iso ∘ pt t) from rfl,
      Finset.card_image_of_injective _ (iso.injective.comp (pt_injective t))]
    rw [Finset.card_univ, Fintype.card_prod, card_F, card_V]
    dsimp only [n]
    rw [← pow_add]
    congr 1
    omega
  have hX_pw : (X : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, X] at hx hy
    rcases hx with ⟨p, rfl⟩
    rcases hy with ⟨q, rfl⟩
    rw [iso.isometry.dist_eq]
    have hne : pt t p ≠ pt t q := fun h => hxy (congrArg iso h)
    exact pt_pairwise_ge_one t ⟨p, rfl⟩ ⟨q, rfl⟩ hne
  refine csSup_le ⟨0, fun _ _ _ => ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩⟩ ?_
  intro m hm
  rcases hm X hX_card hX_pw with ⟨Y, hYX, hmY, hY_gt⟩
  let Y' : Finset (EuclideanSpace ℝ (Idx t)) := Y.image iso.symm
  have hY'_card : Y'.card = Y.card := Finset.card_image_of_injective _ iso.symm.injective
  have hY'_sub : ∀ x ∈ Y', x ∈ Set.range (pt t) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyX := hYX hy
    rcases Finset.mem_image.mp hyX with ⟨p, _, rfl⟩
    exact ⟨p, by simp⟩
  have hY'_gt : (Y' : Set (EuclideanSpace ℝ (Idx t))).Pairwise (fun x y => 1 < dist x y) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Y'] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [iso.symm.isometry.dist_eq]
    exact hY_gt hx₀ hy₀ (fun h => hxy (congrArg iso.symm h))
  calc m ≤ Y.card := hmY
    _ = Y'.card := hY'_card.symm
    _ ≤ 2 ^ (t + 1) + 2 := indep_card_le t Y' hY'_sub hY'_gt

end

end HigherDimDisproof

/--
Pollack [Po85] also reports a letter from Erdős which poses the more general problem of, given
$n$ points in $\mathbb{R}^d$ with minimum distance $1$, let $g_d(n)$ be maximal such that there
always exist at least $g_d(n)$ many points which have minimum distance $>1$. Is it true that
$g_d(n) \gg n/d$ in general?

We read this with a constant independent of $d$ and $n$.
-/
@[category research solved, question, AMS 52]
theorem erdos_1066.variants.higher_dim :
    ¬ ∃ c > (0 : ℝ), ∀ d n : ℕ, 1 ≤ d → c * n / d ≤ (gDim d n : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (9 / c)
  have hd_pos : 1 ≤ 3 * 2 ^ (2 * t + 1) := by
    have : 0 < 3 * 2 ^ (2 * t + 1) := by positivity
    omega
  have h1 := hbound (3 * 2 ^ (2 * t + 1)) (2 ^ (4 * t + 3)) hd_pos
  have h2 : (gDim (3 * 2 ^ (2 * t + 1)) (2 ^ (4 * t + 3)) : ℝ) ≤
      (2 ^ (t + 1) : ℝ) + 2 := by
    exact_mod_cast HigherDimDisproof.gDim_bound t
  have h3 : c * (2 ^ (4 * t + 3) : ℝ) / (3 * 2 ^ (2 * t + 1) : ℝ) ≤ (2 ^ (t + 1) : ℝ) + 2 := by
    have hcast1 : ((2 ^ (4 * t + 3) : ℕ) : ℝ) = (2 ^ (4 * t + 3) : ℝ) := by norm_cast
    have hcast2 : ((3 * 2 ^ (2 * t + 1) : ℕ) : ℝ) = (3 * 2 ^ (2 * t + 1) : ℝ) := by norm_cast
    rw [hcast1, hcast2] at h1
    exact le_trans h1 h2
  have hsimp :
      c * (2 ^ (4 * t + 3) : ℝ) / (3 * 2 ^ (2 * t + 1) : ℝ) =
        c * (2 ^ (t + 1) : ℝ) * (2 ^ (t + 1) : ℝ) / 3 := by
    have hpow : (2 ^ (4 * t + 3) : ℝ) =
        (2 ^ (2 * t + 1) : ℝ) * (2 ^ (t + 1) : ℝ) * (2 ^ (t + 1) : ℝ) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hne : (2 ^ (2 * t + 1) : ℝ) ≠ 0 := by positivity
    rw [hpow]
    field_simp
  rw [hsimp] at h3
  have hs_ge1 : (1 : ℝ) ≤ (2 ^ (t + 1) : ℝ) := by
    have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    exact_mod_cast this
  have h4 : c * (2 ^ (t + 1) : ℝ) ≤ 9 := by
    have hle : (2 ^ (t + 1) : ℝ) + 2 ≤ 3 * (2 ^ (t + 1) : ℝ) := by linarith
    have hs_pos : (0 : ℝ) < (2 ^ (t + 1) : ℝ) := by positivity
    nlinarith
  have hpow_gt : (t : ℝ) < (2 ^ (t + 1) : ℝ) := by
    have hnat : t < 2 ^ (t + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))
    exact_mod_cast hnat
  have hct : 9 < c * (t : ℝ) := by
    have h := (div_lt_iff₀ hc).mp ht
    linarith
  nlinarith

end Erdos1066
