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
public import FormalConjectures.ErdosProblems.«28»

/-!
# Erdős Problem 1145

*References:*
- [erdosproblems.com/28](https://www.erdosproblems.com/28)
- [erdosproblems.com/1145](https://www.erdosproblems.com/1145)
- [HHKK26] Howe, W., Huffman, G., Kohlmeyer, J., and Kruer, L.,
  _Balanced additive complements with bounded representation functions_ (2026).
-/

@[expose] public section

namespace Erdos1145

section
open Set Filter Pointwise Topology AdditiveCombinatorics

/--
Let $A=\{1\leq a_1 < a_2 < \cdots\}$ and $B=\{1\leq b_1 < b_2 < \cdots\}$ be sets of integers with
$a_n/b_n\to 1$.

If $A+B$ contains all sufficiently large positive integers then is it true that
$\limsup 1_A\ast 1_B(n)=\infty$?

Formalization note: There's some discussion in the comments of [erdosproblems.com/28] and
[erdosproblems.com/1145] about whether or not $0$ should be included in $A$ or $B$ and has been
left purposely ambiguous. Problem 1145 was originally written as $A + B = \mathbb{N}$, which
would imply that $0$ would need to exist in $A$ or $B$ to include $1$ in $A + B$. However, it's been
made more general and rewritten as "sufficiently large positive integers". The formalization below
is the version that includes $0$.
-/
def Erdos1145Prop : Prop :=
  ∀ ⦃A B : Set ℕ⦄ (_ : A.Infinite) (_ : B.Infinite),
    Tendsto (fun n ↦ (Nat.nth (· ∈ A) n : ℝ) / (Nat.nth (· ∈ B) n : ℝ)) atTop (𝓝 1) →
    (∀ᶠ n in atTop, n ∈ A + B) →
    limsup (fun n => ↑(((𝟙_A ∗ 𝟙_B) : ℕ → ℕ) n)) atTop = (⊤ : ℕ∞)

end
end Erdos1145

end

section
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
set_option autoImplicit false

namespace Erdos1145.Disproof

open Finset

def residueCount (S : Finset ℕ) (m r : ℕ) : ℕ :=
  (S.filter (fun x => x % m = r)).card

def residueCap (S : Finset ℕ) (m K : ℕ) : Prop :=
  ∀ r, residueCount S m r ≤ K

theorem residueCount_mono {S T : Finset ℕ} (h : S ⊆ T) (m r : ℕ) :
    residueCount S m r ≤ residueCount T m r := by
  exact card_le_card (filter_subset_filter _ h)

theorem residueCap_mono {S T : Finset ℕ} (h : S ⊆ T) {m K : ℕ}
    (hc : residueCap T m K) : residueCap S m K := by
  intro r
  exact (residueCount_mono h m r).trans (hc r)

theorem residueCap_refine (S : Finset ℕ) {m M K : ℕ} (hd : m ∣ M)
    (hc : residueCap S m K) : residueCap S M K := by
  intro r
  apply le_trans _ (hc (r % m))
  apply card_le_card
  intro x hx
  obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxS, ?_⟩
  rw [← hxr, Nat.mod_mod_of_dvd x hd]

theorem balanced_subsets {α β : Type*} [DecidableEq α] [DecidableEq β]
    (SA MA : Finset α) (SB MB : Finset β)
    (hA : MA ⊆ SA) (hB : MB ⊆ SB)
    (hAB : MA.card ≤ SB.card) (hBA : MB.card ≤ SA.card) :
    ∃ A B, MA ⊆ A ∧ A ⊆ SA ∧ MB ⊆ B ∧ B ⊆ SB ∧ A.card = B.card := by
  let n := max MA.card MB.card
  have hnA : n ≤ SA.card := max_le (card_le_card hA) hBA
  have hnB : n ≤ SB.card := max_le hAB (card_le_card hB)
  obtain ⟨A, hMA, hAS, hnA'⟩ := exists_subsuperset_card_eq hA (le_max_left _ _) hnA
  obtain ⟨B, hMB, hBS, hnB'⟩ := exists_subsuperset_card_eq hB (le_max_right _ _) hnB
  exact ⟨A, B, hMA, hAS, hMB, hBS, hnA'.trans hnB'.symm⟩

theorem residueCount_le_parent (S : Finset ℕ) {m M r : ℕ} (h : m ∣ M) :
    residueCount S M r ≤ residueCount S m (r % m) := by
  apply card_le_card
  intro x hx
  obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨hxS, ?_⟩
  rw [← hxr, Nat.mod_mod_of_dvd x h]

theorem child_counts_le_parent (S : Finset ℕ) {m M r s K : ℕ}
    (hm : m ∣ M) (hrs : r ≠ s) (hparent : r % m = s % m)
    (hcap : residueCap S m K) :
    residueCount S M r + residueCount S M s ≤ K := by
  let R := S.filter (fun x => x % M = r)
  let T := S.filter (fun x => x % M = s)
  have hdisj : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    exact hrs ((mem_filter.mp hx).2.symm.trans (mem_filter.mp ht).2)
  have hsub : R ∪ T ⊆ S.filter (fun x => x % m = r % m) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxs, hxr⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hxs, ?_⟩
      rw [← hxr, Nat.mod_mod_of_dvd x hm]
    · obtain ⟨hxs, hxs'⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hxs, ?_⟩
      rw [hparent, ← hxs', Nat.mod_mod_of_dvd x hm]
  calc
    residueCount S M r + residueCount S M s = (R ∪ T).card :=
      (card_union_of_disjoint hdisj).symm
    _ ≤ residueCount S m (r % m) := card_le_card hsub
    _ ≤ K := hcap _

theorem at_most_one_unsafe (S : Finset ℕ) {m M r s : ℕ}
    (hm : m ∣ M) (hparent : r % m = s % m)
    (hcap : residueCap S m 1567)
    (hr : 784 < residueCount S M r)
    (hs : 784 < residueCount S M s) : r = s := by
  by_contra hne
  have hsum := child_counts_le_parent S hm hne hparent hcap
  omega

theorem safe_extension (old new : Finset ℕ) {m M : ℕ}
    (hdiv : m ∣ M) (hcap : residueCap old m 1567)
    (hsafe : ∀ x ∈ new, residueCount old M (x % M) ≤ 784)
    (hnew : residueCap new M 783) : residueCap (old ∪ new) M 1567 := by
  intro r
  by_cases hr : residueCount old M r ≤ 784
  · have hu : residueCount (old ∪ new) M r ≤
        residueCount old M r + residueCount new M r := by
      simpa [residueCount, Finset.filter_union] using
        (Finset.card_union_le (old.filter (fun x => x % M = r))
          (new.filter (fun x => x % M = r)))
    have hn := hnew r
    omega
  · have he : new.filter (fun x => x % M = r) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx heq
      have hs := hsafe x hx
      rw [heq] at hs
      exact hr hs
    calc
      residueCount (old ∪ new) M r = residueCount old M r := by
        simp [residueCount, Finset.filter_union, he]
      _ ≤ residueCount old m (r % m) := residueCount_le_parent old hdiv
      _ ≤ 1567 := hcap _

/- Section Scales -/

def q (k : ℕ) : ℕ := 27 * 3 ^ k

def p : ℕ → ℕ
  | 0 => 32
  | k + 1 => if 3 * q k < 2 * p k then 2 * p k else 4 * p k

@[local simp] theorem p_zero : p 0 = 32 := rfl
@[local simp] theorem q_zero : q 0 = 27 := rfl

theorem q_succ (k : ℕ) : q (k + 1) = 3 * q k := by
  simp only [q, pow_succ]
  ring

theorem q_odd (k : ℕ) : q k % 2 = 1 := by
  simp [q, Nat.mul_mod, Nat.pow_mod]

theorem scale_bounds (k : ℕ) : 0 < q k ∧ q k < p k ∧ p k < 2 * q k := by
  induction k with
  | zero => norm_num [p, q]
  | succ k ih =>
    rw [q_succ]
    simp only [p]
    split_ifs with h
    · constructor
      · omega
      constructor
      · exact h
      · omega
    · have hneq : 3 * q k ≠ 2 * p k := by
        have hodd := q_odd k
        omega
      constructor
      · omega
      constructor <;> omega

theorem p_pos (k : ℕ) : 0 < p k := (scale_bounds k).1.trans (scale_bounds k).2.1

theorem p_step (k : ℕ) : p (k + 1) = 2 * p k ∨ p (k + 1) = 4 * p k := by
  simp only [p]
  split_ifs <;> simp

theorem p_grows (k : ℕ) : 2 * p k ≤ p (k + 1) := by
  rcases p_step k with h | h <;> omega

theorem p_step_upper (k : ℕ) : p (k + 1) ≤ 4 * p k := by
  rcases p_step k with h | h <;> omega

theorem p_mono : Monotone p := by
  apply monotone_nat_of_le_succ
  intro k
  have := p_grows k
  omega

theorem p_ge_32 (k : ℕ) : 32 ≤ p k := p_mono (Nat.zero_le k)

theorem p_le_scaled (i j : ℕ) : 2 ^ j * p i ≤ p (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := p_grows (i + j)
    rw [pow_succ]
    have h' : 2 * (2 ^ j * p i) ≤ 2 * p (i + j) := Nat.mul_le_mul_left 2 ih
    simpa [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'.trans h

theorem p_dvd_step (k : ℕ) : p k ∣ p (k + 1) := by
  rcases p_step k with h | h
  · rw [h]; exact dvd_mul_left _ _
  · rw [h]; exact dvd_mul_left _ _

theorem p_dvd {i j : ℕ} (h : i ≤ j) : p i ∣ p j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hij ih => exact ih.trans (p_dvd_step j)

theorem q_dvd {i j : ℕ} (h : i ≤ j) : q i ∣ q j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hij ih =>
    rw [q_succ]
    exact ih.trans (dvd_mul_left _ _)

theorem p_is_power (k : ℕ) : ∃ e : ℕ, p k = 2 ^ e := by
  induction k with
  | zero => exact ⟨5, rfl⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    rcases p_step k with h | h
    · refine ⟨e + 1, ?_⟩
      rw [h, he, pow_succ, Nat.mul_comm]
    · refine ⟨e + 2, ?_⟩
      rw [h, he, pow_add]
      norm_num [Nat.mul_comm]

theorem q_is_power (k : ℕ) : q k = 3 ^ (k + 3) := by
  simp [q, pow_add, Nat.mul_comm]

theorem p_coprime_q (i j : ℕ) : Nat.Coprime (p i) (q j) := by
  obtain ⟨e, he⟩ := p_is_power i
  rw [he, q_is_power]
  exact (by decide : Nat.Coprime 2 3).pow e (j + 3)

/- Section ScaleSums -/

open Finset

def quotientSum (m : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, m k / m i

theorem quotientSum_step (m : ℕ → ℕ) (k r : ℕ)
    (hpos : 0 < m k) (hstep : m (k+1) = r*m k)
    (hdiv : ∀ i < k, m i ∣ m k) :
    quotientSum m (k+1) = r * quotientSum m k + r := by
  unfold quotientSum
  rw [sum_range_succ, hstep, Nat.mul_div_left _ hpos]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  exact Nat.mul_div_assoc r (hdiv i (mem_range.mp hi))

theorem quotientSum_bound (m : ℕ → ℕ) (hzero : 27 ≤ m 0)
    (hpos : ∀ k, 0 < m k) (hdiv : ∀ i k, i ≤ k → m i ∣ m k)
    (hstep : ∀ k, ∃ r, 2 ≤ r ∧ m (k+1) = r*m k) (k : ℕ) :
    27 * quotientSum m k + 54 ≤ 2 * m k := by
  induction k with
  | zero => simp only [quotientSum, range_zero, sum_empty, mul_zero]; omega
  | succ k ih =>
    obtain ⟨r, hr, h⟩ := hstep k
    rw [quotientSum_step m k r (hpos k) h (fun i hi => hdiv i k hi.le), h]
    have hmul := Nat.mul_le_mul_left r ih
    nlinarith

theorem nine_quotientSum_lt (m : ℕ → ℕ) (hzero : 27 ≤ m 0)
    (hpos : ∀ k, 0 < m k) (hdiv : ∀ i k, i ≤ k → m i ∣ m k)
    (hstep : ∀ k, ∃ r, 2 ≤ r ∧ m (k+1) = r*m k) (k : ℕ) :
    9 * quotientSum m k < m k := by
  have := quotientSum_bound m hzero hpos hdiv hstep k
  omega

theorem p_quotient_bound (k : ℕ) : 9 * quotientSum p k < p k := by
  apply nine_quotientSum_lt p (by decide) p_pos (fun i k h => p_dvd h) _ k
  intro i
  rcases p_step i with h | h
  · exact ⟨2, by decide, h⟩
  · exact ⟨4, by decide, h⟩

theorem q_quotient_bound (k : ℕ) : 9 * quotientSum q k < q k := by
  apply nine_quotientSum_lt q (by decide) (fun k => (scale_bounds k).1)
    (fun i k h => q_dvd h) _ k
  intro i
  exact ⟨3, by decide, q_succ i⟩

/- Section Grid -/

open Finset

def grid (d L m c a : ℕ) : Finset ℕ :=
  (range d).biUnion fun s => (range (L * m)).image fun X => a + c * X + s * m

@[local simp] theorem mem_grid {d L m c a z : ℕ} :
    z ∈ grid d L m c a ↔ ∃ s < d, ∃ X < L * m, a + c * X + s * m = z := by
  simp [grid]

theorem affine_fiber_bound (L m c a r : ℕ) (hm : 0 < m) (hc : Nat.Coprime m c) :
    ((range (L*m)).filter fun x => (a+c*x) % m = r).card ≤ L := by
  let S := (range (L*m)).filter fun x => (a+c*x) % m = r
  have hmap : Set.MapsTo (fun x => x/m) S (range L) := by
    intro x hx
    have hlt := mem_range.mp (mem_filter.mp hx).1
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hm).mpr hlt
  have hinj : (S : Set ℕ).InjOn (fun x => x/m) := by
    intro x hx y hy hxy
    change x/m = y/m at hxy
    have heq : (a+c*x) % m = (a+c*y) % m :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hcon : Nat.ModEq m x y :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a heq)
    calc
      x = x % m + m * (x/m) := (Nat.mod_add_div x m).symm
      _ = y % m + m * (y/m) := by rw [hcon, hxy]
      _ = y := Nat.mod_add_div y m
  simpa using card_le_card_of_injOn (fun x => x/m) hmap hinj

theorem grid_cap (d L m c a : ℕ) (hm : 0 < m) (hc : Nat.Coprime m c) :
    residueCap (grid d L m c a) m (d * L) := by
  intro r
  let S (s : ℕ) := ((range (L*m)).image fun X => a+c*X+s*m).filter
    (fun x => x % m = r)
  have hfilter : (grid d L m c a).filter (fun x => x % m = r) =
      (range d).biUnion S := by
    ext x
    simp only [mem_filter, mem_grid, mem_biUnion, mem_range, S, mem_image]
    aesop
  have hS : ∀ s ∈ range d, (S s).card ≤ L := by
    intro s hs
    have himage : S s =
        (((range (L*m)).filter fun X => (a+c*X) % m = r).image
          fun X => a+c*X+s*m) := by
      ext x
      simp only [S, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨X, hX, rfl⟩, hr⟩
        refine ⟨X, ⟨hX, ?_⟩, rfl⟩
        simpa [Nat.add_mod, Nat.mul_mod] using hr
      · rintro ⟨X, ⟨hX, hr⟩, rfl⟩
        refine ⟨⟨X, hX, rfl⟩, ?_⟩
        simpa [Nat.add_mod, Nat.mul_mod] using hr
    rw [himage]
    exact (card_image_le).trans (affine_fiber_bound L m c a r hm hc)
  calc
    residueCount (grid d L m c a) m r = ((range d).biUnion S).card := by
      rw [residueCount, hfilter]
    _ ≤ ∑ s ∈ range d, (S s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ range d, L := sum_le_sum hS
    _ = d * L := by simp

theorem grid_residue (d L m c a z : ℕ) (hz : z ∈ grid d L m c a) :
    ∃ s < d, z % c = (a+s*m) % c := by
  obtain ⟨s, hs, X, hX, rfl⟩ := mem_grid.mp hz
  exact ⟨s, hs, by simp [Nat.add_mod, Nat.mul_mod]⟩

/- Section Anchors -/

open Finset

theorem residue_interval_bound (N m a r : ℕ) (hm : 0 < m) (hdiv : m ∣ N) :
    ((range N).filter fun x => (a+x) % m = r).card ≤ N/m := by
  have hmul : N/m*m = N := Nat.div_mul_cancel hdiv
  have h := affine_fiber_bound (N/m) m 1 a r hm (by simp)
  simpa [hmul] using h

theorem exists_anchor (m : ℕ → ℕ) (k base : ℕ)
    (offset : ℕ → ℕ) (target : ℕ → ℕ → ℕ)
    (hpos : ∀ i, 0 < m i) (hdiv : ∀ i < k, m i ∣ m k)
    (hbound : 9 * quotientSum m k < m k) :
    ∃ a < m k, ∀ i < k, ∀ s < 3, ∀ t < 3,
      (base+a+offset s) % m i ≠ target i t % m i := by
  classical
  let bad (i s t : ℕ) := (range (m k)).filter fun a =>
    (base+a+offset s) % m i = target i t % m i
  let B := (range k).biUnion fun i => (range 3).biUnion fun s =>
    (range 3).biUnion fun t => bad i s t
  have hbad : ∀ i ∈ range k, ∀ s ∈ range 3, ∀ t ∈ range 3,
      (bad i s t).card ≤ m k / m i := by
    intro i hi s hs t ht
    have h := residue_interval_bound (m k) (m i) (base+offset s)
      (target i t % m i) (hpos i) (hdiv i (mem_range.mp hi))
    simpa [bad, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hB : B.card ≤ 9 * quotientSum m k := by
    calc
      B.card ≤ ∑ i ∈ range k,
        ((range 3).biUnion fun s => (range 3).biUnion fun t => bad i s t).card :=
          card_biUnion_le
      _ ≤ ∑ i ∈ range k, 9 * (m k / m i) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ s ∈ range 3, ((range 3).biUnion fun t => bad i s t).card :=
            card_biUnion_le
          _ ≤ ∑ s ∈ range 3, ∑ t ∈ range 3, (bad i s t).card := by
            apply sum_le_sum
            intro s hs
            exact card_biUnion_le
          _ ≤ ∑ _s ∈ range 3, ∑ _t ∈ range 3, m k / m i := by
            apply sum_le_sum
            intro s hs
            exact sum_le_sum fun t ht => hbad i hi s hs t ht
          _ = 9 * (m k / m i) := by simp; omega
      _ = 9 * quotientSum m k := by simp [quotientSum, Finset.mul_sum]
  have hcard : B.card < (range (m k)).card := by simpa using hB.trans_lt hbound
  obtain ⟨a, ha, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, mem_range.mp ha, ?_⟩
  intro i hi s hs t ht heq
  apply hnot
  exact mem_biUnion.mpr ⟨i, mem_range.mpr hi,
    mem_biUnion.mpr ⟨s, mem_range.mpr hs,
      mem_biUnion.mpr ⟨t, mem_range.mpr ht, mem_filter.mpr ⟨ha, heq⟩⟩⟩⟩

/- Section Selection -/

open Finset

theorem grid_injective {m c a d X Y s t : ℕ}
    (_hm : 0 < m) (hc : 0 < c) (hcop : Nat.Coprime c m)
    (hd : d ≤ c) (hs : s < d) (ht : t < d)
    (heq : a+c*X+s*m = a+c*Y+t*m) : X = Y ∧ s = t := by
  have hcon : Nat.ModEq c (s*m) (t*m) := by
    apply Nat.ModEq.add_left_cancel' a
    change (a+s*m) % c = (a+t*m) % c
    simpa [Nat.add_mod, Nat.mul_mod] using congrArg (fun z => z % c) heq
  have hst : s = t :=
    (Nat.ModEq.cancel_left_of_coprime hcop
      (by simpa [Nat.mul_comm] using hcon)).eq_of_lt_of_lt
      (hs.trans_le hd) (ht.trans_le hd)
  constructor
  · nlinarith
  · exact hst

def groupY (p q x : ℕ) : Finset ℕ :=
  (range p).filter fun y => q*y/p = x

theorem groupY_bounds {p q x y : ℕ} (hp : 0 < p) (hy : y ∈ groupY p q x) :
    y < p ∧ p*x ≤ q*y ∧ q*y < p*(x+1) := by
  obtain ⟨hy, heq⟩ := mem_filter.mp hy
  have hr := Nat.mod_lt (q*y) hp
  have he := Nat.mod_add_div (q*y) p
  rw [heq] at he
  exact ⟨mem_range.mp hy, by omega, by nlinarith⟩

theorem groupY_nonempty {p q x : ℕ} (hq : 0 < q) (hqp : q < p) (hx : x < q) :
    (groupY p q x).Nonempty := by
  let y := (p*x+q-1)/q
  have hp : 0 < p := hq.trans hqp
  have he := Nat.mod_add_div (p*x+q-1) q
  have hr := Nat.mod_lt (p*x+q-1) hq
  have hsub : p*x+q-1+1 = p*x+q := by omega
  have hlo : p*x ≤ q*y := by dsimp [y]; nlinarith
  have hhi : q*y < p*x+q := by dsimp [y]; omega
  have hprod : p*x+p ≤ p*q := Nat.mul_le_mul_left p hx
  have hyp : y < p := by nlinarith
  refine ⟨y, mem_filter.mpr ⟨mem_range.mpr hyp, ?_⟩⟩
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    nlinarith
  · apply (Nat.le_div_iff_mul_le hp).mpr
    nlinarith

theorem groupY_card_le {p q x : ℕ} (hq : 0 < q) (hqp : q < p)
    (hpq : p < 2*q) (hx : x < q) : (groupY p q x).card ≤ 2 := by
  classical
  obtain ⟨y₀, hy₀⟩ := groupY_nonempty hq hqp hx
  let z := (groupY p q x).min' ⟨y₀, hy₀⟩
  have hz : z ∈ groupY p q x := min'_mem _ _
  have hzB := groupY_bounds (hq.trans hqp) hz
  have hsub : groupY p q x ⊆ {z,z+1} := by
    intro y hy
    have hzy : z ≤ y := min'_le _ _ hy
    have hyB := groupY_bounds (hq.trans hqp) hy
    have hyz : y < z+2 := by
      by_contra hh
      have hmul := Nat.mul_le_mul_left q (show z+2 ≤ y by omega)
      nlinarith
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans (card_le_two)

theorem shifted_residue_injective {m d base s t : ℕ} (hm : 0 < m)
    (hs : s < d) (ht : t < d)
    (heq : (base+s*m) % (d*m) = (base+t*m) % (d*m)) : s = t := by
  have hcon : Nat.ModEq (d*m) (s*m) (t*m) :=
    Nat.ModEq.add_left_cancel' base heq
  have hsm : s*m < d*m := Nat.mul_lt_mul_of_pos_right hs hm
  have htm : t*m < d*m := Nat.mul_lt_mul_of_pos_right ht hm
  have he := hcon.eq_of_lt_of_lt hsm htm
  nlinarith

theorem safe_shift_card (old : Finset ℕ) {m d len base : ℕ}
    (hm : 0 < m) (hlen : len ≤ d) (hcap : residueCap old m 1567) :
    len ≤ ((range len).filter
      (fun s => residueCount old (d*m) ((base+s*m) % (d*m)) ≤ 784)).card + 1 := by
  classical
  let bad := (range len).filter
    (fun s => ¬ residueCount old (d*m) ((base+s*m) % (d*m)) ≤ 784)
  have hb : bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs, hsbad⟩ := mem_filter.mp hs
    obtain ⟨ht, htbad⟩ := mem_filter.mp ht
    have hr := at_most_one_unsafe old (dvd_mul_left m d)
      (r := (base+s*m) % (d*m)) (s := (base+t*m) % (d*m))
      (by simp [Nat.mod_mod_of_dvd, Nat.add_mod, Nat.mul_mod])
      hcap (by omega) (by omega)
    exact shifted_residue_injective hm ((mem_range.mp hs).trans_le hlen)
      ((mem_range.mp ht).trans_le hlen) hr
  have hsum := card_filter_add_card_filter_not (s := range len)
    (p := fun s => residueCount old (d*m) ((base+s*m) % (d*m)) ≤ 784)
  simp only [card_range] at hsum
  change ((range len).filter _).card + bad.card = len at hsum
  omega

theorem exists_safe_shift (old : Finset ℕ) {m d base : ℕ}
    (hm : 0 < m) (hd : 2 ≤ d) (hcap : residueCap old m 1567) :
    ∃ s < 2, residueCount old (d*m) ((base+s*m) % (d*m)) ≤ 784 := by
  have h := safe_shift_card old hm hd (base := base) hcap
  have hn : ((range 2).filter
      (fun s => residueCount old (d*m) ((base+s*m) % (d*m)) ≤ 784)).Nonempty :=
    card_pos.mp (by omega)
  obtain ⟨s, hs⟩ := hn
  exact ⟨s, mem_range.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩

/- Section Blocks -/

open Finset

def aVal (U p q x t s : ℕ) : ℕ := U+p*(x+q*t)+s*q
def bVal (V p q y t u : ℕ) : ℕ := V+q*(y+p*t)+u*p

theorem aVal_zero (U p q x t : ℕ) : aVal U p q x t 0 = U+p*x+q*(p*t) := by
  unfold aVal
  ring

theorem bVal_zero (V p q y t : ℕ) : bVal V p q y t 0 = V+q*y+p*(q*t) := by
  unfold bVal
  ring

def goodA (old : Finset ℕ) (k z : ℕ) : Prop :=
  residueCount old (q (k+1)) (z % q (k+1)) ≤ 784
def goodB (old : Finset ℕ) (k z : ℕ) : Prop :=
  residueCount old (p (k+1)) (z % p (k+1)) ≤ 784

def aStock (U p q x t : ℕ) : Finset ℕ := (range 3).image (aVal U p q x t)
def bStock (V p q x t : ℕ) : Finset ℕ :=
  (groupY p q x).biUnion fun y => (range 2).image (bVal V p q y t)
local instance (old : Finset ℕ) (k z : ℕ) : Decidable (goodA old k z) := inferInstanceAs
  (Decidable (residueCount old (q (k+1)) (z % q (k+1)) ≤ 784))
local instance (old : Finset ℕ) (k z : ℕ) : Decidable (goodB old k z) := inferInstanceAs
  (Decidable (residueCount old (p (k+1)) (z % p (k+1)) ≤ 784))

def aMandatory (old : Finset ℕ) (k U x t : ℕ) : Finset ℕ :=
  ({aVal U (p k) (q k) x t 0} : Finset ℕ).filter (goodA old k)
def bMandatory (old : Finset ℕ) (k V x t : ℕ) : Finset ℕ :=
  ((groupY (p k) (q k) x).image fun y => bVal V (p k) (q k) y t 0).filter
    (goodB old k)

theorem aStock_safe_card (old : Finset ℕ) (k U x t : ℕ)
    (hcap : residueCap old (q k) 1567) :
    2 ≤ ((aStock U (p k) (q k) x t).filter (goodA old k)).card := by
  classical
  let S := (range 3).filter fun s => goodA old k (aVal U (p k) (q k) x t s)
  have hs : 3 ≤ S.card+1 := by
    simpa [S, goodA, aVal, q_succ] using
      safe_shift_card old (m := q k) (d := 3) (len := 3)
        (base := U+p k*(x+q k*t)) (scale_bounds k).1 (le_refl _) hcap
  have he : (aStock U (p k) (q k) x t).filter (goodA old k) =
      S.image (aVal U (p k) (q k) x t) := by
    ext z
    simp only [aStock, S, mem_filter, mem_image]
    aesop
  rw [he, card_image_iff.mpr]
  · omega
  · intro s _ u _ heq
    dsimp [aVal] at heq
    have hq := (scale_bounds k).1
    nlinarith

theorem safe_b_shift (old : Finset ℕ) (k V y t : ℕ)
    (hcap : residueCap old (p k) 1567) :
    ∃ u < 2, goodB old k (bVal V (p k) (q k) y t u) := by
  rcases p_step k with h | h
  · simpa [goodB, bVal, h] using exists_safe_shift old
      (m := p k) (d := 2) (base := V+q k*(y+p k*t)) (p_pos k) (le_refl _) hcap
  · simpa [goodB, bVal, h] using exists_safe_shift old
      (m := p k) (d := 4) (base := V+q k*(y+p k*t)) (p_pos k) (by decide) hcap

theorem bStock_safe_card (old : Finset ℕ) (k V x t : ℕ)
    (hcap : residueCap old (p k) 1567) :
    (groupY (p k) (q k) x).card ≤
      ((bStock V (p k) (q k) x t).filter (goodB old k)).card := by
  classical
  choose u hu hgood using fun y => safe_b_shift old k V y t hcap
  apply card_le_card_of_injOn (fun y => bVal V (p k) (q k) y t (u y))
  · intro y hy
    exact mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨y, hy, mem_image.mpr ⟨u y, mem_range.mpr (hu y), rfl⟩⟩, hgood y⟩
  · intro y hy z hz heq
    have hq : 2 ≤ q k := by
      rw [q_is_power]
      have hh : 3 ≤ 3^(k+3) := by
        exact Nat.le_self_pow (by omega : k+3 ≠ 0) 3
      omega
    have hg := grid_injective (m := p k) (c := q k) (a := V) (d := 2)
      (X := y+p k*t) (Y := z+p k*t) (s := u y) (t := u z)
      (p_pos k) (scale_bounds k).1 (p_coprime_q k k).symm hq (hu y) (hu z) heq
    omega

structure GroupChoice (oldA oldB : Finset ℕ) (k U V x t : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  containsA : aMandatory oldA k U x t ⊆ A
  containsB : bMandatory oldB k V x t ⊆ B
  stockA : A ⊆ (aStock U (p k) (q k) x t).filter (goodA oldA k)
  stockB : B ⊆ (bStock V (p k) (q k) x t).filter (goodB oldB k)
  equalCard : A.card = B.card

theorem groupChoice_exists (oldA oldB : Finset ℕ) (k U V x t : ℕ)
    (hx : x < q k) (ha : residueCap oldA (q k) 1567)
    (hb : residueCap oldB (p k) 1567) :
    Nonempty (GroupChoice oldA oldB k U V x t) := by
  classical
  let SA := (aStock U (p k) (q k) x t).filter (goodA oldA k)
  let SB := (bStock V (p k) (q k) x t).filter (goodB oldB k)
  have hA : aMandatory oldA k U x t ⊆ SA := by
    intro z hz
    obtain ⟨hz, hg⟩ := mem_filter.mp hz
    have he : z = aVal U (p k) (q k) x t 0 := mem_singleton.mp hz
    subst z
    exact mem_filter.mpr ⟨mem_image.mpr ⟨0, by simp, rfl⟩, hg⟩
  have hB : bMandatory oldB k V x t ⊆ SB := by
    intro z hz
    obtain ⟨hz, hg⟩ := mem_filter.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨y, hy, mem_image.mpr ⟨0, by simp, rfl⟩⟩, hg⟩
  have hAsmall : (aMandatory oldA k U x t).card ≤ 1 :=
    (card_filter_le _ _).trans (by simp)
  have hBsmall : (bMandatory oldB k V x t).card ≤ (groupY (p k) (q k) x).card :=
    (card_filter_le _ _).trans card_image_le
  have hYpos : 1 ≤ (groupY (p k) (q k) x).card :=
    card_pos.mpr (groupY_nonempty (scale_bounds k).1 (scale_bounds k).2.1 hx)
  have hYtwo := groupY_card_le (scale_bounds k).1 (scale_bounds k).2.1
    (scale_bounds k).2.2 hx
  have hSA := aStock_safe_card oldA k U x t ha
  have hSB := bStock_safe_card oldB k V x t hb
  obtain ⟨A, B, hMA, hAS, hMB, hBS, heq⟩ := balanced_subsets SA
    (aMandatory oldA k U x t) SB (bMandatory oldB k V x t) hA hB
    (by dsimp [SB]; omega) (by dsimp [SA]; omega)
  exact ⟨⟨A, B, hMA, hMB, hAS, hBS, heq⟩⟩

/- Section Phases -/

open Finset

theorem unsafe_progression (old : Finset ℕ) {m M d c base i j : ℕ}
    (hm : 0 < m) (hmM : m ∣ M) (hdM : d*m ∣ M)
    (hcop : Nat.Coprime d c) (hcap : residueCap old m 1567)
    (hi : 784 < residueCount old M ((base+m*(c*i)) % M))
    (hj : 784 < residueCount old M ((base+m*(c*j)) % M)) :
    Nat.ModEq d i j := by
  have he : Nat.ModEq M (base+m*(c*i)) (base+m*(c*j)) :=
    at_most_one_unsafe old hmM
      (by rw [Nat.mod_mod_of_dvd _ hmM, Nat.mod_mod_of_dvd _ hmM]
          simp [Nat.add_mod]) hcap hi hj
  have he' : Nat.ModEq (d*m) (base+m*(c*i)) (base+m*(c*j)) := he.of_dvd hdM
  have hmul := Nat.ModEq.add_left_cancel' base he'
  have hmul' : Nat.ModEq (m*d) (m*(c*i)) (m*(c*j)) := by
    simpa [Nat.mul_comm] using hmul
  exact Nat.ModEq.cancel_left_of_coprime hcop
    (hmul'.mul_left_cancel' (Nat.ne_of_gt hm))

theorem monochrome_card (S : Finset ℕ) {d L : ℕ} (hd : 0 < d)
    (hsub : S ⊆ range (L*d))
    (hmono : ∀ i ∈ S, ∀ j ∈ S, i % d = j % d) : S.card ≤ L := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨j, hj⟩ := he
    calc
      S.card ≤ ((range (L*d)).filter (fun i => i%d = j%d)).card := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨hsub hi, hmono i hi j hj⟩
      _ ≤ L := by
        simpa using affine_fiber_bound L d 1 0 (j%d) hd (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem thirteen_safe_phases (oldA oldB : Finset ℕ) (k U V x y R lo : ℕ)
    (ha : residueCap oldA (q k) 1567) (hb : residueCap oldB (p k) 1567)
    (hlo : lo+12 ≤ R) :
    ∃ i < 13,
      goodA oldA k (aVal U (p k) (q k) x (lo+i) 0) ∧
      goodB oldB k (bVal V (p k) (q k) y (R-(lo+i)) 0) := by
  classical
  let A := (range 13).filter fun i =>
    ¬ goodA oldA k (aVal U (p k) (q k) x (lo+i) 0)
  let B := (range 13).filter fun i =>
    ¬ goodB oldB k (bVal V (p k) (q k) y (R-(lo+i)) 0)
  have hcopA : Nat.Coprime 3 (p k) := by
    have h := p_coprime_q k 0
    have h3 : 3 ∣ q 0 := by norm_num [q]
    exact (h.of_dvd_right h3).symm
  have hcopB : Nat.Coprime 2 (q k) := by
    have h := p_coprime_q 0 k
    have h2 : 2 ∣ p 0 := by norm_num [p]
    exact h.of_dvd_left h2
  have h2div : 2*p k ∣ p (k+1) := by
    rcases p_step k with hp | hp
    · rw [hp]
    · rw [hp]; exact ⟨2, by ring⟩
  have hAc : A.card ≤ 5 := by
    apply monochrome_card A (d := 3) (by decide)
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    · intro i hi j hj
      have hi' : 784 < residueCount oldA (q (k+1))
          ((U+p k*x+q k*(p k*(lo+i))) % q (k+1)) := by
        simpa only [goodA, aVal_zero] using Nat.lt_of_not_ge (mem_filter.mp hi).2
      have hj' : 784 < residueCount oldA (q (k+1))
          ((U+p k*x+q k*(p k*(lo+j))) % q (k+1)) := by
        simpa only [goodA, aVal_zero] using Nat.lt_of_not_ge (mem_filter.mp hj).2
      have hc := unsafe_progression oldA (scale_bounds k).1
        (q_dvd (Nat.le_succ k)) (by rw [q_succ]) hcopA ha hi' hj'
      exact Nat.ModEq.add_left_cancel' lo hc
  have hBc : B.card ≤ 7 := by
    apply monochrome_card B (d := 2) (by decide)
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    · intro i hi j hj
      have hi' : 784 < residueCount oldB (p (k+1))
          ((V+q k*y+p k*(q k*(R-(lo+i)))) % p (k+1)) := by
        simpa only [goodB, bVal_zero] using Nat.lt_of_not_ge (mem_filter.mp hi).2
      have hj' : 784 < residueCount oldB (p (k+1))
          ((V+q k*y+p k*(q k*(R-(lo+j)))) % p (k+1)) := by
        simpa only [goodB, bVal_zero] using Nat.lt_of_not_ge (mem_filter.mp hj).2
      have hc := unsafe_progression oldB (p_pos k)
        (p_dvd (Nat.le_succ k)) h2div hcopB hb hi' hj'
      have hil : lo+i ≤ R := by
        have hh := mem_range.mp (mem_filter.mp hi).1
        omega
      have hjl : lo+j ≤ R := by
        have hh := mem_range.mp (mem_filter.mp hj).1
        omega
      have heSum : Nat.ModEq 2 ((R-(lo+i))+(lo+i)) ((R-(lo+j))+(lo+j)) := by
        rw [Nat.sub_add_cancel hil, Nat.sub_add_cancel hjl]
      exact Nat.ModEq.add_left_cancel' lo (hc.add_left_cancel heSum)
  have hsmall : (A ∪ B).card < (range 13).card := by
    have hh := card_union_le A B
    simp only [card_range]
    omega
  obtain ⟨i, hi, hab⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨i, mem_range.mp hi, ?_, ?_⟩
  · by_contra hh
    exact hab (mem_union_left B (mem_filter.mpr ⟨hi, hh⟩))
  · by_contra hh
    exact hab (mem_union_right A (mem_filter.mpr ⟨hi, hh⟩))

/- Section Coverage -/
set_option maxHeartbeats 40000

theorem mul_residue_surjective {m c : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m c)
    (r : ℕ) : ∃ x < m, (c*x) % m = r % m := by
  let f : Fin m → Fin m := fun x => ⟨(c*x.val)%m, Nat.mod_lt _ hm⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Fin.ext
    have he : Nat.ModEq m (c*x.val) (c*y.val) := congrArg Fin.val hxy
    exact (Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt x.isLt y.isLt
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hf) ⟨r%m, Nat.mod_lt _ hm⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

theorem coverage_coefficients (k U V n : ℕ)
    (hU : p k ^ 2 ≤ U ∧ U < p k ^ 2+p k)
    (hV : p k ^ 2 ≤ V ∧ V < p k ^ 2+q k)
    (hn : 16*p k^2 ≤ n ∧ n ≤ 256*p k^2) :
    ∃ x < q k, ∃ y < p k, ∃ R,
      12 ≤ R ∧ R ≤ 507 ∧ U+V+p k*x+q k*y+p k*q k*R = n := by
  have hp := p_pos k
  have hq := (scale_bounds k).1
  have hqp := (scale_bounds k).2.1
  have hpq := (scale_bounds k).2.2
  have hge := p_ge_32 k
  have hpq2 : p k*q k ≤ p k^2 := by nlinarith only [hqp, hp]
  have hUV : U+V ≤ n := by nlinarith only [hU.2, hV.2, hn.1, hqp, hge]
  let T := n-(U+V)
  have hT : U+V+T = n := by dsimp [T]; omega
  obtain ⟨x, hx, hxc⟩ := mul_residue_surjective hq (p_coprime_q k k).symm T
  obtain ⟨y, hy, hyc⟩ := mul_residue_surjective hp (p_coprime_q k k) T
  have hpx : p k*x+p k ≤ p k*q k := by
    have h := Nat.mul_le_mul_left (p k) hx
    nlinarith only [h]
  have hqy : q k*y+q k ≤ p k*q k := by
    have h := Nat.mul_le_mul_left (q k) hy
    nlinarith only [h]
  have hupper : U+V+p k*x+q k*y+2 ≤ 2*p k^2+2*p k*q k := by
    nlinarith only [hU.2, hV.2, hpx, hqy]
  have hbase : p k*x+q k*y ≤ T := by nlinarith only [hupper, hpq2, hT, hn.1]
  have hdq : q k ∣ T-(p k*x+q k*y) := by
    apply Nat.ModEq.dvd'
    change (p k*x+q k*y) % q k = T % q k
    simpa [Nat.add_mod, Nat.mul_mod] using hxc
  have hdp : p k ∣ T-(p k*x+q k*y) := by
    apply Nat.ModEq.dvd'
    change (p k*x+q k*y) % p k = T % p k
    simpa [Nat.add_mod, Nat.mul_mod] using hyc
  obtain ⟨R, hR⟩ := (p_coprime_q k k).mul_dvd_of_dvd_of_dvd hdp hdq
  have heq : U+V+p k*x+q k*y+p k*q k*R = n := by
    have hs := Nat.sub_add_cancel hbase
    rw [hR] at hs
    omega
  refine ⟨x, hx, y, hy, R, ?_, ?_, heq⟩
  · by_contra hh
    have hr : R ≤ 11 := by omega
    have hrm := Nat.mul_le_mul_left (p k*q k) hr
    nlinarith only [hrm, heq, hupper, hpq2, hn.1]
  · by_contra hh
    have hr : 508 ≤ R := by omega
    have hrm := Nat.mul_le_mul_left (p k*q k) hr
    have hstrict : 254*p k^2 < 508*p k*q k := by nlinarith only [hpq, hp]
    nlinarith only [hrm, heq, hU.1, hV.1, hstrict, hn.2]

theorem block_coverage (oldA oldB : Finset ℕ) (k U V n : ℕ)
    (ha : residueCap oldA (q k) 1567) (hb : residueCap oldB (p k) 1567)
    (hU : p k^2 ≤ U ∧ U < p k^2+p k)
    (hV : p k^2 ≤ V ∧ V < p k^2+q k)
    (hn : 16*p k^2 ≤ n ∧ n ≤ 256*p k^2) :
    ∃ x < q k, ∃ y < p k, ∃ t < 261, ∃ u < 261,
      goodA oldA k (aVal U (p k) (q k) x t 0) ∧
      goodB oldB k (bVal V (p k) (q k) y u 0) ∧
      aVal U (p k) (q k) x t 0 + bVal V (p k) (q k) y u 0 = n := by
  obtain ⟨x, hx, y, hy, R, hRlo, hRhi, hsum⟩ := coverage_coefficients k U V n hU hV hn
  let lo := R-260
  have hlo : lo+12 ≤ R := by dsimp [lo]; omega
  obtain ⟨i, hi, hA, hB⟩ := thirteen_safe_phases oldA oldB k U V x y R lo ha hb hlo
  have ht : lo+i < 261 := by dsimp [lo]; omega
  have hu : R-(lo+i) < 261 := by dsimp [lo]; omega
  have hpart : (lo+i)+(R-(lo+i)) = R := by omega
  refine ⟨x, hx, y, hy, lo+i, ht, R-(lo+i), hu, hA, hB, ?_⟩
  rw [aVal_zero, bVal_zero]
  linear_combination hsum + p k*q k*hpart

/- Section Geometry -/
set_option maxHeartbeats 100000

open Finset

theorem coordinates_injective {m x y t u : ℕ} (hm : 0 < m) (hx : x < m)
    (hy : y < m) (he : x+m*t = y+m*u) : x = y ∧ t = u := by
  have hxy : x = y := by
    have hh := congrArg (fun z => z % m) he
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hh
  exact ⟨hxy, by nlinarith only [he, hxy, hm]⟩

theorem aStock_grid (k U x t z : ℕ) (hx : x < q k) (ht : t < 261)
    (hz : z ∈ aStock U (p k) (q k) x t) : z ∈ grid 3 261 (q k) (p k) U := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  refine mem_grid.mpr ⟨s, mem_range.mp hs, x+q k*t, ?_, rfl⟩
  have hh := Nat.mul_le_mul_left (q k) ht
  nlinarith only [hh, hx]

theorem bStock_grid (k V x t z : ℕ) (ht : t < 261)
    (hz : z ∈ bStock V (p k) (q k) x t) : z ∈ grid 2 261 (p k) (q k) V := by
  obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  have hyp := (mem_filter.mp hy).1
  refine mem_grid.mpr ⟨u, mem_range.mp hu, y+p k*t, ?_, rfl⟩
  have hh := Nat.mul_le_mul_left (p k) ht
  nlinarith only [hh, mem_range.mp hyp]

theorem aStock_unique (k U x x' t t' z : ℕ) (hx : x < q k) (hx' : x' < q k)
    (hz : z ∈ aStock U (p k) (q k) x t)
    (hz' : z ∈ aStock U (p k) (q k) x' t') : x = x' ∧ t = t' := by
  obtain ⟨s, hs, he⟩ := mem_image.mp hz
  obtain ⟨s', hs', he'⟩ := mem_image.mp hz'
  have heq : U+p k*(x+q k*t)+s*q k = U+p k*(x'+q k*t')+s'*q k := he.trans he'.symm
  have hh := grid_injective (scale_bounds k).1 (p_pos k) (p_coprime_q k k)
    (show 3 ≤ p k by have := p_ge_32 k; omega)
    (mem_range.mp hs) (mem_range.mp hs') heq
  exact coordinates_injective (scale_bounds k).1 hx hx' hh.1

theorem bStock_unique (k V x x' t t' z : ℕ)
    (hz : z ∈ bStock V (p k) (q k) x t)
    (hz' : z ∈ bStock V (p k) (q k) x' t') : x = x' ∧ t = t' := by
  obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hz
  obtain ⟨u, hu, he⟩ := mem_image.mp hz
  obtain ⟨y', hy', hz'⟩ := mem_biUnion.mp hz'
  obtain ⟨u', hu', he'⟩ := mem_image.mp hz'
  have heq : V+q k*(y+p k*t)+u*p k = V+q k*(y'+p k*t')+u'*p k := he.trans he'.symm
  have hq : 2 ≤ q k := by
    have hh := (scale_bounds k).1
    have hp := p_ge_32 k
    have hpq := (scale_bounds k).2.2
    omega
  have hh := grid_injective (p_pos k) (scale_bounds k).1 (p_coprime_q k k).symm
    hq (mem_range.mp hu) (mem_range.mp hu') heq
  have hc := coordinates_injective (p_pos k)
    (mem_range.mp (mem_filter.mp hy).1) (mem_range.mp (mem_filter.mp hy').1) hh.1
  refine ⟨?_, hc.2⟩
  have h1 := (mem_filter.mp hy).2
  have h2 := (mem_filter.mp hy').2
  rw [hc.1] at h1
  exact h1.symm.trans h2

theorem a_grid_bounds (k U z : ℕ)
    (hU : p k^2 ≤ U ∧ U < p k^2+p k)
    (hz : z ∈ grid 3 261 (q k) (p k) U) : p k^2 ≤ z ∧ z ≤ 263*p k^2 := by
  obtain ⟨s, hs, X, hX, rfl⟩ := mem_grid.mp hz
  have hp := p_pos k
  have hqp := (scale_bounds k).2.1
  have hXmul := Nat.mul_le_mul_left (p k) hX
  have hsmul := Nat.mul_le_mul_right (q k) (show s ≤ 2 by omega)
  have hpq : p k*q k+p k ≤ p k^2 := by
    have hh := Nat.mul_le_mul_left (p k) hqp
    nlinarith only [hh]
  constructor
  · omega
  · nlinarith only [hU.2, hXmul, hsmul, hpq, hqp, hp]

theorem b_grid_bounds (k V z : ℕ)
    (hV : p k^2 ≤ V ∧ V < p k^2+q k)
    (hz : z ∈ grid 2 261 (p k) (q k) V) : p k^2 ≤ z ∧ z ≤ 263*p k^2 := by
  obtain ⟨s, hs, X, hX, rfl⟩ := mem_grid.mp hz
  have hp := p_pos k
  have hqp := (scale_bounds k).2.1
  have hXmul := Nat.mul_le_mul_left (q k) hX
  have hsmul := Nat.mul_le_mul_right (p k) (show s ≤ 1 by omega)
  have hpq : p k*q k+p k ≤ p k^2 := by
    have hh := Nat.mul_le_mul_left (p k) hqp
    nlinarith only [hh]
  constructor
  · omega
  · nlinarith only [hV.2, hXmul, hsmul, hpq, hqp, hp]

theorem group_close (k U V x t a b : ℕ)
    (hU : p k^2 ≤ U ∧ U < p k^2+p k)
    (hV : p k^2 ≤ V ∧ V < p k^2+q k)
    (ha : a ∈ aStock U (p k) (q k) x t)
    (hb : b ∈ bStock V (p k) (q k) x t) :
    a ≤ b+5*p k ∧ b ≤ a+5*p k := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, hb⟩ := mem_biUnion.mp hb
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
  have hyb := groupY_bounds (p_pos k) hy
  have hq := (scale_bounds k).2.1
  have hsmul := Nat.mul_le_mul_right (q k) (show s ≤ 2 by have := mem_range.mp hs; omega)
  have humul := Nat.mul_le_mul_right (p k) (show u ≤ 1 by have := mem_range.mp hu; omega)
  unfold aVal bVal
  constructor <;> nlinarith only [hU.1, hU.2, hV.1, hV.2, hyb.2.1, hyb.2.2, hq, hsmul, humul]

/- Section Families -/

open Finset

def familyUnion {G : Type*} [Fintype G] [DecidableEq G] (A : G → Finset ℕ) : Finset ℕ :=
  univ.biUnion A

noncomputable def familyEquiv {G : Type*} [Fintype G] [DecidableEq G]
    (A : G → Finset ℕ) (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h)) :
    (Σ g, {a // a ∈ A g}) ≃ {a // a ∈ familyUnion A} := by
  classical
  let f : (Σ g, {a // a ∈ A g}) → {a // a ∈ familyUnion A} :=
    fun z => ⟨z.2.val, mem_biUnion.mpr ⟨z.1, mem_univ _, z.2.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨g, a, ha⟩ ⟨h, b, hb⟩ he
    have hab : a = b := congrArg Subtype.val he
    have hgh : g = h := by
      by_contra hn
      exact (disjoint_left.mp (hA g h hn)) ha (hab ▸ hb)
    subst h
    subst b
    rfl
  · intro z
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp z.property
    exact ⟨⟨g, z.val, hg⟩, rfl⟩

@[local simp] theorem familyEquiv_val {G : Type*} [Fintype G] [DecidableEq G]
    (A : G → Finset ℕ) (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h))
    (z : Σ g, {a // a ∈ A g}) : (familyEquiv A hA z).val = z.2.val := rfl

noncomputable def pairFamilies {G : Type*} [Fintype G] [DecidableEq G]
    (A B : G → Finset ℕ)
    (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h))
    (hB : ∀ g h, g ≠ h → Disjoint (B g) (B h))
    (hc : ∀ g, (A g).card = (B g).card) :
    {a // a ∈ familyUnion A} ≃ {b // b ∈ familyUnion B} :=
  (familyEquiv A hA).symm |>.trans
    (Equiv.sigmaCongrRight fun g => Fintype.equivOfCardEq (by simpa using hc g)) |>.trans
    (familyEquiv B hB)

theorem pairFamilies_rel {G : Type*} [Fintype G] [DecidableEq G]
    (A B : G → Finset ℕ)
    (hA : ∀ g h, g ≠ h → Disjoint (A g) (A h))
    (hB : ∀ g h, g ≠ h → Disjoint (B g) (B h))
    (hc : ∀ g, (A g).card = (B g).card) (R : ℕ → ℕ → Prop)
    (hr : ∀ g, ∀ a ∈ A g, ∀ b ∈ B g, R a b)
    (a : {a // a ∈ familyUnion A}) : R a.val (pairFamilies A B hA hB hc a).val := by
  let w := (familyEquiv A hA).symm a
  have he : a.val = w.2.val := by
    have hh : (familyEquiv A hA w).val = a.val :=
      congrArg Subtype.val ((familyEquiv A hA).apply_symm_apply a)
    rw [familyEquiv_val] at hh
    exact hh.symm
  let e : ∀ g, {a // a ∈ A g} ≃ {b // b ∈ B g} :=
    fun g => Fintype.equivOfCardEq (by simpa using hc g)
  rw [he]
  exact hr w.1 w.2.val w.2.property _ (e w.1 w.2).property

/- Section LocalBlock -/

open Finset

structure LocalBlock (oldA oldB : Finset ℕ) (k U V : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  inGridA : A ⊆ grid 3 261 (q k) (p k) U
  inGridB : B ⊆ grid 2 261 (p k) (q k) V
  safeA : ∀ z ∈ A, goodA oldA k z
  safeB : ∀ z ∈ B, goodB oldB k z
  mandatoryA : ∀ X < 261*q k, goodA oldA k (U+p k*X) → U+p k*X ∈ A
  mandatoryB : ∀ Y < 261*p k, goodB oldB k (V+q k*Y) → V+q k*Y ∈ B
  pair : {a // a ∈ A} ≃ {b // b ∈ B}
  close : ∀ a, a.val ≤ (pair a).val+5*p k ∧ (pair a).val ≤ a.val+5*p k

theorem localBlock_exists (oldA oldB : Finset ℕ) (k U V : ℕ)
    (ha : residueCap oldA (q k) 1567) (hb : residueCap oldB (p k) 1567)
    (hU : p k^2 ≤ U ∧ U < p k^2+p k)
    (hV : p k^2 ≤ V ∧ V < p k^2+q k) :
    Nonempty (LocalBlock oldA oldB k U V) := by
  classical
  let G := Fin (q k) × Fin 261
  let : Fintype G := inferInstanceAs (Fintype (Fin (q k) × Fin 261))
  let C : ∀ g : G, GroupChoice oldA oldB k U V g.1.val g.2.val := fun g =>
    Classical.choice (groupChoice_exists oldA oldB k U V g.1.val g.2.val g.1.isLt ha hb)
  let A : G → Finset ℕ := fun g => (C g).A
  let B : G → Finset ℕ := fun g => (C g).B
  have hAd : ∀ g h, g ≠ h → Disjoint (A g) (A h) := by
    intro g h hne
    apply disjoint_left.mpr
    intro z hz hz'
    have he := aStock_unique k U g.1.val h.1.val g.2.val h.2.val z g.1.isLt h.1.isLt
      (mem_filter.mp ((C g).stockA hz)).1 (mem_filter.mp ((C h).stockA hz')).1
    exact hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  have hBd : ∀ g h, g ≠ h → Disjoint (B g) (B h) := by
    intro g h hne
    apply disjoint_left.mpr
    intro z hz hz'
    have he := bStock_unique k V g.1.val h.1.val g.2.val h.2.val z
      (mem_filter.mp ((C g).stockB hz)).1 (mem_filter.mp ((C h).stockB hz')).1
    exact hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  have hc : ∀ g, (A g).card = (B g).card := fun g => (C g).equalCard
  refine ⟨⟨familyUnion A, familyUnion B, ?_, ?_, ?_, ?_, ?_, ?_,
    pairFamilies A B hAd hBd hc, ?_⟩⟩
  · intro z hz
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hz
    exact aStock_grid k U g.1.val g.2.val z g.1.isLt g.2.isLt
      (mem_filter.mp ((C g).stockA hg)).1
  · intro z hz
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hz
    exact bStock_grid k V g.1.val g.2.val z g.2.isLt
      (mem_filter.mp ((C g).stockB hg)).1
  · intro z hz
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ((C g).stockA hg)).2
  · intro z hz
    obtain ⟨g, _, hg⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp ((C g).stockB hg)).2
  · intro X hX hg
    let g : G := (⟨X % q k, Nat.mod_lt _ (scale_bounds k).1⟩,
      ⟨X / q k, (Nat.div_lt_iff_lt_mul (scale_bounds k).1).mpr hX⟩)
    have he : aVal U (p k) (q k) g.1.val g.2.val 0 = U+p k*X := by
      dsimp [aVal, g]
      rw [Nat.mod_add_div]
      simp
    apply mem_biUnion.mpr
    refine ⟨g, mem_univ _, (C g).containsA ?_⟩
    rw [aMandatory, he]
    exact mem_filter.mpr ⟨mem_singleton_self _, hg⟩
  · intro Y hY hg
    let y := Y % p k
    have hy : y < p k := Nat.mod_lt _ (p_pos k)
    have hx : q k*y/p k < q k := by
      apply (Nat.div_lt_iff_lt_mul (p_pos k)).mpr
      have hh := Nat.mul_lt_mul_of_pos_left hy (scale_bounds k).1
      nlinarith only [hh]
    let g : G := (⟨q k*y/p k, hx⟩,
      ⟨Y / p k, (Nat.div_lt_iff_lt_mul (p_pos k)).mpr hY⟩)
    have he : bVal V (p k) (q k) y g.2.val 0 = V+q k*Y := by
      dsimp [bVal, g, y]
      rw [Nat.mod_add_div]
      simp
    apply mem_biUnion.mpr
    refine ⟨g, mem_univ _, (C g).containsB ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨y, ?_, he⟩, hg⟩
    exact mem_filter.mpr ⟨mem_range.mpr hy, rfl⟩
  · apply pairFamilies_rel A B hAd hBd hc (fun a b => a ≤ b+5*p k ∧ b ≤ a+5*p k)
    intro g a ha' b hb'
    exact group_close k U V g.1.val g.2.val a b hU hV
      (mem_filter.mp ((C g).stockA ha')).1 (mem_filter.mp ((C g).stockB hb')).1

theorem LocalBlock.coverage {oldA oldB : Finset ℕ} {k U V : ℕ}
    (S : LocalBlock oldA oldB k U V)
    (ha : residueCap oldA (q k) 1567) (hb : residueCap oldB (p k) 1567)
    (hU : p k^2 ≤ U ∧ U < p k^2+p k)
    (hV : p k^2 ≤ V ∧ V < p k^2+q k)
    (n : ℕ) (hn : 16*p k^2 ≤ n ∧ n ≤ 256*p k^2) :
    ∃ a ∈ S.A, ∃ b ∈ S.B, a+b = n := by
  obtain ⟨x, hx, y, hy, t, ht, u, hu, hga, hgb, he⟩ :=
    block_coverage oldA oldB k U V n ha hb hU hV hn
  refine ⟨aVal U (p k) (q k) x t 0, ?_, bVal V (p k) (q k) y u 0, ?_, he⟩
  · simp only [aVal, Nat.zero_mul, Nat.add_zero]
    apply S.mandatoryA (x+q k*t)
    · have hh := Nat.mul_le_mul_left (q k) ht
      nlinarith only [hh, hx]
    · simpa [aVal] using hga
  · simp only [bVal, Nat.zero_mul, Nat.add_zero]
    apply S.mandatoryB (y+p k*u)
    · have hh := Nat.mul_le_mul_left (p k) hu
      nlinarith only [hh, hy]
    · simpa [bVal] using hgb

/- Section Construction -/

open Finset

structure RawBlock where
  U : ℕ
  V : ℕ
  A : Finset ℕ
  B : Finset ℕ
  pair : {a // a ∈ A} ≃ {b // b ∈ B}

structure Admissible (k : ℕ) (S : RawBlock) : Prop where
  boundU : p k^2 ≤ S.U ∧ S.U < p k^2+p k
  boundV : p k^2 ≤ S.V ∧ S.V < p k^2+q k
  gridA : S.A ⊆ grid 3 261 (q k) (p k) S.U
  gridB : S.B ⊆ grid 2 261 (p k) (q k) S.V
  close : ∀ a, a.val ≤ (S.pair a).val+5*p k ∧ (S.pair a).val ≤ a.val+5*p k
  coverage : ∀ n, 16*p k^2 ≤ n → n ≤ 256*p k^2 →
    ∃ a ∈ S.A, ∃ b ∈ S.B, a+b = n

def prefixA (f : ℕ → RawBlock) (k : ℕ) : Finset ℕ := (range k).biUnion fun i => (f i).A
def prefixB (f : ℕ → RawBlock) (k : ℕ) : Finset ℕ := (range k).biUnion fun i => (f i).B

structure Stage (k : ℕ) where
  block : ℕ → RawBlock
  valid : ∀ i < k, Admissible i (block i)
  disjointA : ∀ i j, i < j → j < k → Disjoint (block i).A (block j).A
  disjointB : ∀ i j, i < j → j < k → Disjoint (block i).B (block j).B
  capA : residueCap (prefixA block k) (q k) 1567
  capB : residueCap (prefixB block k) (p k) 1567

def emptyBlock : RawBlock := ⟨0, 0, ∅, ∅, Equiv.refl _⟩

def initialStage : Stage 0 where
  block := fun _ => emptyBlock
  valid := by omega
  disjointA := by omega
  disjointB := by omega
  capA := by intro r; change 0 ≤ 1567; omega
  capB := by intro r; change 0 ≤ 1567; omega

theorem grids_disjoint {d L m c U d' L' m' c' U' : ℕ}
    (hdiv : c' ∣ c)
    (havoid : ∀ s < d, ∀ t < d', (U+s*m) % c' ≠ (U'+t*m') % c') :
    Disjoint (grid d L m c U) (grid d' L' m' c' U') := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨s, hs, X, hX, he⟩ := mem_grid.mp hz
  obtain ⟨t, ht, htres⟩ := grid_residue d' L' m' c' U' z hz'
  have hmul : (c*X) % c' = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdiv X)
  have hzres : z % c' = (U+s*m) % c' := by
    rw [← he]
    simp [Nat.add_mod, hmul]
  exact havoid s hs t ht (hzres.symm.trans htres)

theorem stage_extension_exists {k : ℕ} (S : Stage k) :
    ∃ T : Stage (k+1), ∀ i < k, T.block i = S.block i := by
  classical
  obtain ⟨α, hα, havoidA⟩ := exists_anchor p k (p k^2)
    (fun s => s*q k) (fun i t => (S.block i).U+t*q i)
    p_pos (fun i hi => p_dvd (Nat.le_of_lt hi)) (p_quotient_bound k)
  obtain ⟨β, hβ, havoidB⟩ := exists_anchor q k (p k^2)
    (fun s => s*p k) (fun i t => (S.block i).V+t*p i)
    (fun i => (scale_bounds i).1) (fun i hi => q_dvd (Nat.le_of_lt hi)) (q_quotient_bound k)
  let U := p k^2+α
  let V := p k^2+β
  have hU : p k^2 ≤ U ∧ U < p k^2+p k := by dsimp [U]; omega
  have hV : p k^2 ≤ V ∧ V < p k^2+q k := by dsimp [V]; omega
  let L := Classical.choice (localBlock_exists (prefixA S.block k) (prefixB S.block k)
    k U V S.capA S.capB hU hV)
  let R : RawBlock := ⟨U,V,L.A,L.B,L.pair⟩
  let f := Function.update S.block k R
  have hf : ∀ i < k, f i = S.block i := by
    intro i hi
    exact Function.update_of_ne (by omega : i ≠ k) R S.block
  have hfk : f k = R := by simp [f]
  have hpa : prefixA f (k+1) = prefixA S.block k ∪ L.A := by
    simp only [prefixA, range_add_one, biUnion_insert]
    rw [hfk]
    have he : (range k).biUnion (fun i => (f i).A) = prefixA S.block k := by
      apply biUnion_congr rfl
      intro i hi
      rw [hf i (mem_range.mp hi)]
    rw [he]
    exact union_comm _ _
  have hpb : prefixB f (k+1) = prefixB S.block k ∪ L.B := by
    simp only [prefixB, range_add_one, biUnion_insert]
    rw [hfk]
    have he : (range k).biUnion (fun i => (f i).B) = prefixB S.block k := by
      apply biUnion_congr rfl
      intro i hi
      rw [hf i (mem_range.mp hi)]
    rw [he]
    exact union_comm _ _
  have hnewA : ∀ i < k, Disjoint (S.block i).A L.A := by
    intro i hi
    have hd := grids_disjoint (L := 261) (L' := 261) (p_dvd (Nat.le_of_lt hi))
      (fun s hs t ht => havoidA i hi s hs t ht)
    exact Disjoint.mono (S.valid i hi).gridA L.inGridA hd.symm
  have hnewB : ∀ i < k, Disjoint (S.block i).B L.B := by
    intro i hi
    have hd := grids_disjoint (d := 2) (d' := 2) (L := 261) (L' := 261)
      (q_dvd (Nat.le_of_lt hi))
      (fun s hs t ht => havoidB i hi s (by omega) t (by omega))
    exact Disjoint.mono (S.valid i hi).gridB L.inGridB hd.symm
  refine ⟨{ block := f, valid := ?_, disjointA := ?_, disjointB := ?_, capA := ?_, capB := ?_ }, hf⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · rw [hf i hi]
      exact S.valid i hi
    · rw [hfk]
      exact ⟨hU,hV,L.inGridA,L.inGridB,L.close,
        fun n hnlo hnhi => L.coverage S.capA S.capB hU hV n ⟨hnlo,hnhi⟩⟩
  · intro i j hij hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · rw [hf i (hij.trans hj), hf j hj]
      exact S.disjointA i j hij hj
    · rw [hf i hij, hfk]
      exact hnewA i hij
  · intro i j hij hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · rw [hf i (hij.trans hj), hf j hj]
      exact S.disjointB i j hij hj
    · rw [hf i hij, hfk]
      exact hnewB i hij
  · rw [hpa]
    apply safe_extension _ _ (q_dvd (Nat.le_succ k)) S.capA L.safeA
    apply residueCap_refine _ (q_dvd (Nat.le_succ k))
    exact residueCap_mono L.inGridA (grid_cap 3 261 (q k) (p k) U
      (scale_bounds k).1 (p_coprime_q k k).symm)
  · rw [hpb]
    apply safe_extension _ _ (p_dvd (Nat.le_succ k)) S.capB L.safeB
    apply residueCap_refine _ (p_dvd (Nat.le_succ k))
    intro r
    have h := residueCap_mono L.inGridB (grid_cap 2 261 (p k) (q k) V
      (p_pos k) (p_coprime_q k k)) r
    omega

noncomputable def extendStage {k : ℕ} (S : Stage k) : Stage (k+1) :=
  Classical.choose (stage_extension_exists S)

theorem extendStage_agrees {k : ℕ} (S : Stage k) (i : ℕ) (hi : i < k) :
    (extendStage S).block i = S.block i := (Classical.choose_spec (stage_extension_exists S)) i hi

noncomputable def stages : (k : ℕ) → Stage k
  | 0 => initialStage
  | k+1 => extendStage (stages k)

noncomputable def blocks (i : ℕ) : RawBlock := (stages (i+1)).block i

theorem blocks_agree {i k : ℕ} (hi : i < k) : blocks i = (stages k).block i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (ih hi).trans (extendStage_agrees (stages k) i hi).symm
    · rfl

theorem blocks_valid (k : ℕ) : Admissible k (blocks k) :=
  (stages (k+1)).valid k (Nat.lt_succ_self k)

theorem blocks_disjointA {i j : ℕ} (hij : i < j) : Disjoint (blocks i).A (blocks j).A := by
  rw [blocks_agree (hij.trans (Nat.lt_succ_self j)), blocks_agree (Nat.lt_succ_self j)]
  exact (stages (j+1)).disjointA i j hij (Nat.lt_succ_self j)

theorem blocks_disjointB {i j : ℕ} (hij : i < j) : Disjoint (blocks i).B (blocks j).B := by
  rw [blocks_agree (hij.trans (Nat.lt_succ_self j)), blocks_agree (Nat.lt_succ_self j)]
  exact (stages (j+1)).disjointB i j hij (Nat.lt_succ_self j)

theorem blocks_capA (k : ℕ) : residueCap (prefixA blocks k) (q k) 1567 := by
  have he : prefixA blocks k = prefixA (stages k).block k := by
    apply biUnion_congr rfl
    intro i hi
    rw [blocks_agree (mem_range.mp hi)]
  rw [he]
  exact (stages k).capA

theorem blocks_capB (k : ℕ) : residueCap (prefixB blocks k) (p k) 1567 := by
  have he : prefixB blocks k = prefixB (stages k).block k := by
    apply biUnion_congr rfl
    intro i hi
    rw [blocks_agree (mem_range.mp hi)]
  rw [he]
  exact (stages k).capB

/- Section Counting -/

open Finset

def reprs (S T : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter fun a => a ≤ n ∧ n-a ∈ T

@[local simp] theorem mem_reprs {S T : Finset ℕ} {n a : ℕ} :
    a ∈ reprs S T n ↔ a ∈ S ∧ a ≤ n ∧ n-a ∈ T := by
  simp [reprs]

theorem reprs_mono {S T S' T' : Finset ℕ} (hS : S ⊆ S') (hT : T ⊆ T') (n : ℕ) :
    reprs S T n ⊆ reprs S' T' n := by
  intro a ha
  exact mem_reprs.mpr ⟨hS (mem_reprs.mp ha).1, (mem_reprs.mp ha).2.1,
    hT (mem_reprs.mp ha).2.2⟩

theorem reprs_symm_card (S T : Finset ℕ) (n : ℕ) : (reprs S T n).card = (reprs T S n).card := by
  have hle : ∀ S T : Finset ℕ, (reprs S T n).card ≤ (reprs T S n).card := by
    intro S T
    apply card_le_card_of_injOn (fun a => n-a)
    · intro a ha
      obtain ⟨haS, han, hbT⟩ := mem_reprs.mp ha
      exact mem_reprs.mpr ⟨hbT, Nat.sub_le _ _, by simpa [Nat.sub_sub_self han] using haS⟩
    · intro a ha b hb he
      change n-a = n-b at he
      have ha' := (mem_reprs.mp ha).2.1
      have hb' := (mem_reprs.mp hb).2.1
      omega
  exact le_antisymm (hle S T) (hle T S)

theorem residue_equation_bound (S : Finset ℕ) {m K : ℕ}
    (hcap : residueCap S m K) (c n : ℕ) :
    (S.filter fun a => (a+c)%m = n%m).card ≤ K := by
  classical
  let T := S.filter fun a => (a+c)%m = n%m
  by_cases ht : T.Nonempty
  · obtain ⟨b, hb⟩ := ht
    apply le_trans _ (hcap (b%m))
    apply card_le_card
    intro a ha
    obtain ⟨haS, haeq⟩ := mem_filter.mp ha
    have hbeq := (mem_filter.mp hb).2
    have he : Nat.ModEq m (a+c) (b+c) := haeq.trans hbeq.symm
    exact mem_filter.mpr ⟨haS, Nat.ModEq.add_right_cancel' c he⟩
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp ht
    change T.card ≤ K
    simp [he]

theorem reprs_grid_right_bound (S : Finset ℕ) {m K d L c V : ℕ}
    (hcap : residueCap S m K) (n : ℕ) :
    (reprs S (grid d L c m V) n).card ≤ d*K := by
  classical
  let E := fun u => S.filter fun a => (a+(V+u*c))%m = n%m
  have hsub : reprs S (grid d L c m V) n ⊆ (range d).biUnion E := by
    intro a ha
    obtain ⟨haS, han, hb⟩ := mem_reprs.mp ha
    obtain ⟨u, hu, hres⟩ := grid_residue d L c m V (n-a) hb
    have hc : Nat.ModEq m (a+(n-a)) (a+(V+u*c)) :=
      (show Nat.ModEq m (n-a) (V+u*c) from hres).add_left a
    rw [Nat.add_sub_of_le han] at hc
    exact mem_biUnion.mpr ⟨u, mem_range.mpr hu, mem_filter.mpr ⟨haS,hc.symm⟩⟩
  calc
    (reprs S (grid d L c m V) n).card ≤ ((range d).biUnion E).card := card_le_card hsub
    _ ≤ ∑ u ∈ range d, (E u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ range d, K := sum_le_sum fun u _ => residue_equation_bound S hcap (V+u*c) n
    _ = d*K := by simp

theorem reprs_biUnion_bound {G : Type*} [DecidableEq G] (I : Finset G)
    (S : G → Finset ℕ) (T : Finset ℕ) (n : ℕ) :
    (reprs (I.biUnion S) T n).card ≤ ∑ i ∈ I, (reprs (S i) T n).card := by
  have he : reprs (I.biUnion S) T n = I.biUnion (fun i => reprs (S i) T n) := by
    ext a
    simp only [mem_reprs, mem_biUnion]
    aesop
  rw [he]
  exact card_biUnion_le

theorem grid_same_scale_bound (k U V n : ℕ) :
    (reprs (grid 3 261 (q k) (p k) U) (grid 2 261 (p k) (q k) V) n).card ≤ 1566 := by
  classical
  let S := fun s => (range (261*q k)).image (fun X => U+p k*X+s*q k)
  have hcap : ∀ s, residueCap (S s) (q k) 261 := by
    intro s
    have he : S s = grid 1 261 (q k) (p k) (U+s*q k) := by
      ext a
      simp only [S, mem_image, mem_range, mem_grid]
      constructor
      · rintro ⟨X,hX,rfl⟩
        exact ⟨0, by omega, X,hX,by ring⟩
      · rintro ⟨t,ht,X,hX,he⟩
        have ht0 : t = 0 := by omega
        subst t
        exact ⟨X,hX,by nlinarith only [he]⟩
    rw [he]
    simpa using grid_cap 1 261 (q k) (p k) (U+s*q k) (scale_bounds k).1
      (p_coprime_q k k).symm
  calc
    _ ≤ ∑ s ∈ range 3, (reprs (S s) (grid 2 261 (p k) (q k) V) n).card :=
      reprs_biUnion_bound (range 3) S _ n
    _ ≤ ∑ _s ∈ range 3, 2*261 :=
      sum_le_sum fun s _ => reprs_grid_right_bound (S s) (hcap s) n
    _ = 1566 := by norm_num

theorem block_count_bound (k n : ℕ) :
    ((reprs (blocks k).A (prefixB blocks k) n) ∪
      (reprs (prefixA blocks k) (blocks k).B n) ∪
      (reprs (blocks k).A (blocks k).B n)).card ≤ 9401 := by
  have ha : (reprs (blocks k).A (prefixB blocks k) n).card ≤ 3*1567 := by
    rw [reprs_symm_card]
    apply le_trans (card_le_card (reprs_mono (fun _ h => h) (blocks_valid k).gridA n))
    exact reprs_grid_right_bound _ (blocks_capB k) n
  have hb : (reprs (prefixA blocks k) (blocks k).B n).card ≤ 2*1567 := by
    apply le_trans (card_le_card (reprs_mono (fun _ h => h) (blocks_valid k).gridB n))
    exact reprs_grid_right_bound _ (blocks_capA k) n
  have hc : (reprs (blocks k).A (blocks k).B n).card ≤ 1566 := by
    apply le_trans (card_le_card (reprs_mono (blocks_valid k).gridA (blocks_valid k).gridB n))
    exact grid_same_scale_bound k (blocks k).U (blocks k).V n
  have h1 := card_union_le (reprs (blocks k).A (prefixB blocks k) n)
    (reprs (prefixA blocks k) (blocks k).B n)
  have h2 := card_union_le ((reprs (blocks k).A (prefixB blocks k) n) ∪
    (reprs (prefixA blocks k) (blocks k).B n)) (reprs (blocks k).A (blocks k).B n)
  omega

/- Section Global -/
set_option maxHeartbeats 100000

open Finset

theorem p_ge_index (k : ℕ) : k+32 ≤ p k := by
  induction k with
  | zero => norm_num [p]
  | succ k ih => have hh := p_grows k; omega

theorem covering_scale (n : ℕ) (hn : 16384 ≤ n) :
    ∃ k, 16*p k^2 ≤ n ∧ n ≤ 256*p k^2 := by
  have he : ∃ k, n < 16*p (k+1)^2 := by
    refine ⟨n, ?_⟩
    have hp := p_ge_index (n+1)
    nlinarith only [hp]
  let k := Nat.find he
  have hu : n < 16*p (k+1)^2 := Nat.find_spec he
  have hl : 16*p k^2 ≤ n := by
    cases hk : k with
    | zero => simpa [hk, p] using hn
    | succ j =>
      by_contra hh
      have hsmall : Nat.find he ≤ j := Nat.find_min' he (Nat.lt_of_not_ge hh)
      change k ≤ j at hsmall
      omega
  refine ⟨k, hl, ?_⟩
  have hp := p_step_upper k
  nlinarith only [hu, hp, sq_nonneg (4*(p k : ℤ)-p (k+1))]

def A : Set ℕ := {a | ∃ k, a ∈ (blocks k).A}
def B : Set ℕ := {b | ∃ k, b ∈ (blocks k).B}

theorem block_nonempty (k : ℕ) : (blocks k).A.Nonempty ∧ (blocks k).B.Nonempty := by
  obtain ⟨a,ha,b,hb,_⟩ := (blocks_valid k).coverage (16*p k^2) (le_refl _) (by omega)
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

theorem A_infinite : A.Infinite := by
  classical
  choose a ha using fun k => (block_nonempty k).1
  have hi : Function.Injective a := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact disjoint_left.mp (blocks_disjointA hij) (ha i) (he ▸ ha j)
    · exact disjoint_left.mp (blocks_disjointA hji) (ha j) (he.symm ▸ ha i)
  apply (Set.infinite_range_of_injective hi).mono
  rintro z ⟨k,rfl⟩
  exact ⟨k,ha k⟩

theorem B_infinite : B.Infinite := by
  classical
  choose b hb using fun k => (block_nonempty k).2
  have hi : Function.Injective b := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact disjoint_left.mp (blocks_disjointB hij) (hb i) (he ▸ hb j)
    · exact disjoint_left.mp (blocks_disjointB hji) (hb j) (he.symm ▸ hb i)
  apply (Set.infinite_range_of_injective hi).mono
  rintro z ⟨k,rfl⟩
  exact ⟨k,hb k⟩

theorem A_positive {a : ℕ} (ha : a ∈ A) : 0 < a := by
  obtain ⟨k,hk⟩ := ha
  have hh := (a_grid_bounds k (blocks k).U a (blocks_valid k).boundU
    ((blocks_valid k).gridA hk)).1
  have hp := p_pos k
  nlinarith only [hh,hp]

theorem B_positive {b : ℕ} (hb : b ∈ B) : 0 < b := by
  obtain ⟨k,hk⟩ := hb
  have hh := (b_grid_bounds k (blocks k).V b (blocks_valid k).boundV
    ((blocks_valid k).gridB hk)).1
  have hp := p_pos k
  nlinarith only [hh,hp]

theorem cofinite_coverage (n : ℕ) (hn : 16384 ≤ n) : ∃ a ∈ A, ∃ b ∈ B, a+b = n := by
  obtain ⟨k,hlo,hhi⟩ := covering_scale n hn
  obtain ⟨a,ha,b,hb,he⟩ := (blocks_valid k).coverage n hlo hhi
  exact ⟨a,⟨k,ha⟩,b,⟨k,hb⟩,he⟩

def eligible (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun k => p k^2 ≤ n ∧ n ≤ 526*p k^2

theorem eligible_card (n : ℕ) : (eligible n).card ≤ 5 := by
  classical
  by_cases he : (eligible n).Nonempty
  · let i := (eligible n).min' he
    have hi : i ∈ eligible n := min'_mem _ _
    have hin := (mem_filter.mp hi).2
    have hsub : eligible n ⊆ Icc i (i+4) := by
      intro j hj
      have hij : i ≤ j := min'_le _ _ hj
      have hjn := (mem_filter.mp hj).2
      have hji : j < i+5 := by
        by_contra hh
        have hge : i+5 ≤ j := by omega
        have hp : 32*p i ≤ p j := by
          have h := p_le_scaled i 5
          norm_num at h
          exact h.trans (p_mono hge)
        have hp2 : 1024*p i^2 ≤ p j^2 := by nlinarith only [hp]
        have hpos := p_pos i
        nlinarith only [hp2,hin.2,hjn.1,hpos]
      exact mem_Icc.mpr ⟨hij,by omega⟩
    calc
      (eligible n).card ≤ (Icc i (i+4)).card := card_le_card hsub
      _ = 5 := by simp only [Nat.card_Icc]; omega
  · simp [not_nonempty_iff_eq_empty.mp he]

noncomputable def representations (S T : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun a => a ∈ S ∧ n-a ∈ T

theorem representations_bound (n : ℕ) : (representations A B n).card ≤ 47005 := by
  classical
  let R := fun k => (reprs (blocks k).A (prefixB blocks k) n) ∪
      (reprs (prefixA blocks k) (blocks k).B n) ∪ (reprs (blocks k).A (blocks k).B n)
  have hsub : representations A B n ⊆ (eligible n).biUnion R := by
    intro a ha
    obtain ⟨han,⟨i,hai⟩,⟨j,hbj⟩⟩ := mem_filter.mp ha
    have han' : a ≤ n := by have := mem_range.mp han; omega
    have hia := a_grid_bounds i (blocks i).U a (blocks_valid i).boundU ((blocks_valid i).gridA hai)
    have hjb := b_grid_bounds j (blocks j).V (n-a)
      (blocks_valid j).boundV ((blocks_valid j).gridB hbj)
    have hsum : a+(n-a) = n := Nat.add_sub_of_le han'
    let k := max i j
    have hik : i ≤ k := le_max_left _ _
    have hjk : j ≤ k := le_max_right _ _
    have hpi : p i^2 ≤ p k^2 := Nat.pow_le_pow_left (p_mono hik) 2
    have hpj : p j^2 ≤ p k^2 := Nat.pow_le_pow_left (p_mono hjk) 2
    have hbounds : p k^2 ≤ n ∧ n ≤ 526*p k^2 := by
      have hk : k = i ∨ k = j := max_choice i j
      constructor
      · rcases hk with hk | hk <;> rw [hk] <;> omega
      · omega
    have hkn : k < n+1 := by
      have hp := p_ge_index k
      nlinarith only [hp,hbounds.1]
    apply mem_biUnion.mpr
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr hkn,hbounds⟩,?_⟩
    rcases lt_trichotomy i j with hij | heq | hji
    · have hk : k = j := max_eq_right (Nat.le_of_lt hij)
      apply mem_union_left
      apply mem_union_right
      apply mem_reprs.mpr
      refine ⟨mem_biUnion.mpr ⟨i,mem_range.mpr ?_,hai⟩,han',?_⟩
      · simpa [hk] using hij
      · simpa [hk] using hbj
    · have hk : k = i := by simp [k,heq]
      apply mem_union_right
      exact mem_reprs.mpr ⟨by simpa [hk] using hai,han',by simpa [hk,heq] using hbj⟩
    · have hk : k = i := max_eq_left (Nat.le_of_lt hji)
      apply mem_union_left
      apply mem_union_left
      apply mem_reprs.mpr
      refine ⟨by simpa [hk] using hai,han',mem_biUnion.mpr ⟨j,mem_range.mpr ?_,hbj⟩⟩
      simpa [hk] using hji
  calc
    (representations A B n).card ≤ ((eligible n).biUnion R).card := card_le_card hsub
    _ ≤ ∑ k ∈ eligible n, (R k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ eligible n, 9401 := sum_le_sum fun k _ => block_count_bound k n
    _ = (eligible n).card*9401 := by simp
    _ ≤ 5*9401 := Nat.mul_le_mul_right _ (eligible_card n)
    _ = 47005 := by norm_num

/- Section Ordering -/

open Finset
attribute [local instance] Classical.propDecidable

noncomputable def unionEquiv (F : ℕ → Finset ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    (Σ k, {a // a ∈ F k}) ≃ {a // ∃ k, a ∈ F k} := by
  let f : (Σ k, {a // a ∈ F k}) → {a // ∃ k, a ∈ F k} :=
    fun z => ⟨z.2.val,z.1,z.2.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ he
    have hab : a = b := congrArg Subtype.val he
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd i j hn) ha (hab ▸ hb)
    subst j
    subst b
    rfl
  · intro a
    obtain ⟨k,hk⟩ := a.property
    exact ⟨⟨k,a.val,hk⟩,rfl⟩

@[local simp] theorem unionEquiv_val (F : ℕ → Finset ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (z : Σ k, {a // a ∈ F k}) :
    (unionEquiv F hd z).val = z.2.val := rfl

theorem all_blocks_disjointA (i j : ℕ) (h : i ≠ j) : Disjoint (blocks i).A (blocks j).A := by
  rcases lt_or_gt_of_ne h with h | h
  · exact blocks_disjointA h
  · exact (blocks_disjointA h).symm

theorem all_blocks_disjointB (i j : ℕ) (h : i ≠ j) : Disjoint (blocks i).B (blocks j).B := by
  rcases lt_or_gt_of_ne h with h | h
  · exact blocks_disjointB h
  · exact (blocks_disjointB h).symm

noncomputable def globalPair : A ≃ B :=
  (unionEquiv (fun k => (blocks k).A) all_blocks_disjointA).symm |>.trans
    (Equiv.sigmaCongrRight fun k => (blocks k).pair) |>.trans
    (unionEquiv (fun k => (blocks k).B) all_blocks_disjointB)

theorem globalPair_square (a : A) :
    (Nat.dist a.val (globalPair a).val)^2 ≤ 25*a.val ∧
    (Nat.dist a.val (globalPair a).val)^2 ≤ 25*(globalPair a).val := by
  let w := (unionEquiv (fun k => (blocks k).A) all_blocks_disjointA).symm a
  have he : a.val = w.2.val := by
    have hh := congrArg Subtype.val
      ((unionEquiv (fun k => (blocks k).A) all_blocks_disjointA).apply_symm_apply a)
    rw [unionEquiv_val] at hh
    exact hh.symm
  have hb : (globalPair a).val = ((blocks w.1).pair w.2).val := rfl
  rw [he,hb]
  have hc := (blocks_valid w.1).close w.2
  have ha := (a_grid_bounds w.1 (blocks w.1).U w.2.val (blocks_valid w.1).boundU
    ((blocks_valid w.1).gridA w.2.property)).1
  have hbb := (b_grid_bounds w.1 (blocks w.1).V ((blocks w.1).pair w.2).val
    (blocks_valid w.1).boundV ((blocks_valid w.1).gridB ((blocks w.1).pair w.2).property)).1
  have hd : Nat.dist w.2.val ((blocks w.1).pair w.2).val ≤ 5*p w.1 := by
    unfold Nat.dist
    omega
  have hd2 := Nat.pow_le_pow_left hd 2
  constructor <;> nlinarith only [hd2,ha,hbb]

theorem nth_crossing {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (e : S ≃ T) (i : ℕ) :
    ∃ a : S, a.val ≤ Nat.nth (· ∈ S) i ∧ Nat.nth (· ∈ T) i ≤ (e a).val := by
  classical
  let X := (range (Nat.nth (· ∈ S) i+1)).filter (· ∈ S)
  let Y := (range (Nat.nth (· ∈ T) i)).filter (· ∈ T)
  have hX : X.card = i+1 := by
    simpa only [X, Nat.count_eq_card_filter_range] using
      Nat.count_nth_succ_of_infinite (p := (· ∈ S)) hS i
  have hY : Y.card = i := by
    simpa only [Y, Nat.count_eq_card_filter_range] using
      Nat.count_nth_of_infinite (p := (· ∈ T)) hT i
  by_contra hn
  have hlow : ∀ a : S, a.val ≤ Nat.nth (· ∈ S) i → (e a).val < Nat.nth (· ∈ T) i := by
    intro a ha
    by_contra hh
    exact hn ⟨a,ha,by omega⟩
  let f : ℕ → ℕ := fun a => if h : a ∈ S then (e ⟨a,h⟩).val else 0
  have hc : X.card ≤ Y.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨har,haS⟩ := mem_filter.mp ha
      have ha' : a ≤ Nat.nth (· ∈ S) i := by have := mem_range.mp har; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by simpa [f,haS] using hlow ⟨a,haS⟩ ha'),
        by simp only [f,dif_pos haS]; exact (e ⟨a,haS⟩).property⟩
    · intro a ha b hb he
      have haS := (mem_filter.mp ha).2
      have hbS := (mem_filter.mp hb).2
      have he' : e ⟨a,haS⟩ = e ⟨b,hbS⟩ := by
        apply Subtype.ext
        simpa only [f,dif_pos haS,dif_pos hbS] using he
      exact congrArg Subtype.val (e.injective he')
  omega

theorem ordered_square (i : ℕ) :
    (Nat.dist (Nat.nth (· ∈ A) i) (Nat.nth (· ∈ B) i))^2 ≤
      25*Nat.nth (· ∈ B) i := by
  let a := Nat.nth (· ∈ A) i
  let b := Nat.nth (· ∈ B) i
  by_cases hab : a ≤ b
  · obtain ⟨x,hxa,hby⟩ := nth_crossing A_infinite B_infinite globalPair i
    have hs := (globalPair_square x).1
    have hxy : x.val ≤ (globalPair x).val := by omega
    have hd : b-a ≤ (globalPair x).val-x.val := by omega
    rw [Nat.dist_eq_sub_of_le hab, Nat.dist_eq_sub_of_le hxy] at *
    have hpow := Nat.pow_le_pow_left hd 2
    change (b-a)^2 ≤ 25*b
    nlinarith only [hpow,hs,hxa,hab]
  · obtain ⟨y,hyb,hax⟩ := nth_crossing B_infinite A_infinite globalPair.symm i
    have hs := (globalPair_square (globalPair.symm y)).2
    rw [globalPair.apply_symm_apply] at hs
    have hxy : y.val ≤ (globalPair.symm y).val := by omega
    have hd : a-b ≤ (globalPair.symm y).val-y.val := by omega
    rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt (Nat.lt_of_not_ge hab))]
    rw [Nat.dist_eq_sub_of_le_right hxy] at hs
    have hpow := Nat.pow_le_pow_left hd 2
    change (a-b)^2 ≤ 25*b
    nlinarith only [hpow,hs,hyb]

/- Section Asymptotics -/

open Filter Topology
attribute [local instance] Classical.propDecidable

theorem cast_nat_dist (a b : ℕ) : |(a : ℝ)-(b : ℝ)| = (Nat.dist a b : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

theorem ratio_from_square_bound (a b : ℕ → ℕ)
    (hb : ∀ i, 0 < b i) (hge : ∀ i, i ≤ b i)
    (hsq : ∀ i, (Nat.dist (a i) (b i))^2 ≤ 25*b i) :
    Tendsto (fun i => (a i : ℝ)/(b i : ℝ)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (25/(ε^2))
  refine ⟨N,fun i hi => ?_⟩
  have hbp : (0 : ℝ) < b i := by exact_mod_cast hb i
  have hbi : (N : ℝ) ≤ b i := by exact_mod_cast hi.trans (hge i)
  have heps2 : 0 < ε^2 := sq_pos_of_pos hε
  have hlarge : 25 < ε^2*(b i : ℝ) := by
    have hh := (div_lt_iff₀ heps2).mp hN
    have hh' := mul_le_mul_of_nonneg_left hbi heps2.le
    nlinarith only [hh,hh']
  have hsq' : (Nat.dist (a i) (b i) : ℝ)^2 ≤ 25*(b i : ℝ) := by exact_mod_cast hsq i
  have hstrict : (Nat.dist (a i) (b i) : ℝ)^2 < (ε*(b i : ℝ))^2 := by
    have hh := mul_lt_mul_of_pos_right hlarge hbp
    nlinarith only [hsq',hh]
  have hless : (Nat.dist (a i) (b i) : ℝ) < ε*(b i : ℝ) := by
    have hpos := mul_pos hε hbp
    nlinarith only [hstrict,hpos]
  rw [Real.dist_eq]
  calc
    |(a i : ℝ)/(b i : ℝ)-1| = |((a i : ℝ)-(b i : ℝ))/(b i : ℝ)| := by
      congr 1
      field_simp
    _ = |(a i : ℝ)-(b i : ℝ)|/(b i : ℝ) := by
      rw [abs_div,abs_of_pos hbp]
    _ = (Nat.dist (a i) (b i) : ℝ)/(b i : ℝ) := by rw [cast_nat_dist]
    _ < ε := (div_lt_iff₀ hbp).mpr hless

theorem rank_ratio_tendsto :
    Tendsto (fun i => (Nat.nth (· ∈ A) i : ℝ)/(Nat.nth (· ∈ B) i : ℝ)) atTop (𝓝 1) := by
  apply ratio_from_square_bound
  · intro i
    exact B_positive (Nat.nth_mem_of_infinite B_infinite i)
  · exact (Nat.nth_strictMono B_infinite).id_le
  · exact ordered_square

open Set Filter Pointwise Topology AdditiveCombinatorics Finset
attribute [local instance] Classical.propDecidable

theorem convolution_eq_card (S T : Set ℕ) (n : ℕ) :
    (((𝟙_S ∗ 𝟙_T) : ℕ → ℕ) n) = (representations S T n).card := by
  classical
  have hsum : (((𝟙_S ∗ 𝟙_T) : ℕ → ℕ) n) =
      ((antidiagonal n).filter fun p => p.1 ∈ S ∧ p.2 ∈ T).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro p hp
    by_cases ha : p.1 ∈ S <;> by_cases hb : p.2 ∈ T <;>
      simp [Set.indicatorOne,Set.indicator,ha,hb]
  have he : ((antidiagonal n).filter fun p => p.1 ∈ S ∧ p.2 ∈ T) =
      (representations S T n).image (fun a => (a,n-a)) := by
    ext z
    rcases z with ⟨a,b⟩
    constructor
    · intro hz
      obtain ⟨hab,ha,hb⟩ := mem_filter.mp hz
      have hs : a+b = n := mem_antidiagonal.mp hab
      have hbn : b = n-a := by omega
      refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,?_⟩,?_⟩
      · simpa [← hbn] using hb
      · exact Prod.ext rfl (by omega)
    · rintro hz
      obtain ⟨x,hx,heq⟩ := mem_image.mp hz
      have hxa : x = a := congrArg Prod.fst heq
      have hxb : n-x = b := congrArg Prod.snd heq
      obtain ⟨hxn,hxS,hxT⟩ := mem_filter.mp hx
      have hxn' := mem_range.mp hxn
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega),by simpa [hxa] using hxS,
        by simpa [hxb] using hxT⟩
  rw [hsum,he,card_image_iff.mpr]
  intro a _ b _ hab
  exact congrArg Prod.fst hab

theorem convolution_bound (n : ℕ) : (((𝟙_A ∗ 𝟙_B) : ℕ → ℕ) n) ≤ 47005 := by
  rw [convolution_eq_card]
  exact representations_bound n

theorem coverage_eventually : ∀ᶠ n in atTop, n ∈ A+B := by
  filter_upwards [eventually_ge_atTop 16384] with n hn
  obtain ⟨a,ha,b,hb,he⟩ := cofinite_coverage n hn
  exact Set.mem_add.mpr ⟨a,ha,b,hb,he⟩

theorem convolution_limsup_bound :
    limsup (fun n => (↑(((𝟙_A ∗ 𝟙_B) : ℕ → ℕ) n) : ℕ∞)) atTop ≤ 47005 := by
  apply limsup_le_of_le (by isBoundedDefault)
  exact Eventually.of_forall fun n => by exact_mod_cast convolution_bound n

theorem erdos_1145_false : ¬ Erdos1145Prop := by
  intro h
  have he := h A_infinite B_infinite rank_ratio_tendsto coverage_eventually
  have hb := convolution_limsup_bound
  rw [he] at hb
  exact (by simp : ¬(⊤ : ℕ∞) ≤ 47005) hb
end Erdos1145.Disproof
end

@[expose] public section

namespace Erdos1145

open Set Filter Pointwise Topology AdditiveCombinatorics

/--
Let $A=\{1\leq a_1 < a_2 < \cdots\}$ and $B=\{1\leq b_1 < b_2 < \cdots\}$ be sets of integers with
$a_n/b_n\to 1$.

If $A+B$ contains all sufficiently large positive integers then is it true that
$\limsup 1_A\ast 1_B(n)=\infty$?

A conjecture of Erdős and Sárközy, **disproved** by Howe, Huffman, Kohlmeyer, and Kruer.
-/
@[category research solved, question, AMS 5]
theorem erdos_1145 : ¬ Erdos1145Prop :=
  Disproof.erdos_1145_false

/--
A stronger form of [erdosproblems.com/28].
-/
@[category test, AMS 11]
theorem erdos_1145.test_implies_erdos_28 : Erdos1145Prop → type_of% Erdos28.erdos_28 := by
  delta sumRep
  intro h1145 s hs
  rcases hs.exists_le with ⟨m, hm⟩
  by_cases hfin : s.Finite
  · exact absurd hs (hfin.add hfin).infinite_compl
  · have hinf : s.Infinite := hfin
    refine h1145 hinf hinf ?_ ?_
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [div_self]
      exact mod_cast Nat.pos_iff_ne_zero.mp <|
        lt_of_lt_of_le hn (Nat.nth_strictMono hinf).le_apply
    · filter_upwards [Filter.eventually_gt_atTop m] with n hn
      by_contra hns
      exact not_le_of_gt hn (hm n hns)

end Erdos1145
