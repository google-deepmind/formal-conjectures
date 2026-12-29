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
# Pollock's (tetrahedral numbers) conjecture

Every positive integer is the sum of at most 5 tetrahedral numbers.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Pollock%27s_conjectures)
- [A797](https://oeis.org/A797)
- L. E. Dickson, *History of the Theory of Numbers, Vol. II: Diophantine Analysis*, Dover (2005), pp. 22–23
- Frederick Pollock, *On the extension of the principle of Fermat's theorem on the polygonal numbers to the higher order of series whose ultimate differences are constant*, Abstracts of the Papers Communicated to the Royal Society of London **5** (1850), 922–924
- H. E. Salzer and N. Levine, *Table of integers not exceeding 100000 that are not expressible as the sum of four tetrahedral numbers*, Math. Comp. **12** (1958), 141–144
- [MathWorld: Pollock's Conjecture](https://mathworld.wolfram.com/PollocksConjecture.html)
-/

@[expose] public section

namespace PollocksConjecture

open scoped BigOperators

/-  ## Definitions -/

/-- The $n$-th tetrahedral number: $T_n = \frac{n(n+1)(n+2)}{6}$. -/
def tetrahedral (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2) / 6

/-  ## Auxiliary definition -/

/-- The set of natural numbers that are **not** a sum of $4$ tetrahedral numbers. -/
def NotSumOfFourTetrahedral : Set ℕ :=
  {N : ℕ | ∀ f : Fin 4 → ℕ, N ≠ ∑ i, tetrahedral (f i)}

/-  ## Statements -/

/--
Pollock's (tetrahedral numbers) conjecture:
every integer is the sum of at most $5$ tetrahedral numbers.
-/
@[category research open, AMS 11]
theorem pollock_tetrahedral (N : ℕ) :
    ∃ f : Fin 5 → ℕ, N = ∑ i, tetrahedral (f i) := by
  sorry

/--
Salzer–Levine strengthening (as stated on Wikipedia/OEIS):
there are exactly $241$ integers that are not a sum of $4$ tetrahedral numbers, and the largest is $343867$.
-/
@[category research open, AMS 11]
theorem pollock_tetrahedral.salzer_levine :
    IsGreatest NotSumOfFourTetrahedral 343867 := by
  sorry

section NcardExceptionsProof

private def maskBound : ℕ := 2 ^ 343868 - 1

private def stepTree : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, lo, len =>
    if len == 1 then Nat.land (Nat.shiftLeft m (tetrahedral lo)) maskBound else 0
  | fuel + 1, m, lo, len =>
    if len == 0 then 0
    else if len == 1 then Nat.land (Nat.shiftLeft m (tetrahedral lo)) maskBound
    else
      let half := len / 2
      Nat.lor (stepTree fuel m lo half) (stepTree fuel m (lo + half) (len - half))

private def step (m : ℕ) : ℕ := stepTree 7 m 0 127

private def mask1 : ℕ := step 1
private def mask2 : ℕ := step mask1
private def mask3 : ℕ := step mask2
private def mask4 : ℕ := step mask3

private def exceptionsList : List ℕ :=
  [17, 27, 33, 52, 73, 82, 83, 103, 107, 137, 153, 162, 217, 219, 227, 237, 247, 258, 268, 271,
   282, 283, 302, 303, 313, 358, 383, 432, 437, 443, 447, 502, 548, 557, 558, 647, 662, 667, 709,
   713, 718, 722, 842, 863, 898, 953, 1007, 1117, 1118, 1153, 1227, 1233, 1243, 1314, 1382, 1402,
   1468, 1478, 1513, 1523, 1578, 1612, 1622, 1658, 1678, 1693, 1731, 1738, 1742, 1758, 1767, 1803,
   1858, 1907, 1923, 1933, 2037, 2053, 2172, 2198, 2217, 2218, 2251, 2253, 2327, 2372, 2382, 2417,
   2437, 2457, 2537, 2538, 2578, 2687, 2818, 2858, 2898, 2973, 3138, 3142, 3183, 3218, 3263, 3463,
   3512, 3887, 4003, 4307, 4317, 4563, 4832, 4923, 5013, 5142, 5238, 5283, 5483, 5508, 5538, 5563,
   5618, 5647, 5707, 6022, 6057, 6067, 6186, 6213, 6263, 6343, 6462, 6863, 7067, 7278, 7377, 7387,
   7423, 7497, 7542, 7662, 7793, 7873, 8223, 8307, 8322, 8973, 9063, 9488, 9687, 9753, 9772, 9973,
   10397, 10467, 10532, 10633, 10852, 11237, 11302, 11737, 11962, 12247, 12547, 12722, 12777,
   12843, 12858, 13127, 13393, 13822, 14492, 15122, 15483, 15867, 16097, 16538, 16637, 16742,
   17253, 17683, 17813, 17893, 18573, 18782, 19168, 19277, 20918, 21523, 22618, 22657, 23677,
   24237, 24317, 24338, 25447, 25723, 26007, 27858, 28617, 28847, 29157, 29487, 29938, 30298,
   31973, 33183, 36262, 36913, 37798, 38453, 38707, 38807, 39693, 39913, 41278, 41322, 41433,
   44833, 47627, 48043, 56467, 56842, 58613, 59077, 62158, 64752, 65253, 65567, 71157, 74687,
   78003, 78787, 83603, 84023, 85993, 91128, 106277, 113062, 134038, 148437, 343867]

private def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft 1 x) (listMask xs)

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

@[category API, AMS 11]
private lemma mem_gt_of_isStrictSorted :
    ∀ {a : ℕ} {l : List ℕ}, isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, h => nomatch h
  | a, b :: rest, hs, x, hx => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs.1
    · exact lt_trans hs.1 (mem_gt_of_isStrictSorted hs.2 x hx')

@[category API, AMS 11]
private lemma nodup_of_isStrictSorted :
    ∀ {l : List ℕ}, isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hs => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro ha
      exact lt_irrefl a (mem_gt_of_isStrictSorted hs a ha)
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b rest' =>
        simp only [isStrictSorted, Bool.and_eq_true] at hs
        exact nodup_of_isStrictSorted hs.2

@[category API, AMS 11]
private lemma testBit_nat_lor (a b n : ℕ) :
    (Nat.lor a b).testBit n = (a.testBit n || b.testBit n) :=
  Nat.testBit_lor a b n

@[category API, AMS 11]
private lemma testBit_nat_land (a b n : ℕ) :
    (Nat.land a b).testBit n = (a.testBit n && b.testBit n) :=
  Nat.testBit_land a b n

@[category API, AMS 11]
private lemma testBit_nat_xor (a b n : ℕ) :
    (Nat.xor a b).testBit n = (a.testBit n ^^ b.testBit n) :=
  Nat.testBit_xor a b n

@[category API, AMS 11]
private lemma testBit_nat_shiftLeft (a s n : ℕ) :
    (Nat.shiftLeft a s).testBit n = (decide (s ≤ n) && a.testBit (n - s)) :=
  Nat.testBit_shiftLeft a

@[category API, AMS 11]
private lemma tetrahedral_mono : Monotone tetrahedral := by
  intro a b hab
  unfold tetrahedral
  exact Nat.div_le_div_right (by gcongr)

@[category API, AMS 11]
private lemma lt_127_of_tetrahedral_lt {k : ℕ} (h : tetrahedral k < 343868) : k < 127 := by
  by_contra hk
  have h1 : tetrahedral 127 ≤ tetrahedral k := tetrahedral_mono (by omega)
  have h2 : tetrahedral 127 = 349504 := by decide
  omega

@[category API, AMS 11]
private lemma testBit_maskBound {n : ℕ} (hn : n < 343868) : maskBound.testBit n = true := by
  unfold maskBound
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

@[category API, AMS 11]
private lemma testBit_one_iff (n : ℕ) : (1 : ℕ).testBit n = true ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ k => simp [Nat.testBit_succ]

@[category API, AMS 11]
private lemma testBit_listMask (l : List ℕ) (n : ℕ) :
    (listMask l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [listMask]
  | cons x xs ih =>
    simp only [listMask, testBit_nat_lor, Bool.or_eq_true, testBit_nat_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, testBit_one_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; omega
      · right; exact h
    · rintro (rfl | h)
      · left; exact ⟨le_rfl, Nat.sub_self n⟩
      · right; exact h

@[category API, AMS 11]
private lemma testBit_stepTree (fuel m lo len n : ℕ) (hfuel : len ≤ 2 ^ fuel) (hn : n < 343868) :
    (stepTree fuel m lo len).testBit n = true ↔
      ∃ k, lo ≤ k ∧ k < lo + len ∧ tetrahedral k ≤ n ∧ m.testBit (n - tetrahedral k) = true := by
  induction fuel generalizing lo len with
  | zero =>
    simp only [pow_zero] at hfuel
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfuel with rfl | rfl
    · simp only [stepTree, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_testBit, add_zero, false_iff, not_exists]
      rintro k ⟨hk1, hk2, _⟩; omega
    · simp only [stepTree, beq_self_eq_true, ↓reduceIte, testBit_nat_land, testBit_maskBound hn,
        Bool.and_true, testBit_nat_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨lo, le_rfl, by omega, h1, h2⟩
      · rintro ⟨k, h1, h2, h3, h4⟩
        have : k = lo := by omega
        subst this
        exact ⟨h3, h4⟩
  | succ fuel ih =>
    by_cases h0 : len = 0
    · subst h0
      simp only [stepTree, beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
        add_zero, false_iff, not_exists]
      rintro k ⟨hk1, hk2, _⟩; omega
    · by_cases h1 : len = 1
      · subst h1
        simp only [stepTree, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, testBit_nat_land, testBit_maskBound hn, Bool.and_true,
          testBit_nat_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro ⟨ha, hb⟩
          exact ⟨lo, le_rfl, by omega, ha, hb⟩
        · rintro ⟨k, ha, hb, hc, hd⟩
          have : k = lo := by omega
          subst this
          exact ⟨hc, hd⟩
      · have h0b : (len == 0) = false := beq_false_of_ne h0
        have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [stepTree, h0b, h1b, Bool.false_eq_true, ↓reduceIte, testBit_nat_lor,
          Bool.or_eq_true]
        have hhalf1 : len / 2 ≤ 2 ^ fuel := by
          have : len ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hfuel
          omega
        have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by
          have : len ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hfuel
          omega
        rw [ih lo (len / 2) hhalf1, ih (lo + len / 2) (len - len / 2) hhalf2]
        constructor
        · rintro (⟨k, hk1, hk2, hk3, hk4⟩ | ⟨k, hk1, hk2, hk3, hk4⟩)
          · exact ⟨k, hk1, by omega, hk3, hk4⟩
          · exact ⟨k, by omega, by omega, hk3, hk4⟩
        · rintro ⟨k, hk1, hk2, hk3, hk4⟩
          by_cases hk : k < lo + len / 2
          · left; exact ⟨k, hk1, hk, hk3, hk4⟩
          · right; exact ⟨k, by omega, by omega, hk3, hk4⟩

@[category API, AMS 11]
private lemma testBit_step (m n : ℕ) (hn : n < 343868) :
    (step m).testBit n = true ↔
      ∃ k < 127, tetrahedral k ≤ n ∧ m.testBit (n - tetrahedral k) = true := by
  unfold step
  rw [testBit_stepTree 7 m 0 127 n (by decide) hn]
  simp

@[category API, AMS 11]
private lemma testBit_mask4 {n : ℕ} (hn : n < 343868) :
    mask4.testBit n = true ↔ ∃ f : Fin 4 → ℕ, n = ∑ i, tetrahedral (f i) := by
  unfold mask4 mask3 mask2 mask1
  rw [testBit_step _ n hn]
  constructor
  · rintro ⟨k0, _, hk0, h1⟩
    rw [testBit_step _ _ (by omega)] at h1
    rcases h1 with ⟨k1, _, hk1, h2⟩
    rw [testBit_step _ _ (by omega)] at h2
    rcases h2 with ⟨k2, _, hk2, h3⟩
    rw [testBit_step _ _ (by omega)] at h3
    rcases h3 with ⟨k3, _, hk3, h4⟩
    rw [testBit_one_iff] at h4
    refine ⟨![k0, k1, k2, k3], ?_⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · rintro ⟨f, hf⟩
    have hsum : n = tetrahedral (f 0) + tetrahedral (f 1) + tetrahedral (f 2) + tetrahedral (f 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using hf
    refine ⟨f 0, lt_127_of_tetrahedral_lt (by omega), by omega, ?_⟩
    rw [testBit_step _ _ (by omega)]
    refine ⟨f 1, lt_127_of_tetrahedral_lt (by omega), by omega, ?_⟩
    rw [testBit_step _ _ (by omega)]
    refine ⟨f 2, lt_127_of_tetrahedral_lt (by omega), by omega, ?_⟩
    rw [testBit_step _ _ (by omega)]
    refine ⟨f 3, lt_127_of_tetrahedral_lt (by omega), by omega, ?_⟩
    rw [testBit_one_iff]
    omega

set_option exponentiation.threshold 500000 in
@[category API, AMS 11]
private lemma mask4_eq : mask4 = Nat.xor maskBound (listMask exceptionsList) := by rfl

set_option maxRecDepth 2000 in
@[category API, AMS 11]
private lemma exceptionsList_all_le : exceptionsList.all (fun x => decide (x ≤ 343867)) = true := by
  rfl

@[category API, AMS 11]
private lemma exceptionsList_le : ∀ x ∈ exceptionsList, x ≤ 343867 := by
  intro x hx
  have h := List.all_eq_true.mp exceptionsList_all_le x hx
  exact of_decide_eq_true h

set_option maxRecDepth 2000 in
@[category API, AMS 11]
private lemma exceptionsList_sorted : isStrictSorted exceptionsList = true := by rfl

@[category API, AMS 11]
private lemma exceptionsList_nodup : exceptionsList.Nodup :=
  nodup_of_isStrictSorted exceptionsList_sorted

@[category API, AMS 11]
private lemma exceptionsList_length : exceptionsList.length = 241 := by rfl

set_option maxRecDepth 2000 in
@[category API, AMS 11]
private lemma mem_exceptionsList_343867 : 343867 ∈ exceptionsList := by decide

@[category API, AMS 11]
private lemma exceptions_inter_eq :
    NotSumOfFourTetrahedral ∩ Set.Iic 343867 = (exceptionsList.toFinset : Set ℕ) := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨hn_not, hn_le⟩
    have hn_lt : n < 343868 := by omega
    have hbit : mask4.testBit n = false := by
      cases h : mask4.testBit n
      · rfl
      · exfalso
        obtain ⟨f, hf⟩ := (testBit_mask4 hn_lt).mp h
        exact hn_not f hf
    rw [mask4_eq, testBit_nat_xor, testBit_maskBound hn_lt] at hbit
    have hmem : (listMask exceptionsList).testBit n = true := by
      cases h : (listMask exceptionsList).testBit n <;> simp_all
    exact (testBit_listMask exceptionsList n).mp hmem
  · intro hn_mem
    have hn_le : n ≤ 343867 := exceptionsList_le n hn_mem
    have hn_lt : n < 343868 := by omega
    refine ⟨?_, hn_le⟩
    intro f hf
    have hbit : mask4.testBit n = true := (testBit_mask4 hn_lt).mpr ⟨f, hf⟩
    rw [mask4_eq, testBit_nat_xor, testBit_maskBound hn_lt,
      (testBit_listMask exceptionsList n).mpr hn_mem] at hbit
    simp at hbit

@[category API, AMS 11]
private lemma ncard_exceptions_le :
    (NotSumOfFourTetrahedral ∩ Set.Iic 343867).ncard = 241 := by
  rw [exceptions_inter_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup exceptionsList_nodup,
    exceptionsList_length]

@[category API, AMS 11]
private lemma mem_343867 : 343867 ∈ NotSumOfFourTetrahedral := by
  have h : 343867 ∈ NotSumOfFourTetrahedral ∩ Set.Iic 343867 := by
    rw [exceptions_inter_eq]
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr mem_exceptionsList_343867)
  exact h.1

end NcardExceptionsProof

/-- As stated on Wikipedia/OEIS (A797), the set of exceptions has cardinality $241$. -/
@[category textbook, AMS 11]
theorem pollock_tetrahedral.ncard_exceptions :
    type_of% pollock_tetrahedral.salzer_levine ↔
    NotSumOfFourTetrahedral.ncard = 241 := by
  constructor
  · intro h
    have hsub : NotSumOfFourTetrahedral ⊆ Set.Iic 343867 := fun x hx => h.2 hx
    rw [← Set.inter_eq_left.mpr hsub]
    exact ncard_exceptions_le
  · intro hcard
    have hfin : NotSumOfFourTetrahedral.Finite :=
      Set.finite_of_ncard_ne_zero (by omega)
    have heq : NotSumOfFourTetrahedral ∩ Set.Iic 343867 = NotSumOfFourTetrahedral :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [hcard, ncard_exceptions_le]) hfin
    refine ⟨mem_343867, fun x hx => ?_⟩
    have hx' : x ∈ NotSumOfFourTetrahedral ∩ Set.Iic 343867 := heq.symm ▸ hx
    exact hx'.2

end PollocksConjecture
