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
# Least numbers with a given number of partitions into four nonzero tetrahedral numbers

The $x$-th tetrahedral number is $T(x) = x(x+1)(x+2)/6$. The term $a(n)$ is the least
$k \ge 4$ that has exactly $n$ partitions into four nonzero tetrahedral numbers, or $-1$ if
there is no such $k$. Partitions count nondecreasing tuples of indices.

*References:*
- [A404027](https://oeis.org/A404027)
- [A000292](https://oeis.org/A000292)
- [A341775](https://oeis.org/A341775)
-/

@[expose] public section

namespace OeisA404027

/-- The tetrahedral numbers $T(x) = x(x+1)(x+2)/6$. -/
def tetrahedral (x : ℕ) : ℕ :=
  x * (x + 1) * (x + 2) / 6

/-- The nondecreasing tuples $(w, x, y, z)$ of positive integers with
$T(w) + T(x) + T(y) + T(z) = k$. Every entry is at most $k$, since $T(x) \ge x$. -/
def partitions (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).filter
    fun (w, x, y, z) =>
      w ≤ x ∧ x ≤ y ∧ y ≤ z ∧
        tetrahedral w + tetrahedral x + tetrahedral y + tetrahedral z = k

/-- $r(k)$, the number of partitions of $k$ into four nonzero tetrahedral numbers. -/
def r (k : ℕ) : ℕ :=
  (partitions k).card

@[category API, AMS 5 11]
private lemma tetrahedral_mono : Monotone tetrahedral := by
  intro x y h
  unfold tetrahedral
  apply Nat.div_le_div_right
  gcongr

@[category API, AMS 5 11]
private lemma le_tetrahedral (x : ℕ) : x ≤ tetrahedral x := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    unfold tetrahedral
    apply (Nat.le_div_iff_mul_le (by decide)).2
    have h : 6 ≤ (n + 3 + 1) * (n + 3 + 2) := by nlinarith
    calc
      (n + 3) * 6 ≤ (n + 3) * ((n + 3 + 1) * (n + 3 + 2)) :=
        Nat.mul_le_mul_left _ h
      _ = (n + 3) * (n + 3 + 1) * (n + 3 + 2) := by ring

@[category API, AMS 5 11]
private lemma mem_partitions {k w x y z : ℕ} :
    (w, x, y, z) ∈ partitions k ↔
      1 ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧
        tetrahedral w + tetrahedral x + tetrahedral y + tetrahedral z = k := by
  simp only [partitions, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have := le_tetrahedral w
  have := le_tetrahedral x
  have := le_tetrahedral y
  have := le_tetrahedral z
  omega

private def smallIndices (B k : ℕ) : List ℕ :=
  (List.range' 1 B).filter fun x => tetrahedral x ≤ k

private def enumerate (B k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let xs := smallIndices B k
  xs.flatMap fun w =>
    xs.flatMap fun x =>
      if w ≤ x ∧ tetrahedral w + tetrahedral x ≤ k then
        xs.flatMap fun y =>
          if x ≤ y ∧ tetrahedral w + tetrahedral x + tetrahedral y ≤ k then
            (xs.filter fun z =>
              y ≤ z ∧ tetrahedral w + tetrahedral x + tetrahedral y + tetrahedral z = k).map
                fun z => (w, x, y, z)
          else []
      else []

@[category API, AMS 5 11]
private lemma partitions_subset (k B : ℕ) (hB : k < tetrahedral (B + 1)) :
    partitions k ⊆ (enumerate B k).toFinset := by
  rintro ⟨w, x, y, z⟩ hp
  rw [mem_partitions] at hp
  obtain ⟨hw, hwx, hxy, hyz, hs⟩ := hp
  have small : ∀ v : ℕ, 1 ≤ v → tetrahedral v ≤ k → v ∈ smallIndices B k := by
    intro v hv ht
    have hb : v ≤ B := by
      by_contra h
      have := tetrahedral_mono (show B + 1 ≤ v by omega)
      omega
    simp only [smallIndices, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    omega
  have mw := small w hw (by omega)
  have mx := small x (by omega) (by omega)
  have my := small y (by omega) (by omega)
  have mz := small z (by omega) (by omega)
  simp only [List.mem_toFinset, enumerate]
  apply List.mem_flatMap.mpr
  refine ⟨w, mw, List.mem_flatMap.mpr ⟨x, mx, ?_⟩⟩
  rw [ite_eq_left (show w ≤ x ∧ tetrahedral w + tetrahedral x ≤ k by omega)]
  apply List.mem_flatMap.mpr
  refine ⟨y, my, ?_⟩
  rw [ite_eq_left (show x ≤ y ∧
    tetrahedral w + tetrahedral x + tetrahedral y ≤ k by omega)]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨z, ⟨mz, hyz, hs⟩, rfl⟩

@[category API, AMS 5 11]
private lemma r_eq_of_enumerate {k B : ℕ} (L : List (ℕ × ℕ × ℕ × ℕ))
    (hB : k < tetrahedral (B + 1))
    (h1 : ∀ p ∈ enumerate B k, p ∈ L)
    (h2 : ∀ p ∈ L, p ∈ partitions k)
    (h3 : L.Nodup) : r k = L.length := by
  have he : partitions k = L.toFinset := by
    ext p
    constructor
    · intro hp
      exact List.mem_toFinset.mpr (h1 p (List.mem_toFinset.mp (partitions_subset k B hB hp)))
    · intro hp
      exact h2 p (List.mem_toFinset.mp hp)
  rw [r, he, List.toFinset_card_of_nodup h3]



open scoped Classical in
/-- The least $k \ge 4$ having exactly $n$ partitions into four nonzero tetrahedral numbers,
or $-1$ if there is no such $k$. -/
noncomputable def a (n : ℕ) : ℤ :=
  if ∃ k : ℕ, 4 ≤ k ∧ r k = n then
    Int.ofNat (sInf ({k : ℕ | 4 ≤ k ∧ r k = n} : Set ℕ))
  else -1

@[category API, AMS 5 11]
private lemma a_eq_of_least {n k : ℕ} (hk : 4 ≤ k) (hr : r k = n)
    (hmin : ∀ m : ℕ, 4 ≤ m → m < k → r m ≠ n) : a n = k := by
  have hex : ∃ k : ℕ, 4 ≤ k ∧ r k = n := ⟨k, hk, hr⟩
  have hleast : sInf {m : ℕ | 4 ≤ m ∧ r m = n} = k := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hk, hr⟩
    · have hm := Nat.sInf_mem (s := {m : ℕ | 4 ≤ m ∧ r m = n}) ⟨k, hk, hr⟩
      by_contra h
      exact hmin _ hm.1 (by omega) hm.2
  simp [a, hex, hleast]

@[category API, AMS 5 11]
private lemma check_list {k : ℕ} (L : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧
      tetrahedral p.1 + tetrahedral p.2.1 + tetrahedral p.2.2.1 +
        tetrahedral p.2.2.2 = k) :
    ∀ p ∈ L, p ∈ partitions k := by
  intro p hp
  exact mem_partitions.mpr (h p hp)

@[category API, AMS 5 11]
private lemma r_small (k : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hk : k ≤ 13)
    (h1 : ∀ p ∈ enumerate 3 k, p ∈ L)
    (h2 : ∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧
      tetrahedral p.1 + tetrahedral p.2.1 + tetrahedral p.2.2.1 +
        tetrahedral p.2.2.2 = k)
    (h3 : L.Nodup) : r k = L.length :=
  r_eq_of_enumerate L (lt_of_le_of_lt hk (by decide)) h1 (check_list L h2) h3

@[category test, AMS 5 11]
private lemma r_4 : r 4 = 1 :=
  r_small 4 [(1, 1, 1, 1)] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_5 : r 5 = 0 :=
  r_small 5 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_6 : r 6 = 0 :=
  r_small 6 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_7 : r 7 = 1 :=
  r_small 7 [(1, 1, 1, 2)] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_8 : r 8 = 0 :=
  r_small 8 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_9 : r 9 = 0 :=
  r_small 9 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_10 : r 10 = 1 :=
  r_small 10 [(1, 1, 2, 2)] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_11 : r 11 = 0 :=
  r_small 11 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_12 : r 12 = 0 :=
  r_small 12 [] (by decide) (by decide +kernel) (by decide) (by decide)
@[category test, AMS 5 11]
private lemma r_13 : r 13 = 2 :=
  r_small 13 [(1, 1, 1, 3), (1, 2, 2, 2)] (by decide) (by decide +kernel) (by decide)
    (by decide)

/-- $5$ is the least number at least $4$ with no such partition. -/
@[category test, AMS 5 11]
theorem a_0 : a 0 = 5 := by
  apply a_eq_of_least (k := 5) (by decide) r_5
  intro m hm hm'
  interval_cases m
  simp [r_4]

/-- $4 = 1 + 1 + 1 + 1$ is the least number with exactly one such partition. -/
@[category test, AMS 5 11]
theorem a_1 : a 1 = 4 := by
  apply a_eq_of_least (k := 4) (by decide) r_4
  intro m hm hm'
  omega

/-- $13$ is the least number with exactly two such partitions. -/
@[category test, AMS 5 11]
theorem a_2 : a 2 = 13 := by
  apply a_eq_of_least (k := 13) (by decide) r_13
  intro m hm hm'
  interval_cases m <;> simp [r_4, r_5, r_6, r_7, r_8, r_9, r_10, r_11, r_12]

/-- $16$ has exactly two partitions into four nonzero tetrahedral numbers. -/
@[category test, AMS 5 11]
theorem r_16 : r 16 = 2 :=
  r_eq_of_enumerate (B := 3) [(1, 1, 2, 3), (2, 2, 2, 2)] (by decide)
    (by decide +kernel) (check_list _ (by decide)) (by decide)

/-- The three partitions of $90$ listed in the OEIS entry are valid. -/
@[category test, AMS 5 11]
theorem partitions_90_examples :
    (1, 1, 2, 7) ∈ partitions 90 ∧ (2, 3, 4, 6) ∈ partitions 90 ∧
      (3, 3, 5, 5) ∈ partitions 90 := by
  simp only [mem_partitions]
  decide

/--
"Conjecture: a(n) > 0 for all n." — Robert Israel, [A404027].
-/
@[category research open, AMS 5 11]
theorem conjecture : ∀ n : ℕ, 0 < a n := by
  sorry

end OeisA404027
