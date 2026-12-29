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

/-!
# Erdős Problem 321

*Reference:* [erdosproblems.com/321](https://www.erdosproblems.com/321)

S. Bettin, L. Grenié, G. Molteni and C. Sanna, *A lower bound for the number of Egyptian
fractions*, [§2, Lemmas 1–2](https://arxiv.org/html/2509.10030#S2).
-/

@[expose] public section

open Filter Real

open scoped Finset

namespace Erdos321

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$.
-/
noncomputable def R (N : ℕ) : ℕ :=
  sSup { #A | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : Set.InjOn (fun (S : Finset ℕ) ↦ ∑ n ∈ S, (1 : ℚ) / n) A.powerset) }

def erdos_321.answer (N : ℕ) : ℕ := sorry

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. What is $R(N)$?
-/
@[category research open, question value, AMS 11]
theorem erdos_321 (N : ℕ) :
    R N = erdos_321.answer N := by
  sorry

/-
Formalisation note: it's possible that solution to `erdos_321` needs to be
expressed asymptotically. To handle this we include `IsTheta`, `IsBigO`
and `IsLittleO` variants below. Since a solution is not known this necessitates
the use of an `answer` definition left as `sorry`. Trivial or sub-optimal solutions
will therefore exist to the asymptotic formalisations. A true solution to
the asymptotic variants should have a degree of optimality or non-triviality to it.
-/

def erdos_321.variants.isTheta.answer : ℕ → ℝ := sorry

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums
$\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. What is $\Theta(R(N))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_321.variants.isTheta :
    (fun N ↦ (R N : ℝ)) =Θ[atTop] erdos_321.variants.isTheta.answer := by
  sorry

def erdos_321.variants.isBigO.answer : ℕ → ℝ := sorry

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums $\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. Find the simplest $g(N)$ such that $R(N) = O(g(N))$.
-/
@[category research open, question value, AMS 11]
theorem erdos_321.variants.isBigO :
    (fun N ↦ (R N : ℝ)) =O[atTop] erdos_321.variants.isBigO.answer := by
  sorry

def erdos_321.variants.isLittleO.answer : ℕ → ℝ := sorry

/--
Let $R(N)$ be the size of the largest $A\subseteq\{1, ..., N\}$ such that all sums $\sum_{n\in S} \frac{1}{n}$ are distinct for $S\subseteq A$. Find the simplest $g(N)$ such that $R(N) = o(g(N))$.
-/
@[category research open, question value, AMS 11]
theorem erdos_321.variants.isLittleO :
    (fun N ↦ (R N : ℝ)) =o[atTop] erdos_321.variants.isLittleO.answer := by
  sorry

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
\frac{N}{\log N} \prod_{i=3}^{k} \log_i N \le R(N),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

Since `Real.log` is defined on all of $\mathbb{R}$, the condition $\log_k N \ge k$ is
formalised together with $\log_i N \ge 1$ for all $i < k$; for the genuine iterated
logarithm the latter follows from the former, and it ensures that every intermediate iterate
is positive.

[BlEr75] Bleicher, M. N. and Erdős, P., _The number of distinct subsums of $\sum_{1}^{N}\,1/i$_. Math. Comp. (1975), 29-42.
[BlEr76b] Bleicher, Michael N. and Erdős, Paul, _Denominators of Egyptian fractions. II_. Illinois J. Math. (1976), 598-613.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.lower (N k : ℕ) (hk : 4 ≤ k) (hpos : ∀ i < k, 1 ≤ log^[i] N)
    (hkN : k ≤ log^[k] N) :
    N / log N * ∏ i ∈ Finset.Icc 3 k, (log^[i] N) ≤ R N := by
  sorry

/--
Let $R(N)$ be the maximal such size. Results of Bleicher and Erdős from [BlEr75] and [BlEr76b] imply that
$$
R(N) \le \frac{1}{\log 2} \log_r N \left( \frac{N}{\log N} \prod_{i=3}^{r} \log_i N \right),
$$
valid for any $k \ge 4$ with $\log_k N \ge k$ and any $r \ge 1$ with $\log_{2r} N \ge 1$. (In these bounds $\log_i n$ denotes the $i$-fold iterated logarithm.)

Since `Real.log` is defined on all of $\mathbb{R}$, the condition $\log_{2r} N \ge 1$ is
formalised as $\log_i N \ge 1$ for all $i \le 2r$, which is equivalent to it for the
genuine iterated logarithm and ensures that every intermediate iterate is positive.

[BlEr75] Bleicher, M. N. and Erdős, P., _The number of distinct subsums of $\sum_{1}^{N}\,1/i$_. Math. Comp. (1975), 29-42.
[BlEr76b] Bleicher, Michael N. and Erdős, Paul, _Denominators of Egyptian fractions. II_. Illinois J. Math. (1976), 598-613.
-/
@[category research solved, AMS 11]
theorem erdos_321.variants.upper (N r : ℕ) (hr : 1 ≤ r) (hrN : ∀ i ≤ 2 * r, 1 ≤ log^[i] N) :
    R N ≤ 1 / log 2 * log^[r] N * N / log N * ∏ i ∈ Finset.Icc 3 r, (log^[i] N) := by
  sorry

section

open Finset

/-- The rational numbers obtained as sums of reciprocals of subsets of $A$. -/
def reciprocalSubsums (A : Finset ℕ) : Finset ℚ :=
  A.powerset.image fun S : Finset ℕ ↦ ∑ n ∈ S, (1 : ℚ) / n

@[category API, AMS 11]
theorem reciprocalSubsums_mono : Monotone reciprocalSubsums :=
  fun _ _ h ↦ image_subset_image (powerset_mono.mpr h)

/-- Inserting a denominator adds the translate of the old reciprocal sums by its reciprocal. -/
@[category API, AMS 11]
theorem reciprocalSubsums_insert {k : ℕ} {A : Finset ℕ} (hk : k ∉ A) :
    reciprocalSubsums (insert k A) =
      reciprocalSubsums A ∪ (reciprocalSubsums A).image (fun x ↦ 1 / (k : ℚ) + x) := by
  simp only [reciprocalSubsums, powerset_insert, image_union, image_image]
  congr 1
  apply image_congr
  intro S hS
  exact sum_insert (notMem_of_mem_powerset_of_notMem hS hk)

/-- The number of distinct sums doubles exactly when the old sums and their translate
are disjoint. -/
@[category API, AMS 11]
theorem card_reciprocalSubsums_insert {k : ℕ} {A : Finset ℕ} (hk : k ∉ A) :
    #(reciprocalSubsums (insert k A)) = 2 * #(reciprocalSubsums A) ↔
      Disjoint (reciprocalSubsums A) ((reciprocalSubsums A).image (fun x ↦ 1 / (k : ℚ) + x)) := by
  have hcard := card_image_of_injective (reciprocalSubsums A)
    (show Function.Injective (fun x : ℚ ↦ 1 / (k : ℚ) + x) from fun _ _ h ↦ add_left_cancel h)
  rw [reciprocalSubsums_insert hk, ← card_union_eq_card_add_card, hcard, two_mul]

/-- The set $\mathcal U(N)$ of Bettin, Grenié, Molteni and Sanna. For these denominators $k$,
$1/k$ is not a difference of two reciprocal sums over smaller positive denominators. -/
def bgmsDenominators (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun k ↦
    let E := reciprocalSubsums (Ico 1 k)
    Disjoint E (E.image fun x ↦ 1 / (k : ℚ) + x)

/-- Lemma 1 of Bettin, Grenié, Molteni and Sanna. Membership in $\mathcal U(N)$ is equivalent
to doubling the number of distinct sums when $k$ becomes available. -/
@[category API, AMS 11]
theorem mem_bgmsDenominators_iff {k N : ℕ} (hk : k ∈ Icc 1 N) :
    k ∈ bgmsDenominators N ↔
      #(reciprocalSubsums (Icc 1 k)) = 2 * #(reciprocalSubsums (Ico 1 k)) := by
  have hI : Icc 1 k = insert k (Ico 1 k) := by
    ext i
    have := (mem_Icc.mp hk).1
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  rw [hI]
  simpa only [bgmsDenominators, mem_filter, hk, true_and] using
    (card_reciprocalSubsums_insert (A := Ico 1 k) (k := k) (by simp)).symm

/-- The reciprocals with denominators in $\mathcal U(N)$ have pairwise distinct subset sums. -/
@[category API, AMS 11]
theorem bgmsDenominators_injOn (N : ℕ) :
    Set.InjOn (fun S : Finset ℕ ↦ ∑ n ∈ S, (1 : ℚ) / n) (bgmsDenominators N).powerset := by
  have hcard (A : Finset ℕ) (hA : A ⊆ bgmsDenominators N) :
      #(reciprocalSubsums A) = 2 ^ #A := by
    induction A using Finset.induction_on_max with
    | empty => simp [reciprocalSubsums]
    | insert k A hlt ih =>
      have hk := (mem_filter.mp (hA (mem_insert_self k A))).2
      have hU := (subset_insert k A).trans hA
      have hI : A ⊆ Ico 1 k := fun j hj ↦
        mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp (hU hj)).1).1, hlt j hj⟩
      have hm := reciprocalSubsums_mono hI
      have hn : k ∉ A := fun h ↦ (lt_irrefl k) (hlt k h)
      have hd := hk.mono hm (image_subset_image hm)
      rw [(card_reciprocalSubsums_insert hn).mpr hd, ih hU, card_insert_of_notMem hn, pow_succ,
        Nat.mul_comm 2]
  apply injOn_of_card_image_eq
  exact (hcard _ Subset.rfl).trans (card_powerset _).symm

/-- Lemma 2 of Bettin, Grenié, Molteni and Sanna. Available denominators up to $N$ yield
at least $2^{|\mathcal U(N)|}$ distinct reciprocal sums. -/
@[category API, AMS 11]
theorem pow_card_bgmsDenominators_le (N : ℕ) :
    2 ^ #(bgmsDenominators N) ≤ #(reciprocalSubsums (Icc 1 N)) := by
  calc
    _ = #((bgmsDenominators N).powerset) := (card_powerset _).symm
    _ = #(reciprocalSubsums (bgmsDenominators N)) :=
      (card_image_of_injOn (bgmsDenominators_injOn N)).symm
    _ ≤ _ := card_le_card (reciprocalSubsums_mono (filter_subset _ _))

/-- The denominators $\mathcal U(N)$ give a lower bound for the extremum in Erdős Problem 321. -/
@[category API, AMS 11]
theorem card_bgmsDenominators_le_R (N : ℕ) : #(bgmsDenominators N) ≤ R N := by
  unfold R
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    simpa using card_le_card hA
  · exact ⟨bgmsDenominators N, filter_subset _ _, bgmsDenominators_injOn N, rfl⟩

/-- The first reciprocal-sum collision occurs at $N=6$, since $1/2=1/3+1/6$.
The first five denominators still give distinct sums. -/
@[category API, AMS 11]
theorem R_six : R 6 = 5 := by
  have hsub : bgmsDenominators 5 ⊆ bgmsDenominators 6 :=
    filter_subset_filter _ (Icc_subset_Icc_right (by decide : 5 ≤ 6))
  have hcard : 5 = #(bgmsDenominators 5) := by decide +kernel
  refine le_antisymm ?_ (hcard.le.trans ((card_le_card hsub).trans (card_bgmsDenominators_le_R 6)))
  unfold R
  apply csSup_le
  · exact ⟨0, ∅, empty_subset _, by simp, rfl⟩
  · rintro _ ⟨A, hA, hinj, rfl⟩
    by_contra! h
    have hI : #(Icc 1 6 : Finset ℕ) = 6 := by decide
    obtain rfl := eq_of_subset_of_card_le hA (by omega)
    have heq : ({2} : Finset ℕ) = {3, 6} := hinj (by decide) (by decide) (by norm_num)
    exact (by decide : ({2} : Finset ℕ) ≠ {3, 6}) heq

end

end Erdos321
