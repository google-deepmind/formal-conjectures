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
# Erdős Problem 142

*References:*
- [erdosproblems.com/142](https://www.erdosproblems.com/142)
- [OAI26] OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions* (2026).
  [Quantitative bound](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38)
  and [theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L35-L36).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos142

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) / f_k(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry

/--
Show that $r_k(N) = o_k(N / \log N)$, where $r_k(N)$ is the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.

For $k = 2$, we have $r_2(N) = 1$ for $N \ge 1$. For fixed $k \ge 3$, the quantitative
bound in [OAI26] gives $r_k(N) \le C N \exp(-c(\log\log N)^{1+\eta})$ with
$C,c,\eta > 0$ depending only on $k$. Putting $t = \log\log N$, the ratio to $N/\log N$
is at most $C \exp(t-ct^{1+\eta})$, which tends to zero.
-/
@[category research solved, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry


def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Determine the order of magnitude of $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) \asymp_k f_k(N)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
  sorry


-- TODO(firsching): at known upper bounds for small k

def erdos_142.variants.three.answer : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_3(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $3$-term arithmetic progression.
That is, find $f$ with $r_3(N) / f(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
    := by
  sorry


open Set

/-- If $N<2k-1$, every $k$-term arithmetic progression in $\{1,\ldots,N\}$ has difference $1$
(hence is an interval of $k$ consecutive integers). -/
lemma ap_d_eq_one {k N : ℕ} {t : Set ℕ} (ht : t ⊆ ↑(Finset.Icc 1 N))
    (hap : t.IsAPOfLength (k : ℕ∞)) (hk : 3 ≤ k) (hN : N < 2 * k - 1) :
    ∃ a : ℕ, t = {a + n | n < k} := by
  obtain ⟨a, d, hcard, heq⟩ := hap
  have h0 : a + 0 • d ∈ t := by
    rw [heq]; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
  have hkm1 : a + (k - 1) • d ∈ t := by
    rw [heq]
    exact ⟨k - 1, by exact_mod_cast (show k - 1 < k by omega), rfl⟩
  have h0' := Finset.mem_Icc.mp (ht h0)
  have hk' := Finset.mem_Icc.mp (ht hkm1)
  have hle : a + (k - 1) * d ≤ N := by simpa using hk'.2
  have ha1 : 1 ≤ a := by simpa using h0'.1
  have hd : d ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ d := by omega
    have hge : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left _ h2
    have hk2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    nlinarith [hge, hle, ha1, hN, hk2]
  have hd0 : d ≠ 0 := by
    intro hd0
    subst hd0
    have hsub : t = {a} := by
      rw [heq]
      ext x
      constructor
      · rintro ⟨n, hn, rfl⟩
        simp
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    rw [hsub] at hcard
    simp at hcard
    have hk1 : k = 1 := by exact_mod_cast hcard.symm
    omega
  have : d = 1 := by omega
  subst this
  exact ⟨a, by simpa using heq⟩

end Erdos142

namespace Erdos142

/-- For $N<k$, $\{1,\ldots,N\}$ contains no $k$-term arithmetic progression: it is
`k`-AP-free. -/
lemma isAPOfLengthFree_Icc_of_lt {k N : ℕ} (h : N < k) :
    (↑(Finset.Icc 1 N) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  by_contra hle
  push_neg at hle
  obtain ⟨a, d, hcard, heq⟩ := hap
  have h1 : t.encard ≤ (↑(Finset.Icc 1 N) : Set ℕ).encard := Set.encard_le_encard ht
  have h2 : (↑(Finset.Icc 1 N) : Set ℕ).encard = N := by
    rw [Set.encard_coe_eq_coe_finsetCard]; simp
  have h1' : (k : ℕ∞) ≤ (↑(Finset.Icc 1 N) : Set ℕ).encard := by rw [← hcard]; exact h1
  have hk : (k : ℕ∞) ≤ (N : ℕ∞) := by rw [h2] at h1'; exact h1'
  have : k ≤ N := by exact_mod_cast hk
  omega

/-- The empty set is free of arithmetic progressions of every length. -/
lemma isAPOfLengthFree_empty (l : ℕ∞) : (∅ : Set ℕ).IsAPOfLengthFree l := by
  intro t ht hap
  have ht0 : t = ∅ := by simpa using ht
  obtain ⟨a, d, hcard, heq⟩ := hap
  rw [ht0] at hcard
  simp at hcard
  rw [← hcard]
  simp

/-- The interval $\{1,\ldots,k\}$ is an arithmetic progression of length $k$ (difference $1$). -/
lemma isAPOfLength_Icc_self {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  refine ⟨1, 1, ?_, ?_⟩
  · simp
  · ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hx
      simp only [Finset.mem_coe, Finset.mem_Icc] at hx
      refine ⟨x - 1, ?_, ?_⟩
      · exact_mod_cast (show x - 1 < k by omega)
      · simp [nsmul_eq_mul]; omega
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < k := by exact_mod_cast hn
      simp [Finset.mem_Icc, nsmul_eq_mul]
      omega

/--
Boundary values of $r_k(N)$: for $k\ge 3$ and $N<2k-1$,
$r_k(N)=N$ when $N<k$ and $r_k(N)=N-1$ when $k\le N<2k-1$.

When $N<2k-1$, any $k$-term arithmetic progression in $\{1,\ldots,N\}$ has difference $1$
(a difference $d\ge2$ would need $1+(k-1)d\ge2k-1$). Removing $k$ from $\{1,\ldots,N\}$
leaves $N-1$ elements with no $k$ consecutive integers, and no larger set is possible since
$\{1,\ldots,k\}$ is a $k$-term arithmetic progression.
-/
@[category research solved, AMS 11]
theorem erdos_142.variants.boundary (k N : ℕ) (hk : 3 ≤ k) (hN : N < 2 * k - 1) :
    r k N = if N < k then N else N - 1 := by
  by_cases hNk : N < k
  · rw [if_pos hNk]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, ⟨∅, Finset.empty_subset _, by simpa using isAPOfLengthFree_empty (k : ℕ∞), rfl⟩⟩
      · rintro _ ⟨S, hS, -, rfl⟩
        simpa using Finset.card_le_card hS
    · apply le_csSup
      · refine ⟨N, ?_⟩
        rintro _ ⟨S, hS, -, rfl⟩
        simpa using Finset.card_le_card hS
      · exact ⟨Finset.Icc 1 N, le_rfl, isAPOfLengthFree_Icc_of_lt hNk, by simp⟩
  · rw [if_neg hNk]
    push_neg at hNk
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, ⟨∅, Finset.empty_subset _, by simpa using isAPOfLengthFree_empty (k : ℕ∞), rfl⟩⟩
      · rintro _ ⟨S, hS, hfree, rfl⟩
        by_contra hcon
        push_neg at hcon
        have hScard : S.card = N := by
          have := Finset.card_le_card hS
          simp at this
          omega
        have hSeq : S = Finset.Icc 1 N :=
          Finset.eq_of_subset_of_card_le hS (by rw [hScard]; simp)
        have hsub : (↑(Finset.Icc 1 k) : Set ℕ) ⊆ (S : Set ℕ) := by
          rw [hSeq]; intro x hx; simp at hx ⊢; omega
        have := hfree _ hsub (isAPOfLength_Icc_self (by omega))
        have : k ≤ 1 := by exact_mod_cast this
        omega
    · apply le_csSup
      · refine ⟨N, ?_⟩
        rintro _ ⟨S, hS, -, rfl⟩
        simpa using Finset.card_le_card hS
      · refine ⟨Finset.Icc 1 N \ {k}, ?_, ?_, ?_⟩
        · intro x hx; simp at hx ⊢; omega
        · intro t ht hap
          by_contra hle
          push_neg at hle
          have htI : t ⊆ ↑(Finset.Icc 1 N) := by
            intro x hx
            exact (Finset.mem_sdiff.mp (ht hx)).1
          obtain ⟨a, haeq⟩ := ap_d_eq_one htI hap hk hN
          have hm0 : a ∈ t := by rw [haeq]; exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
          have hm1 : a + (k - 1) ∈ t := by
            rw [haeq]; exact ⟨k - 1, by exact_mod_cast (show k - 1 < k by omega), rfl⟩
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (htI hm0)).1
          have hleN : a + (k - 1) ≤ N := (Finset.mem_Icc.mp (htI hm1)).2
          have hk_mem : k ∈ t := by
            rw [haeq]
            exact ⟨k - a, by exact_mod_cast (show k - a < k by omega), by omega⟩
          have : k ∉ Finset.Icc 1 N \ {k} := by simp
          exact this (ht hk_mem)
        · have hcard : (Finset.Icc 1 N \ {k}).card = N - 1 := by
            rw [Finset.card_sdiff_of_subset (by intro x hx; simp at hx; subst hx; simp; omega)]
            simp
          exact hcard

end Erdos142
