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
# Erdős Problem 1055

*Reference:* [erdosproblems.com/1055](https://www.erdosproblems.com/1055)
-/

@[expose] public section

namespace Erdos1055

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.

The classes partition the primes, so `IsOfClass r p` says that $p$ is in class
*exactly* $r$: the first conjunct of the successor case rules out every class
$\leq r - 1$ for $p$ itself. Without it `IsOfClass 2` would also hold of every
prime of class $1$, because at $r = 2$ the "with equality" clause quantifies over
the single value $m = 1$ and so says nothing. -/
def IsOfClass : ℕ+ → ℕ → Prop := fun r ↦
  PNat.caseStrongInductionOn (p := fun (_ : ℕ+) ↦ ℕ → Prop) r
    (fun p ↦ (p + 1).primeFactors ⊆ {2, 3})
    (fun n H p ↦
      (∀ (m : ℕ+) (hm : m ≤ n), ¬ H m hm p) ∧
      (∀ r ∈ (p + 1).primeFactors,
        ∃ (m : ℕ+) (hm : m ≤ n), H m hm r) ∧
      (∃ r ∈ (p + 1).primeFactors,
        ∀ (m : ℕ+) (hm : m ≤ n), H m hm r → m = n))

/- ### The proof of `exists_p`

The proof is the classical one, by strong induction on the prime for the uniqueness of the class
(`cl_main`), and by Dirichlet's theorem on primes in arithmetic progression for its existence: for
a prime `q ∉ {2, 3}` there is a prime `p ≡ -1 [MOD q]` with `p > q`, so `q ∣ p + 1` and the class
of `p` exceeds the class of `q` (`cl_unbounded`); descending along the prime factors of `p + 1`,
one class at a time, reaches every class (`cl_descend`). Everything is derived from the two
computation rules `isOfClass_one` and `isOfClass_succ'` of `IsOfClass`, never from its recursor.
A companion Lean 4 development proves, in addition, the least prime of each of the first seven
classes under these definitions, in the GitHub repository `rolottr/erdos-1055-prime-classes`.
-/

section ExistsP

open Nat

/-- The positive natural number with value `c`. -/
private def P (c : ℕ) (h : 0 < c) : ℕ+ := ⟨c, h⟩

@[category API, AMS 11]
private theorem coe_P (c : ℕ) (h : 0 < c) : ((P c h : ℕ+) : ℕ) = c := rfl

/-- `S c` is the positive natural `c + 1` (used only to write the base case `1`). -/
private def S (c : ℕ) : ℕ+ := Nat.succPNat c

/-- Class `1` is exactly 3-smoothness of `q + 1`. -/
@[category API, AMS 11]
private theorem isOfClass_one (q : ℕ) :
    IsOfClass 1 q ↔ (q + 1).primeFactors ⊆ {2, 3} := by
  have h1 : (1 : ℕ+) = S 0 := rfl
  rw [IsOfClass, h1, PNat.caseStrongInductionOn.eq_1, PNat.strongInductionOn.eq_def]
  exact Iff.rfl

/-- Computation rule for class `c` with `c ≥ 2`, with all indices in `ℕ`: `q` is of class `c`
iff it is of no class `≤ c - 1`, every prime factor of `q + 1` is of some class `≤ c - 1`, and
some prime factor is of class exactly `c - 1`. -/
@[category API, AMS 11]
private theorem isOfClass_succ' {c : ℕ} (hc : 0 < c) (hc2 : 1 < c) (q : ℕ) :
    IsOfClass (P c hc) q ↔
      (∀ m : ℕ+, (m : ℕ) ≤ c - 1 → ¬ IsOfClass m q) ∧
      (∀ r ∈ (q + 1).primeFactors, ∃ (m : ℕ+) (_hm : (m : ℕ) ≤ c - 1),
        IsOfClass m r) ∧
      (∃ r ∈ (q + 1).primeFactors, ∀ (m : ℕ+) (_hm : (m : ℕ) ≤ c - 1),
        IsOfClass m r → (m : ℕ) = c - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : c - 1 ≠ 0)
  have hc2 : c = k + 2 := by omega
  subst hc2
  rw [IsOfClass, PNat.caseStrongInductionOn.eq_1, PNat.strongInductionOn.eq_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hr'⟩ := h3
    refine ⟨fun m hm h => h1 m hm h, fun r hr => h2 r hr, ⟨r, hr, fun m hm hm' => ?_⟩⟩
    rw [hr' m hm hm']
    show k + 1 = k + 2 - 1
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hr'⟩ := h3
    refine ⟨fun m hm h => h1 m hm h, fun r hr => h2 r hr, ⟨r, hr, fun m hm hm' => ?_⟩⟩
    refine PNat.coe_inj.mp ?_
    show (m : ℕ) = k + 1
    have hmu := hr' m hm hm'
    omega

/-- A prime factor of `q + 1` is smaller than `q`, for a prime `q ≠ 2`. -/
@[category API, AMS 11]
private lemma factor_lt {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : r ∈ (q + 1).primeFactors) :
    r < q := by
  obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨s, rfl⟩ := (Nat.Prime.eq_two_or_odd' hq).resolve_left hq2
  have hq1 : 2 * s + 1 ≠ 1 := hq.ne_one
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at ht
    omega
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1, Nat.mul_one] at ht
    rcases Nat.Prime.eq_two_or_odd' hpr with h2 | ⟨u, hu⟩
    · omega
    · omega
  have h2 : 2 * r ≤ 2 * s + 1 + 1 := by
    have ht2 : 2 ≤ t := by omega
    calc 2 * r ≤ t * r := Nat.mul_le_mul_right r ht2
      _ = 2 * s + 1 + 1 := by rw [Nat.mul_comm, ht]
  omega

@[category API, AMS 11]
private lemma not_two_of_not_smooth {q : ℕ} (hns : ¬ (q + 1).primeFactors ⊆ {2, 3}) : q ≠ 2 := by
  intro h
  subst h
  exact hns (by decide +kernel)

/-- `m = 1` as positive naturals, from the coercion. -/
@[category API, AMS 11]
private lemma pnat_eq_one {m : ℕ+} (h1 : (m : ℕ) = 1) : m = 1 := PNat.eq h1

@[category API, AMS 11]
private lemma not_one_class_of_not_smooth {q : ℕ} (hns : ¬ (q + 1).primeFactors ⊆ {2, 3}) {m : ℕ+}
    (h1 : (m : ℕ) = 1) : ¬ IsOfClass m q := by
  rw [pnat_eq_one h1]
  exact fun h => hns ((isOfClass_one _).mp h)

/-- Case analysis for a class `m ≥ 2`, with all indices back in `ℕ`. -/
@[category API, AMS 11]
private lemma isOfClass_succ_cases {m : ℕ+} {q : ℕ} (hm : 2 ≤ (m : ℕ)) (h : IsOfClass m q) :
    ∃ c : ℕ, 0 < c ∧ (m : ℕ) = c + 1 ∧
      (∀ m' : ℕ+, (m' : ℕ) ≤ c → ¬ IsOfClass m' q) ∧
      (∀ r ∈ (q + 1).primeFactors, ∃ (m' : ℕ+) (_hm : (m' : ℕ) ≤ c), IsOfClass m' r) ∧
      (∃ r ∈ (q + 1).primeFactors, ∀ (m' : ℕ+) (_hm : (m' : ℕ) ≤ c),
        IsOfClass m' r → (m' : ℕ) = c) := by
  obtain ⟨k, hk⟩ := m
  have hm' : 2 ≤ k := hm
  refine ⟨k - 1, Nat.sub_pos_of_lt (by omega), ?_, ?_⟩
  · show k = k - 1 + 1
    omega
  · exact (isOfClass_succ' (c := k) (by omega) (by omega) q).mp h

@[category API, AMS 11]
private lemma isOfClass_succ_intro {c : ℕ} (hc : 0 < c) {q : ℕ} {m : ℕ+} (hm : (m : ℕ) = c + 1)
    (h1 : ∀ m' : ℕ+, (m' : ℕ) ≤ c → ¬ IsOfClass m' q)
    (h2 : ∀ r ∈ (q + 1).primeFactors, ∃ (m' : ℕ+) (_hm : (m' : ℕ) ≤ c),
      IsOfClass m' r)
    (h3 : ∃ r ∈ (q + 1).primeFactors, ∀ (m' : ℕ+) (_hm : (m' : ℕ) ≤ c),
      IsOfClass m' r → (m' : ℕ) = c) :
    IsOfClass m q := by
  have hmk : m = P (c + 1) (Nat.succ_pos c) := by
    refine PNat.eq ?_
    rw [coe_P]
    exact hm
  rw [hmk]
  exact (isOfClass_succ' (c := c + 1) (by omega) (by omega) q).mpr ⟨h1, h2, h3⟩

/-- Nothing else is in class 1. -/
@[category API, AMS 11]
private lemma class_one_unique {q : ℕ} {m : ℕ+} (hs : IsOfClass 1 q)
    (hm : IsOfClass m q) : (m : ℕ) = 1 := by
  by_contra hne
  have hm2 : 2 ≤ (m : ℕ) := by have := PNat.pos m; omega
  obtain ⟨c, hc, hmc, hno, _, _⟩ := isOfClass_succ_cases hm2 hm
  exact hno 1 (show (1 : ℕ) ≤ c by omega) hs

/-- A prime whose class is not 1 has a `q + 1` that is not 3-smooth. -/
@[category API, AMS 11]
private lemma not_smooth_of_ne_one {q : ℕ} {m : ℕ+} (hm : (m : ℕ) ≠ 1) (h : IsOfClass m q) :
    ¬ (q + 1).primeFactors ⊆ {2, 3} := fun hs => hm (class_one_unique ((isOfClass_one _).mpr hs) h)

/-- A prime of class `≥ 2` is not `2`. -/
@[category API, AMS 11]
private lemma ne_two_of_two_le {q : ℕ} {m : ℕ+} (hm : 2 ≤ (m : ℕ)) (h : IsOfClass m q) :
    q ≠ 2 := not_two_of_not_smooth (not_smooth_of_ne_one (by omega) h)

/-- The Erdős–Selfridge class of `q`: the least class index of `q`. For a prime this is its unique
class (`cl_main`). The definition does not assume that `q` is prime, and neither does
`IsOfClass`, so other numbers can have a class too (`cl 1 = 1` and `cl 4 = 2`); `cl q` is
`0` exactly when `q` is of no class at all. -/
private noncomputable def cl (q : ℕ) : ℕ := sInf {r : ℕ | ∃ h : 0 < r, IsOfClass (P r h) q}

/-- If `c` is the only class of `q`, then `cl q = c`. -/
@[category API, AMS 11]
private theorem cl_eq_of_unique {q c : ℕ} (hc : 0 < c) (hex : IsOfClass (P c hc) q)
    (huni : ∀ m : ℕ+, IsOfClass m q → (m : ℕ) = c) : cl q = c := by
  have hmem : c ∈ {r : ℕ | ∃ h : 0 < r, IsOfClass (P r h) q} := ⟨hc, hex⟩
  have hle : cl q ≤ c := Nat.sInf_le hmem
  have hmem' : cl q ∈ {r : ℕ | ∃ h : 0 < r, IsOfClass (P r h) q} :=
    Nat.sInf_mem ⟨c, hmem⟩
  obtain ⟨hpos, his⟩ := hmem'
  have hcu : (P (cl q) hpos : ℕ) = c := huni _ his
  rw [coe_P] at hcu
  exact le_antisymm hle hcu.ge

/-- Every prime has exactly one Erdős–Selfridge class, namely `cl q`. -/
@[category API, AMS 11]
private theorem cl_main : ∀ (q : ℕ) (_hq : q.Prime), 0 < cl q ∧
    (∀ _h : 0 < cl q, IsOfClass (P (cl q) _h) q) ∧
    (∀ m : ℕ+, IsOfClass m q → (m : ℕ) = cl q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases hs : (q + 1).primeFactors ⊆ {2, 3}
    · -- class 1: `q + 1` is 3-smooth
      have h1 : ∀ h : 0 < 1, IsOfClass (P 1 h) q := by
        intro h
        have h11 : P 1 h = 1 := pnat_eq_one (coe_P 1 h)
        rw [h11]
        exact (isOfClass_one _).mpr hs
      have huni : ∀ m : ℕ+, IsOfClass m q → (m : ℕ) = 1 := fun m hm =>
        class_one_unique ((isOfClass_one _).mpr hs) hm
      have hc : cl q = 1 := cl_eq_of_unique (by decide) (h1 _) huni
      rw [hc]
      exact ⟨by decide, h1, huni⟩
    · -- class `c + 1`, where `c` is the largest class of a prime factor of `q + 1`
      have hq2 : q ≠ 2 := not_two_of_not_smooth hs
      have hF : ∀ r ∈ (q + 1).primeFactors, r.Prime ∧ r < q := fun r hr =>
        ⟨(Nat.mem_primeFactors.mp hr).1, factor_lt hq hq2 hr⟩
      have ihc : ∀ r ∈ (q + 1).primeFactors, 0 < cl r ∧
          (∀ _h : 0 < cl r, IsOfClass (P (cl r) _h) r) ∧
          (∀ m : ℕ+, IsOfClass m r → (m : ℕ) = cl r) := fun r hr =>
        ih r (hF r hr).2 (hF r hr).1
      have hne : (q + 1).primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [h] at hs
        exact hs (Finset.empty_subset _)
      obtain ⟨r0, hr0, hr0max⟩ := Finset.exists_max_image (q + 1).primeFactors cl hne
      have hr0p : r0.Prime := (hF r0 hr0).1
      have hr0c : 1 ≤ cl r0 := (ihc r0 hr0).1
      -- the three clauses of class `cl r0 + 1` for `q`
      have hcl_le : ∀ r ∈ (q + 1).primeFactors, ∃ (m' : ℕ+) (_hm : (m' : ℕ) ≤ cl r0),
          IsOfClass m' r := by
        intro r hr
        exact ⟨P (cl r) (ihc r hr).1, by rw [coe_P]; exact hr0max r hr, (ihc r hr).2.1 _⟩
      have hno : ∀ m : ℕ+, (m : ℕ) ≤ cl r0 → ¬ IsOfClass m q := by
        intro m hm hmq
        by_cases hm1 : (m : ℕ) = 1
        · exact not_one_class_of_not_smooth hs hm1 hmq
        · have hm2 : 2 ≤ (m : ℕ) := by have := PNat.pos m; omega
          obtain ⟨c', _hc', hmc', _hno', hall', _⟩ := isOfClass_succ_cases hm2 hmq
          obtain ⟨m'', hm''le, hm''⟩ := hall' r0 hr0
          have hmu := (ihc r0 hr0).2.2 m'' hm''
          rw [hmu] at hm''le
          have hm' : (m : ℕ) = c' + 1 := hmc'
          omega
      have hex : ∃ r ∈ (q + 1).primeFactors, ∀ (m' : ℕ+) (_hm : (m' : ℕ) ≤ cl r0),
          IsOfClass m' r → (m' : ℕ) = cl r0 :=
        ⟨r0, hr0, fun m' _hm hm' => (ihc r0 hr0).2.2 m' hm'⟩
      have hmain : ∀ h : 0 < cl r0 + 1, IsOfClass (P (cl r0 + 1) h) q := fun h =>
        isOfClass_succ_intro (c := cl r0) (by omega) (coe_P _ _) hno hcl_le hex
      have huni : ∀ m : ℕ+, IsOfClass m q → (m : ℕ) = cl r0 + 1 := by
        intro m hm
        by_cases hm1 : (m : ℕ) = 1
        · exact absurd hm (not_one_class_of_not_smooth hs hm1)
        · have hm2 : 2 ≤ (m : ℕ) := by have := PNat.pos m; omega
          obtain ⟨c', _hc', hmc', hno', hall', _⟩ := isOfClass_succ_cases hm2 hm
          obtain ⟨m'', hm''le, hm''⟩ := hall' r0 hr0
          have hmu := (ihc r0 hr0).2.2 m'' hm''
          rw [hmu] at hm''le
          have hm' : (m : ℕ) = c' + 1 := hmc'
          by_contra hne'
          have hlt : cl r0 + 1 ≤ c' := by omega
          exact hno' (P (cl r0 + 1) (by omega)) (by rw [coe_P]; omega) (hmain _)
      have hc : cl q = cl r0 + 1 := cl_eq_of_unique (by omega) (hmain _) huni
      rw [hc]
      exact ⟨by omega, hmain, huni⟩

/-- The class of a prime is a positive natural number. -/
@[category API, AMS 11]
private theorem cl_pos (q : ℕ) (hq : q.Prime) : 0 < cl q := (cl_main q hq).1

/-- A prime is of its class. -/
@[category API, AMS 11]
private theorem isOfClass_cl (q : ℕ) (hq : q.Prime) : IsOfClass (P (cl q) (cl_pos q hq)) q :=
  (cl_main q hq).2.1 _

/-- A prime is of no other class. -/
@[category API, AMS 11]
private theorem cl_eq (q : ℕ) (hq : q.Prime) {m : ℕ+} (h : IsOfClass m q) : (m : ℕ) = cl q :=
  (cl_main q hq).2.2 m h

/-- The class is 1 exactly for the primes `q` with 3-smooth `q + 1`. -/
@[category API, AMS 11]
private theorem cl_eq_one_iff (q : ℕ) (hq : q.Prime) :
    cl q = 1 ↔ (q + 1).primeFactors ⊆ {2, 3} := by
  constructor
  · intro h
    have h11 : P (cl q) (cl_pos q hq) = 1 := pnat_eq_one (by rw [coe_P]; exact h)
    exact (isOfClass_one _).mp (h11 ▸ isOfClass_cl q hq)
  · intro hs
    exact (cl_eq q hq ((isOfClass_one _).mpr hs)).symm

/-- A prime `p` of class `≥ 2`: some prime factor `q` of `p + 1` has class exactly `cl p - 1`, and
every prime factor of `p + 1` has class at most `cl p - 1`. -/
@[category API, AMS 11]
private lemma descendent {p : ℕ} (hp : p.Prime) (h2 : 2 ≤ cl p) :
    ∃ q, q.Prime ∧ q < p ∧ cl q + 1 = cl p ∧
      ∀ r ∈ (p + 1).primeFactors, cl r + 1 ≤ cl p := by
  have hcl := isOfClass_cl p hp
  have hp2 : p ≠ 2 := ne_two_of_two_le (m := P (cl p) (cl_pos p hp)) h2 hcl
  obtain ⟨c, _hc, hpcl, _hno, hall, hex⟩ :=
    isOfClass_succ_cases (m := P (cl p) (cl_pos p hp)) h2 hcl
  have hpcl' : cl p = c + 1 := (coe_P _ _).symm.trans hpcl
  obtain ⟨q, hq, hqe⟩ := hex
  have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  obtain ⟨m, hmle, hm⟩ := hall q hq
  have hmq : (m : ℕ) = c := hqe m hmle hm
  have hqcl : cl q = c := by rw [← cl_eq q hqp hm, hmq]
  refine ⟨q, hqp, factor_lt hp hp2 hq, by omega, ?_⟩
  intro r hr
  obtain ⟨m', hm'le, hm'⟩ := hall r hr
  have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
  rw [← cl_eq r hrp hm']
  omega

/-- Dirichlet's theorem: for a prime `q ∉ {2, 3}` there is a prime `p > q` with `p ≡ -1 [MOD q]`,
and then `q ∣ p + 1`, `p` is not of class 1, and `cl q + 1 ≤ cl p`. -/
@[category API, AMS 11]
private lemma prime_above_add_one_cl {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    ∃ p, p.Prime ∧ q < p ∧ cl q + 1 ≤ cl p := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hcop : (q - 1).Coprime q := by
    rw [← Nat.coprime_sub_self_right (Nat.sub_le q 1), show q - (q - 1) = 1 by omega]
    exact Nat.coprime_one_right _
  obtain ⟨p, hpq, hpp, hmod⟩ := forall_exists_prime_gt_and_modEq q hq0 hcop
  have hdvd : q ∣ p + 1 := by
    have h1 : p + 1 ≡ q - 1 + 1 [MOD q] := Nat.ModEq.add_right 1 hmod
    rw [show q - 1 + 1 = q by omega] at h1
    have h2 : p + 1 ≡ 0 [MOD q] :=
      Nat.ModEq.trans h1 (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact Nat.modEq_zero_iff_dvd.mp h2
  have hmem : q ∈ (p + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩
  have hns : ¬ (p + 1).primeFactors ⊆ {2, 3} := by
    intro hs
    have h23 := hs hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h23
    rcases h23 with h | h
    · exact hq2 h
    · exact hq3 h
  have hp2 : 2 ≤ cl p := by
    by_contra hcon
    have h1 : cl p = 1 := by have := cl_pos p hpp; omega
    exact hns ((cl_eq_one_iff p hpp).mp h1)
  obtain ⟨p', hp'p, hp'lt, hp'eq, hall⟩ := descendent hpp hp2
  exact ⟨p, hpp, hpq, hall q hmem⟩

/-- The classes of primes are unbounded: for every `k` there is a prime of class at least
`k + 1`. -/
@[category API, AMS 11]
private theorem cl_unbounded : ∀ k : ℕ, ∃ p, p.Prime ∧ k + 1 ≤ cl p := by
  intro k
  induction k with
  | zero => exact ⟨2, by decide, by have := cl_pos 2 (by decide); omega⟩
  | succ k ih =>
    obtain ⟨p, hp, hple⟩ := ih
    obtain ⟨q, hq, hq2, hq3, hqle⟩ :
        ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ k + 1 ≤ cl q := by
      by_cases hp23 : p = 2 ∨ p = 3
      · have hc1 : cl p = 1 :=
          (cl_eq_one_iff p hp).mpr (by rcases hp23 with h | h <;> subst h <;> decide +kernel)
        exact ⟨5, by decide, by decide, by decide, by have := cl_pos 5 (by decide); omega⟩
      · exact ⟨p, hp, fun h => hp23 (Or.inl h), fun h => hp23 (Or.inr h), hple⟩
    obtain ⟨p', hp', hpq, hple'⟩ := prime_above_add_one_cl hq hq2 hq3
    exact ⟨p', hp', by omega⟩

/-- Descending one class at a time: if `r ≥ 1` and `cl p = r + k`, then some prime has class
exactly `r`. -/
@[category API, AMS 11]
private theorem cl_descend (r : ℕ) (hr : 0 < r) :
    ∀ (k p : ℕ), p.Prime → r + k = cl p → ∃ q, q.Prime ∧ cl q = r := by
  intro k
  induction k with
  | zero => intro p hp h; exact ⟨p, hp, by omega⟩
  | succ k ih =>
    intro p hp h
    have h2 : 2 ≤ cl p := by have := cl_pos p hp; omega
    obtain ⟨q, hq, hqlt, hqeq, _⟩ := descendent hp h2
    exact ih q hq (by omega)

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.
Show that for each $r$ there exists a prime $p$ of class $r$. -/
@[category textbook, AMS 11]
theorem exists_p (r : ℕ+) : ∃ p, p.Prime ∧ IsOfClass r p := by
  obtain ⟨k, hk⟩ := r
  obtain ⟨p, hp, hple⟩ := cl_unbounded (k - 1)
  obtain ⟨q, hq, hqcl⟩ := cl_descend k hk (cl p - k) p hp (by omega)
  have h := isOfClass_cl q hq
  have hqe : P (cl q) (cl_pos q hq) = P k hk := by
    refine PNat.eq ?_
    rw [coe_P, coe_P]
    exact hqcl
  rw [hqe] at h
  exact ⟨q, hq, h⟩

end ExistsP

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.
Let $p_r$ is the least prime in class $r$.

Such a prime exists by `exists_p`, so the infimum below is a minimum. It is written as `sInf`
rather than `Nat.find` of that proof, so that statements about `p` do not depend on it. -/
noncomputable def p (r : ℕ+) : ℕ :=
  sInf {p | p.Prime ∧ IsOfClass r p}

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.
Are there infinitely many primes in each class?-/
@[category research open, AMS 11]
theorem erdos_1055 (r) : {p | p.Prime ∧ IsOfClass r p}.Infinite := by
  sorry

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.
If $p_r$ is the least prime in class $r$, then how does $p_r^{1/r}$ behave?
Erdos conjectured that this tends to infinity. -/
@[category research open, AMS 11]
theorem erdos_1055.variants.erdos_limit :
    Filter.atTop.Tendsto (fun r ↦ (p r : ℝ) ^ (1 / r : ℝ)) Filter.atTop := by
  sorry

/-- A prime $p$ is in class $1$ if the only prime divisors of $p+1$ are
$2$ or $3$. In general, a prime $p$ is in class $r$ if every prime factor
of $p+1$ is in some class $\leq r-1$, with equality for at least one prime factor.
If $p_r$ is the least prime in class $r$, then how does $p_r^{1/r}$ behave?
Selfridge conjectured that this is bounded. -/
@[category research open, AMS 11]
theorem erdos_1055.variants.selfridge_limit :
    ∃ M, ∀ r, (p r : ℝ) ^ (1 / r : ℝ) ≤ M := by
  sorry

-- TODO(Paul-Lez): formalize the rest of the problems on the page.

end Erdos1055
