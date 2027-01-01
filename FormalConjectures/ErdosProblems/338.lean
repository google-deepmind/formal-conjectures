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
# Erdős Problem 338

*References:*
- [erdosproblems.com/338](https://www.erdosproblems.com/338)
- [CYZ26] Chen, Shi-Qiang, Yang, Quan-Hui, and Zhao, Lilu, *On a Problem of Erdős and Graham
  Related to Restricted Order*. arXiv:2611.33191 (2026).
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).
- [ErGr80b] Erdős, P. and Graham, R. L., *On bases with an exact order*. Acta Arith. (1980),
  201-207.
- [HHP07] Hegyvári, Norbert and Hennecart, François and Plagne, Alain, *Answer to a question by
  Burr and Erdős on restricted addition, and related results*. Combin. Probab. Comput. (2007),
  747--756.
- [He05] Hennecart, François, *On the restricted order of asymptotic bases of order two*.
  Ramanujan J. (2005), 123--130.
- [Ke57] Kelly, John B., *Restricted bases*. Amer. J. Math. (1957), 258-264.
- [Pa33] Pall, Gordon, *On Sums of Squares*. Amer. Math. Monthly (1933), 10-18.
- [Sc54] Schinzel, A., *Sur la décomposition des nombres naturels en sommes de nombres
  triangulaires distincts*. Bull. Acad. Polon. Sci. Cl. III. (1954), 409-410.
- [Forum example](https://www.erdosproblems.com/forum/thread/338#post-8488),
  BitterLemma (17 August 2026), citing Patrick White (28 July 2026).
-/

@[expose] public section

namespace Erdos338

open Filter

/-- `HasOrder A h` means that $A$ is a basis of order $h$: every sufficiently large natural number
is a sum of at most $h$ elements of $A$, with repetition allowed.

The summands form a `Multiset`, so repetition is allowed. Allowing at most $h$ summands makes the
notion independent of whether $0 \in A$. With exactly $h$ summands, as in
`Set.IsAsymptoticAddBasisOfOrder`, this notion is `(insert 0 A).IsAsymptoticAddBasisOfOrder h`. -/
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

/-- `HasRestrictedOrder A t` means that every sufficiently large natural number is a sum of at most
$t$ distinct elements of $A$.

The summands form a `Finset`, so they are distinct. A summand $0$ never helps, so the notion does
not depend on whether $0 \in A$. -/
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

/-- The order of $A$: the least $h$ with `HasOrder A h`, or `⊤` if $A$ is not a basis. -/
noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

/-- The restricted order of $A$: the least $t$ with `HasRestrictedOrder A t`, or `⊤` if no such
$t$ exists. -/
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- Local completeness modulo every positive integer `q`: every residue class modulo every `q > 0`
contains a sum of distinct elements of `A`. Shown by Chen, Yang, and Zhao [CYZ26] to be necessary
and sufficient for an asymptotic basis `A` to have a finite restricted order. -/
def erdos_338.answer (A : Set ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ r : ℕ, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ (∑ x ∈ S, x) % q = r % q

/--
The restricted order of a basis $A$ is the least integer $t$ (if it exists) such that every large
integer is the sum of at most $t$ distinct summands from $A$. What are necessary and sufficient
conditions that this exists?

Chen, Yang, and Zhao [CYZ26] showed that an asymptotic basis $A$ has a finite restricted order if
and only if it is locally complete modulo every positive integer $q$ (`Erdos338.erdos_338.answer`).
-/
@[category research solved, question value, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000029&version=1"]
theorem erdos_338 :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) → ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A) := by
  sorry

/--
Can the restricted order of a basis be bounded (when it exists) in terms of the order of the
basis?

`HasOrder A h` only says that the order of $A$ is at most $h$. This gives the same question,
since $f$ can be replaced by its running maximum. Kelly [Ke57] showed that $f(2) = 4$ works, and
Hennecart [He05] showed that $4$ is optimal. Hegyvári, Hennecart and Plagne [HHP07] showed that
any such $f$ has $f(k) \geq 2^{k-2}+k-1$ for $k \geq 3$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000018&version=1"]
theorem erdos_338.variants.bounded_by_order :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h) := by
  sorry

def erdos_338.variants.eq_order.answer : Set ℕ → Prop := sorry

/--
What are necessary and sufficient conditions that the restricted order of a basis $A$ is equal to
the order of $A$?

For a basis, `basisOrder A` is finite, so the equality also says that the restricted order exists.
The condition is `Erdos338.erdos_338.variants.eq_order.answer`, as in `Erdos338.erdos_338`.
-/
@[category research open, question value, AMS 11]
theorem erdos_338.variants.eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A) := by
  sorry

/--
Is it true that if $A \setminus F$ is a basis for all finite sets $F$ then $A$ must have a
restricted order?

Chen, Yang, and Zhao [CYZ26, Theorem 1] showed that the answer is yes.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000029&version=1"]
theorem erdos_338.variants.basis_after_finite_removal :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) →
      ∃ t, HasRestrictedOrder A t := by
  sorry

/--
Is it true that if the sets $A \setminus F$, for all finite sets $F$, are bases of the same order,
then $A$ must have a restricted order?

We read "the same order" literally: every $A \setminus F$ has the same exact order $h$. This is
equivalent to asking that the orders of the sets $A \setminus F$ are bounded. Removing elements can
only raise the order, so if the orders are bounded, their maximum is attained at some $F_0$, and
$A \setminus F_0 \subseteq A$ satisfies the literal hypothesis.

This follows from `Erdos338.erdos_338.variants.basis_after_finite_removal` (Chen, Yang, and Zhao
[CYZ26, Theorem 1]), since finite exact order implies that each $A \setminus F$ is a basis.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000029&version=1"]
theorem erdos_338.variants.same_order_after_finite_removal :
    ∀ A : Set ℕ,
      (∃ h : ℕ, ∀ F : Set ℕ, F.Finite → basisOrder (A \ F) = (h : ℕ∞)) →
      ∃ t, HasRestrictedOrder A t := by
  sorry

/--
If $A \setminus F$ is a basis for every finite set $F$ and $A$ has positive lower density, then
$A$ has a restricted order. So `Erdos338.erdos_338.variants.basis_after_finite_removal` has a
positive answer for sets of positive lower density.

This was shown by Daniel Veljjanoski on the
[forum](https://www.erdosproblems.com/forum/thread/338#post-9251) (1 October 2026), with the
bound $3\lceil 8/\delta^2\rceil - 2$ on the restricted order, where $\delta$ is the lower density
of $A$. The linked formalisation proves the existence of a restricted order, not this bound.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-03-000016"]
theorem erdos_338.variants.lowerDensity_pos :
    ∀ A : Set ℕ, (∀ F : Set ℕ, F.Finite → ∃ h, HasOrder (A \ F) h) → 0 < A.lowerDensity →
      ∃ t, HasRestrictedOrder A t := by
  sorry

/--
Bateman observed that for $h \geq 3$ the set $A = \{1\} \cup \{x > 0 : h \mid x\}$ is a basis of
order $h$ with no restricted order.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]
theorem erdos_338.variants.bateman (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  sorry

/--
Kelly [Ke57] showed that any basis of order $2$ has restricted order at most $4$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]
theorem erdos_338.variants.kelly (A : Set ℕ) (hA : HasOrder A 2) : HasRestrictedOrder A 4 := by
  sorry

/--
Kelly [Ke57] showed that any basis of order $2$ with positive lower density has restricted order
at most $3$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]
theorem erdos_338.variants.kelly_lowerDensity (A : Set ℕ) (hA : HasOrder A 2)
    (hd : 0 < A.lowerDensity) : HasRestrictedOrder A 3 := by
  sorry

section KellyConjecture

/-- `Ternary01 a` means that all base-$3$ digits of $a$ are $0$ or $1$. -/
private inductive Ternary01 : ℕ → Prop
  | zero : Ternary01 0
  | three {a : ℕ} : Ternary01 a → Ternary01 (3 * a)
  | three_add_one {a : ℕ} : Ternary01 a → Ternary01 (3 * a + 1)

/-- The last base-$3$ digit of `a` is $0$ or $1$, and removing it gives a `Ternary01` number. -/
@[category API, AMS 11]
private lemma Ternary01.mod_div {a : ℕ} (h : Ternary01 a) : a % 3 ≤ 1 ∧ Ternary01 (a / 3) := by
  cases h with
  | zero => exact ⟨by norm_num, by rw [Nat.zero_div]; exact .zero⟩
  | @three a h => exact ⟨by omega, by rwa [show 3 * a / 3 = a by omega]⟩
  | @three_add_one a h => exact ⟨by omega, by rwa [show (3 * a + 1) / 3 = a by omega]⟩

/-- Every natural number is `a + b` with `a` and `b` in `Ternary01`. -/
@[category API, AMS 11]
private lemma Ternary01.exists_add (k : ℕ) : ∃ a b, Ternary01 a ∧ Ternary01 b ∧ a + b = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, .zero, .zero, rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := ih (k / 3) (by omega)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · exact ⟨3 * a, 3 * b, ha.three, hb.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * b, ha.three_add_one, hb.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * b + 1, ha.three_add_one, hb.three_add_one, by omega⟩

/-- Every natural number is `a + 2 * c` with `a` and `c` in `Ternary01`. -/
@[category API, AMS 11]
private lemma Ternary01.exists_add_two_mul (k : ℕ) :
    ∃ a c, Ternary01 a ∧ Ternary01 c ∧ a + 2 * c = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, .zero, .zero, rfl⟩
    obtain ⟨a, c, ha, hc, hac⟩ := ih (k / 3) (by omega)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · exact ⟨3 * a, 3 * c, ha.three, hc.three, by omega⟩
    · exact ⟨3 * a + 1, 3 * c, ha.three_add_one, hc.three, by omega⟩
    · exact ⟨3 * a, 3 * c + 1, ha.three, hc.three_add_one, by omega⟩

/-- If `a`, `b` and `c` are in `Ternary01` and `a + b + 2 * c = 3 ^ j - 1`, then `a = b`. All
base-$3$ digits of $3^j-1$ are $2$, and comparing last digits shows that `a` and `b` have the
same last digit. -/
@[category API, AMS 11]
private lemma Ternary01.eq_of_add {a b c : ℕ} (ha : Ternary01 a) (hb : Ternary01 b)
    (hc : Ternary01 c) (j : ℕ) (h : a + b + 2 * c + 1 = 3 ^ j) : a = b := by
  induction j generalizing a b c with
  | zero => rw [pow_zero] at h; omega
  | succ j ih =>
    obtain ⟨ha3, ha'⟩ := ha.mod_div
    obtain ⟨hb3, hb'⟩ := hb.mod_div
    obtain ⟨hc3, hc'⟩ := hc.mod_div
    rw [pow_succ] at h
    have := ih ha' hb' hc' (by omega)
    omega

/-- The numbers `2 * a + 1` and `4 * a` with `a` in `Ternary01`. -/
private def ternaryBasis : Set ℕ := {m | ∃ a, Ternary01 a ∧ (m = 2 * a + 1 ∨ m = 4 * a)}

@[category API, AMS 11]
private lemma mem_ternaryBasis {m : ℕ} :
    m ∈ ternaryBasis ↔ ∃ a, Ternary01 a ∧ (m = 2 * a + 1 ∨ m = 4 * a) :=
  Iff.rfl

/-- Every positive integer is a sum of at most two elements of `ternaryBasis`. -/
@[category API, AMS 11]
private lemma hasOrder_ternaryBasis : HasOrder ternaryBasis 2 := by
  unfold HasOrder
  refine eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨a, b, ha, hb, hab⟩ := Ternary01.exists_add (k - 1)
    refine ⟨{2 * a + 1, 2 * b + 1}, ?_, by simp, ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro x (rfl | rfl)
      exacts [mem_ternaryBasis.2 ⟨a, ha, .inl rfl⟩, mem_ternaryBasis.2 ⟨b, hb, .inl rfl⟩]
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
  · obtain ⟨a, c, ha, hc, rfl⟩ := Ternary01.exists_add_two_mul k
    refine ⟨{2 * a + 1, 4 * c}, ?_, by simp, ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro x (rfl | rfl)
      exacts [mem_ternaryBasis.2 ⟨a, ha, .inl rfl⟩, mem_ternaryBasis.2 ⟨c, hc, .inr rfl⟩]
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega

/-- `ternaryBasis` has no restricted order $3$: no number `2 * 3 ^ j` is a sum of at most three
distinct elements of `ternaryBasis`. -/
@[category API, AMS 11]
private lemma not_hasRestrictedOrder_ternaryBasis : ¬ HasRestrictedOrder ternaryBasis 3 := by
  intro hR
  unfold HasRestrictedOrder at hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  obtain ⟨S, hSA, hS3, hSsum⟩ :=
    hN (2 * 3 ^ N) (by have := Nat.lt_pow_self (n := N) (by norm_num : 1 < 3); omega)
  have hP : 3 ^ N % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  interval_cases h : S.card
  · rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at hSsum
    omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.sum_singleton] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;> omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hxy] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;>
      obtain ⟨b, hb, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA y (by simp)) <;>
      first
      | omega
      | (have := ha.eq_of_add hb .zero N (by omega); omega)
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hSsum
    obtain ⟨a, ha, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA x (by simp)) <;>
      obtain ⟨b, hb, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA y (by simp)) <;>
      obtain ⟨c, hc, rfl | rfl⟩ := mem_ternaryBasis.1 (hSA z (by simp)) <;>
      first
      | omega
      | (have := ha.eq_of_add hb hc N (by omega); omega)
      | (have := ha.eq_of_add hc hb N (by omega); omega)
      | (have := hb.eq_of_add hc ha N (by omega); omega)

end KellyConjecture

/--
Kelly [Ke57] conjectured that any basis of order $2$ has restricted order at most $3$.

This was disproved by Hennecart [He05], who constructed a basis of order $2$ with restricted
order $4$.
-/
@[category research solved, question, AMS 11]
theorem erdos_338.variants.kelly_conjecture :
    ¬ ∀ A : Set ℕ, HasOrder A 2 → HasRestrictedOrder A 3 :=
  fun h ↦ not_hasRestrictedOrder_ternaryBasis (h _ hasOrder_ternaryBasis)

/--
The set of squares has order $4$ and restricted order $5$ (see [Pa33]).

Here $0$ is a square. The order is $4$ by Lagrange's four-square theorem, and is not $3$ because
no integer $\equiv 7 \pmod 8$ is a sum of three squares.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]
theorem erdos_338.variants.squares :
    basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) = 5 := by
  sorry

/--
The set of triangular numbers has order $3$ and restricted order $3$ (see [Sc54]).

Here $0$ is a triangular number.
-/
@[category research solved, AMS 11]
theorem erdos_338.variants.triangular :
    basisOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 := by
  sorry

/--
Hegyvári, Hennecart and Plagne [HHP07] showed that for all $k \geq 2$ there exists a basis of
order $k$ which has restricted order at least $2^{k-2}+k-1$.

The basis built in the proof of Theorem 4 of [HHP07] (for $k \geq 3$) has order exactly $k$ and a
finite restricted order, equal to $2^{k-2}+k-1$. The finiteness matters: without it, Bateman's
example `Erdos338.erdos_338.variants.bateman` would already give the bound. For $k = 2$ the bound
is $2$, and $A = \{1\} \cup \{x : 2 \mid x\}$ works.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]
theorem erdos_338.variants.hegyvari_hennecart_plagne :
    ∀ k : ℕ, 2 ≤ k → ∃ A : Set ℕ,
      basisOrder A = k ∧ restrictedOrder A = (2 ^ (k - 2) + k - 1 : ℕ) := by
  sorry

/-- $h$ is the least order of a basis. -/
def HasExactOrder (A : Set ℕ) (h : ℕ) : Prop :=
  HasOrder A h ∧ ∀ k < h, ¬ HasOrder A k

/-- $t$ is the least restricted order of a basis. -/
def HasExactRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  HasRestrictedOrder A t ∧ ∀ k < t, ¬ HasRestrictedOrder A k

/-- The set is a basis of some finite order. -/
def IsAddBasis (A : Set ℕ) : Prop := ∃ h, HasOrder A h

/-- The set has some finite restricted order. -/
def HasSomeRestrictedOrder (A : Set ℕ) : Prop := ∃ t, HasRestrictedOrder A t

@[category API, AMS 5 11]
theorem HasOrder.mono {A : Set ℕ} {h k : ℕ} (hA : HasOrder A h)
    (hk : h ≤ k) : HasOrder A k :=
  Filter.Eventually.mono hA fun _ ⟨s, hs, hc, hsum⟩ => ⟨s, hs, hc.trans hk, hsum⟩

@[category API, AMS 5 11]
theorem HasRestrictedOrder.mono {A : Set ℕ} {t k : ℕ}
    (hA : HasRestrictedOrder A t) (hk : t ≤ k) : HasRestrictedOrder A k :=
  Filter.Eventually.mono hA fun _ ⟨s, hs, hc, hsum⟩ => ⟨s, hs, hc.trans hk, hsum⟩

/-- A sum of at most `t` distinct elements is in particular a sum of at most `t` elements. -/
@[category API, AMS 5 11]
theorem HasRestrictedOrder.hasOrder {A : Set ℕ} {t : ℕ}
    (hA : HasRestrictedOrder A t) : HasOrder A t :=
  Filter.Eventually.mono hA fun _ ⟨s, hs, hc, hsum⟩ =>
    ⟨s.val, fun a ha => hs a ha, by simpa using hc, by rw [← hsum, Finset.sum_eq_multiset_sum, Multiset.map_id']⟩

/-- If both exist, the restricted order is at least the order. -/
@[category API, AMS 5 11]
theorem order_le_restrictedOrder {A : Set ℕ} {h t : ℕ} (hh : HasExactOrder A h)
    (ht : HasExactRestrictedOrder A t) : h ≤ t := by
  by_contra hlt
  exact hh.2 t (by omega) ht.1.hasOrder

/-- Bateman's set `{1} ∪ {x > 0 : h ∣ x}`. -/
def batemanSet (h : ℕ) : Set ℕ := {x | x = 1 ∨ (0 < x ∧ h ∣ x)}

/-- Multisets from Bateman's set: `sum = (#ones) + h * m`, and if `m ≠ 0` then some element
is not `1`. -/
@[category API, AMS 5 11]
lemma bateman_multiset_sum {h : ℕ} (hh : 2 ≤ h) (s : Multiset ℕ)
    (hs : ∀ a ∈ s, a ∈ batemanSet h) :
    ∃ m, s.sum = s.count 1 + h * m ∧ (m = 0 ∨ s.count 1 < Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨m, hm, hm'⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have ha := hs a (Multiset.mem_cons_self a s)
    have hcs : s.count 1 ≤ Multiset.card s := Multiset.count_le_card 1 s
    rcases ha with rfl | ⟨hpos, k, rfl⟩
    · refine ⟨m, ?_, ?_⟩
      · simp [hm]; ring
      · simp; omega
    · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      have hne : (1 : ℕ) ≠ h * k := by nlinarith
      refine ⟨m + k, ?_, ?_⟩
      · rw [Multiset.sum_cons, Multiset.count_cons_of_ne hne, hm]; ring
      · right; rw [Multiset.count_cons_of_ne hne, Multiset.card_cons]; omega

@[category API, AMS 5 11]
theorem batemanSet_hasOrder {h : ℕ} (hh : 1 ≤ h) :
    HasOrder (batemanSet h) h := by
  refine Filter.eventually_atTop.2 ⟨h, fun n hn => ?_⟩
  refine ⟨(h * (n / h)) ::ₘ Multiset.replicate (n % h) 1, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · right
      refine ⟨?_, dvd_mul_right _ _⟩
      have : 1 ≤ n / h := (Nat.one_le_div_iff (by omega)).2 hn
      positivity
    · left; exact Multiset.eq_of_mem_replicate ha
  · simp only [Multiset.card_cons, Multiset.card_replicate]
    have := Nat.mod_lt n (show 0 < h by omega)
    omega
  · simp [Nat.div_add_mod]

@[category API, AMS 5 11]
theorem batemanSet_not_hasOrder_pred {h : ℕ} (hh : 2 ≤ h) :
    ¬ HasOrder (batemanSet h) (h - 1) := by
  intro hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hA
  obtain ⟨s, hs, hcard, hsum⟩ := hN (h * (N + 1) + (h - 1)) (by nlinarith)
  obtain ⟨m, hm, hm'⟩ := bateman_multiset_sum hh s hs
  have hc : s.count 1 ≤ Multiset.card s := Multiset.count_le_card 1 s
  rcases hm' with rfl | hlt
  · nlinarith
  · have h1 := congrArg (· % h) (hm.symm.trans hsum)
    have e1 : (s.count 1 + h * m) % h = s.count 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have e2 : (h * (N + 1) + (h - 1)) % h = h - 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [e1, e2] at h1
    omega

/-- For `h ≥ 2`, Bateman's set has order exactly `h`. -/
@[category API, AMS 5 11]
theorem batemanSet_hasExactOrder {h : ℕ} (hh : 2 ≤ h) : HasExactOrder (batemanSet h) h :=
  ⟨batemanSet_hasOrder (by omega), fun k hk hA =>
    batemanSet_not_hasOrder_pred hh (hA.mono (by omega))⟩

/-- Sums of distinct elements of Bateman's set are `≡ 0` or `≡ 1` modulo `h`. -/
@[category API, AMS 5 11]
lemma bateman_finset_sum_mod {h : ℕ} (hh : 2 ≤ h) (s : Finset ℕ)
    (hs : (↑s : Set ℕ) ⊆ batemanSet h) :
    (∑ a ∈ s, a) % h = if 1 ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    rw [Finset.sum_insert has]
    rcases hs.1 with rfl | ⟨hpos, k, rfl⟩
    · have : (1 : ℕ) ∉ s := has
      rw [Nat.add_mod, ih hs.2]
      simp [this, Nat.mod_eq_of_lt (show 1 < h by omega)]
    · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
      have hne : (1 : ℕ) ≠ h * k := by nlinarith
      rw [Nat.mul_add_mod, ih hs.2]
      simp [Finset.mem_insert, hne]

/-- For `h ≥ 3`, Bateman's set has no restricted order: integers `≡ 2 (mod h)` are never sums of
distinct elements. -/
@[category API, AMS 5 11]
theorem batemanSet_not_hasSomeRestrictedOrder {h : ℕ} (hh : 3 ≤ h) :
    ¬ HasSomeRestrictedOrder (batemanSet h) := by
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  obtain ⟨s, hs, -, hsum⟩ := hN (h * N + 2) (by nlinarith)
  have := bateman_finset_sum_mod (by omega) s hs
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < h)] at this
  split_ifs at this; omega



/-- `{4, 6} ∪ {10q : q ≥ 1} ∪ {10q + 3 : q ≥ 1}`. -/
def forumSet : Set ℕ :=
  {n | n = 4 ∨ n = 6 ∨ (n % 10 = 0 ∧ 10 ≤ n) ∨ (n % 10 = 3 ∧ 13 ≤ n)}

@[category API, AMS 5 11]
lemma exists_finset_of_list {A : Set ℕ} {t n : ℕ} (l : List ℕ) (hl : l.Nodup)
    (hA : ∀ a ∈ l, a ∈ A) (ht : l.length ≤ t) (hn : l.sum = n) :
    ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ s.card ≤ t ∧ ∑ a ∈ s, a = n := by
  refine ⟨l.toFinset, fun a ha => hA a (by simpa using ha), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hl]; exact ht
  · rw [List.sum_toFinset _ hl]; simpa using hn

@[category API, AMS 5 11]
theorem forumSet_hasOrder_three : HasOrder forumSet 3 := by
  refine Filter.eventually_atTop.2 ⟨30, fun n hn => ?_⟩
  have hr := Nat.mod_lt n (show 10 > 0 by norm_num)
  interval_cases hm : n % 10
  · exact ⟨{n}, by simp [forumSet]; omega, by simp, by simp⟩
  · exact ⟨{4, 4, n - 8}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{6, 6, n - 12}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{n}, by simp [forumSet]; omega, by simp, by simp⟩
  · exact ⟨{4, n - 4}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{6, 6, n - 12}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{6, n - 6}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{4, n - 4}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{4, 4, n - 8}, by simp [forumSet]; omega, by simp, by simp; omega⟩
  · exact ⟨{6, n - 6}, by simp [forumSet]; omega, by simp, by simp; omega⟩

/-- No integer `≡ 1 (mod 10)` is a sum of at most two elements of `forumSet`. -/
@[category API, AMS 5 11]
theorem forumSet_not_hasOrder_two : ¬ HasOrder forumSet 2 := by
  intro hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hA
  obtain ⟨s, hs, hc, h⟩ := hN (10 * N + 1) (by omega)
  have : Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 := by omega
  rcases this with hk | hk | hk
  · rw [Multiset.card_eq_zero] at hk; subst hk; simp at h
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hk
    have := hs a (by simp); simp [forumSet] at this h; omega
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hk
    have ha := hs a (by simp); have hb := hs b (by simp); simp [forumSet] at ha hb h; omega

/-- `forumSet` has order exactly `3`. -/
@[category API, AMS 5 11]
theorem forumSet_hasExactOrder : HasExactOrder forumSet 3 :=
  ⟨forumSet_hasOrder_three, fun k hk hA =>
    forumSet_not_hasOrder_two (hA.mono (by omega))⟩

@[category API, AMS 5 11]
theorem forumSet_hasRestrictedOrder_six : HasRestrictedOrder forumSet 6 := by
  refine Filter.eventually_atTop.2 ⟨400, fun n hn => ?_⟩
  have hr := Nat.mod_lt n (show 10 > 0 by norm_num)
  interval_cases hm : n % 10
  · exact exists_finset_of_list [n] (by simp) (by simp [forumSet]; omega) (by simp) (by simp)
  · exact exists_finset_of_list [6, 13, 23, 33, 43, n - 118] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [6, 13, 23, n - 42] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [n] (by simp) (by simp [forumSet]; omega) (by simp) (by simp)
  · exact exists_finset_of_list [4, n - 4] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [6, 13, 23, 33, n - 75] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [6, n - 6] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [4, n - 4] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [6, 13, 23, 33, n - 75] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)
  · exact exists_finset_of_list [6, n - 6] (by simp; omega)
      (by simp [forumSet]; omega) (by simp) (by simp; omega)

/-- Residue bookkeeping for sums of distinct elements of `forumSet`: `x = [4 ∈ s]`,
`y = [6 ∈ s]`, and `k` counts (a lower bound for) the elements `≡ 3 (mod 10)`. -/
@[category API, AMS 5 11]
lemma forumSet_finset_invariant (s : Finset ℕ) (hs : (↑s : Set ℕ) ⊆ forumSet) :
    ∃ x y k : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ (x = 1 ↔ 4 ∈ s) ∧ (y = 1 ↔ 6 ∈ s) ∧
      (∑ a ∈ s, a) % 10 = (4 * x + 6 * y + 3 * k) % 10 ∧ x + y + k ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | insert a s has ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨x, y, k, hx, hy, hx4, hy6, hsum, hcard⟩ := ih hs.2
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
    simp only [Finset.mem_insert]
    rcases hs.1 with rfl | rfl | ⟨h0, -⟩ | ⟨h3, -⟩
    · have : x = 0 := by by_contra h; exact has (hx4.1 (by omega))
      exact ⟨1, y, k, le_rfl, hy, by simp, by simpa using hy6, by omega, by omega⟩
    · have : y = 0 := by by_contra h; exact has (hy6.1 (by omega))
      exact ⟨x, 1, k, hx, le_rfl, by simpa using hx4, by simp, by omega, by omega⟩
    · exact ⟨x, y, k, hx, hy, by rw [← hx4]; omega, by rw [← hy6]; omega, by omega, by omega⟩
    · exact ⟨x, y, k + 1, hx, hy, by rw [← hx4]; omega, by rw [← hy6]; omega, by omega,
        by omega⟩

/-- No integer `≡ 1 (mod 10)` is a sum of at most five distinct elements of `forumSet`. -/
@[category API, AMS 5 11]
theorem forumSet_not_hasRestrictedOrder_five :
    ¬ HasRestrictedOrder forumSet 5 := by
  intro hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hA
  obtain ⟨s, hs, hc, h⟩ := hN (10 * N + 1) (by omega)
  obtain ⟨x, y, k, hx, hy, -, -, hsum, hcard⟩ := forumSet_finset_invariant s hs
  rw [h] at hsum
  have hk : k ≤ 5 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases k <;> omega

/-- `forumSet` has restricted order exactly `6`. -/
@[category API, AMS 5 11]
theorem forumSet_hasExactRestrictedOrder : HasExactRestrictedOrder forumSet 6 :=
  ⟨forumSet_hasRestrictedOrder_six, fun k hk hA =>
    forumSet_not_hasRestrictedOrder_five (hA.mono (by omega))⟩

@[category API, AMS 5 11]
lemma range_sum_facts (Q k : ℕ) :
    ((Multiset.range k).map (fun i => 10 * (Q + i) + 3)).sum % 10 = (3 * k) % 10 ∧
    ((Multiset.range k).map (fun i => 10 * (Q + i) + 3)).sum ≤ k * (10 * (Q + k) + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.range_succ, Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨h1, h2⟩ := ih
    constructor
    · omega
    · have : k * (10 * (Q + k) + 3) ≤ k * (10 * (Q + (k + 1)) + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- For every finite `F`, `forumSet \ F` is still a basis (of order at most `10`). -/
@[category API, AMS 5 11]
theorem forumSet_sdiff_hasOrder_ten (F : Finset ℕ) :
    HasOrder (forumSet \ ↑F) 10 := by
  set Q := F.sup id + 1 with hQ
  have hF : ∀ m, Q ≤ m → m ∉ F := fun m hm hmF => by
    have := Finset.le_sup (f := id) hmF; simp at this; omega
  refine Filter.eventually_atTop.2 ⟨200 * Q + 2000, fun n hn => ?_⟩
  set k := (7 * n) % 10 with hk
  have hk9 : k < 10 := Nat.mod_lt _ (by norm_num)
  set S := ((Multiset.range k).map (fun i => 10 * (Q + i) + 3)).sum with hS
  obtain ⟨hS1, hS2⟩ := range_sum_facts Q k
  rw [← hS] at hS1 hS2
  have hS3 : S ≤ 9 * (10 * (Q + 9) + 3) :=
    hS2.trans (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨(n - S) ::ₘ (Multiset.range k).map (fun i => 10 * (Q + i) + 3), ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), hF _ (by omega)⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
      exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)), hF _ (by omega)⟩
  · simp; omega
  · rw [Multiset.sum_cons, ← hS]; omega

/-- **Forum example** (verified): `{4, 6} ∪ {10q : q ≥ 1} ∪ {10q + 3 : q ≥ 1}` has order `3`,
restricted order `6`, and stays a basis after removing any finite set. -/
@[category test, AMS 5 11]
theorem erdos_338.variants.forum_example :
    HasExactOrder forumSet 3 ∧ HasExactRestrictedOrder forumSet 6 ∧
      ∀ F : Finset ℕ, IsAddBasis (forumSet \ ↑F) :=
  ⟨forumSet_hasExactOrder, forumSet_hasExactRestrictedOrder,
    fun F => ⟨10, forumSet_sdiff_hasOrder_ten F⟩⟩

/-- The set of squares `{0, 1, 4, 9, …}`. -/
def squareSet : Set ℕ := {n | IsSquare n}

@[category API, AMS 5 11]
lemma squareSet_mod_eight {a : ℕ} (ha : a ∈ squareSet) :
    a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 4 := by
  obtain ⟨m, rfl⟩ := ha
  rw [Nat.mul_mod]
  have := Nat.mod_lt m (show 8 > 0 by norm_num)
  interval_cases m % 8 <;> simp

@[category API, AMS 5 11]
theorem squareSet_isAddBasisOfOrderLE_four : HasOrder squareSet 4 := by
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨{a ^ 2, b ^ 2, c ^ 2, d ^ 2}, ?_, by simp, by simp [← h]; ring⟩
  intro x hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, sq _⟩

/-- No integer `≡ 7 (mod 8)` is a sum of at most three squares. -/
@[category API, AMS 5 11]
theorem squareSet_not_isAddBasisOfOrderLE_three : ¬ HasOrder squareSet 3 := by
  intro hA
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hA
  obtain ⟨s, hs, hc, h⟩ := hN (8 * N + 7) (by omega)
  have : Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 ∨
      Multiset.card s = 3 := by omega
  rcases this with hk | hk | hk | hk
  · rw [Multiset.card_eq_zero] at hk; subst hk; simp at h
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hk
    have := squareSet_mod_eight (hs a (by simp)); simp at h; omega
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hk
    have ha := squareSet_mod_eight (hs a (by simp))
    have hb := squareSet_mod_eight (hs b (by simp)); simp at h; omega
  · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hk
    have ha := squareSet_mod_eight (hs a (by simp))
    have hb := squareSet_mod_eight (hs b (by simp))
    have hc := squareSet_mod_eight (hs c (by simp)); simp at h; omega

/-- The set of squares has order exactly `4`. -/
@[category API, AMS 5 11]
theorem squareSet_hasExactOrder : HasExactOrder squareSet 4 :=
  ⟨squareSet_isAddBasisOfOrderLE_four, fun k hk hA =>
    squareSet_not_isAddBasisOfOrderLE_three (hA.mono (by omega))⟩

end Erdos338
