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
# Erdős Problem 635

*References:*
- [erdosproblems.com/635](https://www.erdosproblems.com/635)
- [Gu83] Guy, R., _A Miscellany of Erdős Problems_. Amer. Math. Monthly (1983), 118–120.
- [Ru99] Ruzsa, I., _Erdős and the Integers_. J. Number Theory (1999), 115–163.
- [El79] Elliott, P. D. T. A., _Probabilistic number theory. I_. Springer-Verlag (1979).
- [Discussion](https://www.erdosproblems.com/forum/thread/635)
-/

@[expose] public section

namespace Erdos635

open Finset

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- The largest size of an admissible subset of $\{1,\ldots,N\}$. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/-- Every admissible subset has size at most `maxCard`. -/
@[category API, AMS 5 11]
theorem card_le_maxCard {t N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (h : IsAdmissible t A) : A.card ≤ maxCard t N := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA, h⟩)

/-- The extremal size is bounded by the size of the ambient interval. -/
@[category API, AMS 5 11]
theorem maxCard_le (t N : ℕ) : maxCard t N ≤ N := by
  classical
  apply Finset.sup_le
  intro A hA
  have h := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
  simpa using h

def erdos_635.parts.i.answer : ℕ+ → ℕ → ℕ := by sorry

/--
Let $t\geq 1$ and $A\subseteq \{1,\ldots,N\}$ be such that whenever $a,b\in A$ with
$b-a\geq t$ we have $b-a\nmid b$. How large can $\lvert A\rvert$ be?
-/
@[question value, category research open, AMS 5 11]
theorem erdos_635.parts.i : (fun (t : ℕ+) (N : ℕ) ↦ maxCard t N) = erdos_635.parts.i.answer := by
  sorry

/--
Is it true that $\lvert A\rvert \leq (\frac{1}{2}+o_t(1))N$?

The second question has been resolved in the affirmative by ChatGPT-5.2 (prompted by Leeham);
Tao has since observed that a positive answer also follows fairly quickly from an inequality
due to Elliott [El79].
-/
@[question, category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000081&version=1"]
theorem erdos_635.parts.ii : ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsAdmissible t A →
        (A.card : ℝ) ≤ (1 / 2 + ε) * N := by
  sorry

/--
Erdős observes that when $t=1$ the maximum possible is
$\lvert A\rvert=\lfloor\frac{N+1}{2}\rfloor$, achieved by taking $A$ to be all odd numbers
in $\{1,\ldots,N\}$. Pair consecutive numbers as $\{1,2\},\{3,4\},\ldots$, with the
last odd number unpaired if necessary. Each pair contributes at most one element, since a
difference of one divides the larger endpoint. The odd numbers attain the bound: a positive
difference between odd numbers is even and cannot divide the odd larger endpoint.
-/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.t_eq_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  refine le_antisymm (Finset.sup_le fun A hA => ?_) ?_
  · -- `A` has no two consecutive elements, so `a ↦ (a + 1) / 2` is injective on it.
    obtain ⟨hA, h⟩ := Finset.mem_filter.mp hA
    have hA := Finset.mem_powerset.mp hA
    calc A.card = (A.image fun a => (a + 1) / 2).card := by
          refine (Finset.card_image_of_injOn fun a ha b hb hab => ?_).symm
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h a ha b hb (by omega) (by rw [show b - a = 1 by omega]; simp)
          · exact h b hb a ha (by omega) (by rw [show a - b = 1 by omega]; simp)
      _ ≤ (Finset.Icc 1 ((N + 1) / 2)).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have := Finset.mem_Icc.mp (hA ha)
          simp only [Finset.mem_Icc]; omega
      _ = (N + 1) / 2 := by simp
  · -- The odd numbers: an even difference never divides an odd number.
    have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
    calc (N + 1) / 2 = ((Finset.range ((N + 1) / 2)).image fun k => 2 * k + 1).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ maxCard 1 N := by
          refine card_le_maxCard (fun x hx => ?_) ?_
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
          · simp only [IsAdmissible, Finset.mem_image]
            rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h hd
            rw [show 2 * j + 1 - (2 * i + 1) = 2 * (j - i) by omega] at hd
            have := (dvd_mul_right 2 (j - i)).trans hd
            omega

/--
Erdős observes that when $t=2$ there exists such an $A$ with
$\lvert A\rvert \geq \frac{N}{2}+c\log N$ for some constant $c>0$: take $A$ to be the union
of all odd numbers together with numbers of the shape $2^k$ with $k$ odd.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000081&version=1"]
theorem erdos_635.variants.logarithmic_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsAdmissible 2 A ∧
        (N : ℝ) / 2 + c * Real.log N ≤ A.card := by
  sorry

/-- Rigidity of Erdős's construction for $t=2$: if all odds are retained,
every additional element must be a power of two. Moreover, consecutive
powers of two cannot both be added. -/
@[category research solved, AMS 5 11]
theorem erdos_635.variants.all_odds {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (h : IsAdmissible 2 A)
    (ho : ∀ a ∈ Icc 1 N, Odd a → a ∈ A) :
    (∀ b ∈ A, Even b → ∃ k : ℕ, b = 2 ^ k) ∧
      ∀ b ∈ A, Even b → 2 * b ∉ A := by
  constructor
  · intro b hb he
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hA hb)
    obtain ⟨k, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd (show b ≠ 0 by omega)
    by_cases h1 : m = 1
    · exact ⟨k, by simpa [h1] using heq⟩
    -- The odd part m divides b, so the odd predecessor b - m is forbidden.
    have hd : m ∣ b := ⟨2 ^ k, heq.trans (Nat.mul_comm _ _)⟩
    have hle := Nat.le_of_dvd hl hd
    rw [Nat.odd_iff] at hm
    rw [Nat.even_iff] at he
    have ha := ho (b - m) (mem_Icc.mpr ⟨by omega, by omega⟩) (Nat.odd_iff.mpr (by omega))
    apply (h _ ha _ hb (by omega) ?_).elim
    rwa [show b - (b - m) = m by omega]
  · intro b hb he h2
    have := (mem_Icc.mp (hA hb)).1
    rw [Nat.even_iff] at he
    exact h _ hb _ h2 (by omega) (by rw [show 2 * b - b = b by omega]; exact dvd_mul_left _ _)

end Erdos635
