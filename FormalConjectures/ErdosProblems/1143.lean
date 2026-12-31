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
# Erdős Problem 1143

*References:*
- [erdosproblems.com/1143](https://www.erdosproblems.com/1143)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet for the conference “Paul Erdős
  and his mathematics”, Budapest, 1999, §1.8.
  [PDF](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf)
- [Er78] Erdős, P., *Problems and results in combinatorial analysis and combinatorial number
  theory*. Congressus Numerantium XXI (1978), 29–40, §6.
  [PDF, Theorem 1](https://www.renyi.hu/~p_erdos/1978-36.pdf#page=8)
- [Ru95] Ruzsa, I. Z., *Few multiples of many primes*. Studia Sci. Math. Hungar. 30 (1995),
  123–125. [PDF, theorem on p. 123](https://real-j.mtak.hu/5473/1/StudScientMath_30.pdf#page=125)
- [GrTa08] Green, B. and Tao, T., *The primes contain arbitrarily long arithmetic
  progressions*. Ann. of Math. 167 (2008), 481–547. [Preprint](https://arxiv.org/abs/math/0404188)
- [Pl26] Plasma AI, [The prime-multiple block extremum between two and
  three](https://erdosproblems.ai/wiki/theory/number_theory/L37_prime_multiple_block_extremum).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos1143

/-- The distinct multiples of members of `P` among `a + 1, …, a + k`. -/
def multiples (P : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (Finset.Ioc a (a + k)).filter fun x ↦ ∃ p ∈ P, p ∣ x

/-- The minimum number of distinct multiples over all intervals of `k` positive integers. -/
noncomputable def F (P : Finset ℕ) (k : ℕ) : ℕ :=
  sInf (Set.range fun a ↦ (multiples P a k).card)

/-- The smallest value of `F` over all nonempty sets of `u` primes, for an interval of length
$\lfloor\alpha\max P\rfloor$. Its value is zero at `u = 0`. -/
noncomputable def extremal (α : ℝ) (u : ℕ) : ℕ :=
  sInf {r | ∃ (P : Finset ℕ) (hP : P.Nonempty),
    P.card = u ∧ (∀ p ∈ P, p.Prime) ∧ F P ⌊α * P.max' hP⌋₊ = r}

noncomputable def erdos_1143.answer (α : ℝ) : ℕ → ℝ := sorry

/--
Let $p_1<\cdots<p_u$ be primes and let $k\geq 1$. Let $F_k(p_1,\ldots,p_u)$ be such that every
interval of $k$ positive integers contains at least $F_k(p_1,\ldots,p_u)$ multiples of at least
one of the $p_i$.

Estimate $F_k(p_1,\ldots,p_u)$, particularly in the range $k=\alpha p_u$ for constant $\alpha>2$.
Here the remaining range $\alpha\geq 3$ asks for the order of magnitude of the minimum over all
sets of $u$ primes, with the interval length rounded down to an integer.
-/
@[category research open, question value, AMS 11]
theorem erdos_1143 (α : ℝ) (hα : 3 ≤ α) :
    (fun u ↦ (extremal α u : ℝ)) =Θ[atTop] erdos_1143.answer α := by
  sorry

/-- The interval count is at least $2\sqrt{|P|}$ when its length is at least twice the
largest modulus. This argument also applies to distinct positive moduli that are composite. -/
@[category research solved, AMS 11]
theorem erdos_1143.variants.lower (P : Finset ℕ) (k M : ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ M) (hk : 2 * M ≤ k) : 4 * P.card ≤ (F P k) ^ 2 := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (s := Set.range fun a ↦ (multiples P a k).card)
    (Set.range_nonempty _)
  change (multiples P a k).card = F P k at ha
  rw [← ha]
  let S := multiples P a k
  let L := S.filter (· ≤ a + M)
  let R := S.filter (¬ · ≤ a + M)
  let last (p : ℕ) := a + M - (a + M) % p
  have hcard : P.card ≤ (L ×ˢ R).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (last p, last p + p)) ?_ ?_
    · intro p hp
      have hp' : p ∈ P := hp
      obtain ⟨hpos, hle⟩ := hP p hp'
      have hmod := Nat.mod_lt (a + M) hpos
      have hdiv : p ∣ last p := by
        dsimp [last]
        have h := Nat.div_add_mod (a + M) p
        exact ⟨(a + M) / p, by omega⟩
      have hnext := dvd_add hdiv (dvd_refl p)
      have hleft : last p ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ⟨p, hp', hdiv⟩⟩
        all_goals dsimp [last]; omega
      have hright : last p + p ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ⟨p, hp', hnext⟩⟩
        all_goals dsimp [last]; omega
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hleft, ?_⟩,
        Finset.mem_filter.mpr ⟨hright, ?_⟩⟩
      all_goals dsimp [last]; omega
    · intro p _ q _ heq
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      dsimp only at hx hy
      omega
  have hpartition : L.card + R.card = S.card :=
    Finset.card_filter_add_card_filter_not (· ≤ a + M)
  rw [Finset.card_product] at hcard
  change 4 * P.card ≤ S.card ^ 2
  have hsquare : 4 * (L.card * R.card) ≤ (L.card + R.card) ^ 2 := by
    nlinarith [sq_nonneg ((L.card : ℤ) - R.card)]
  rw [hpartition] at hsquare
  omega

/--
For $2\leq\alpha<3$, the minimum over all sets of $u$ primes is $\lceil 2\sqrt{u}\rceil$.
Erdős and Selfridge proved the square case in [Er78, Theorem 1]. The same construction uses a
rectangular array of primes for general $u$ [Pl26]. The array can also be obtained from an
arithmetic progression of primes [GrTa08].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000002"]
theorem erdos_1143.variants.short (α : ℝ) (hα : 2 ≤ α) (hα' : α < 3)
    (u : ℕ) (hu : 0 < u) : extremal α u = ⌈2 * Real.sqrt u⌉₊ := by
  sorry

/--
Ruzsa [Ru95] gives an upper bound of order $(u\log u)^{1-1/r}$ for the minimum over all sets
of `u` primes at any fixed integer ratio $r\ge 3$. This bound is $o(u)$, which answers Erdős's
question about sparse blocks of arbitrarily large fixed ratio [Er78, p. 36].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000002"]
theorem erdos_1143.variants.ruzsa (r : ℕ) (hr : 3 ≤ r) :
    (fun u ↦ (extremal r u : ℝ)) =O[atTop]
      fun u ↦ ((u : ℝ) * Real.log u) ^ (1 - (r : ℝ)⁻¹) := by
  sorry

end Erdos1143
