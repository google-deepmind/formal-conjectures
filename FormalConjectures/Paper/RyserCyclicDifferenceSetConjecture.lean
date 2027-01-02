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
# Ryser's conjecture on cyclic difference sets

A $(v, k, \lambda)$-difference set in a group of order $v$ is a $k$-element subset in which every
non-identity element occurs equally often as a quotient of two elements of the set. Ryser
conjectured that if the group is cyclic and the difference set is nontrivial, then
$\gcd(v, k - \lambda) = 1$.

The circulant Hadamard conjecture is the special case $v = 4(k - \lambda)$. That special case was
settled in 2026. The general cyclic conjecture remains open.

*References:*
- [Ry63] H. J. Ryser, *Combinatorial Mathematics*, Carus Mathematical Monographs **14**,
  Mathematical Association of America, 1963.
- [OAI26] OpenAI, *The circulant Hadamard conjecture*, 2026.
-/

@[expose] public section

namespace RyserCyclicDifferenceSetConjecture

/-- `D` is a cyclic `(v, k, lam)`-difference set when `|D| = k` and every nonzero residue occurs
exactly `lam` times as a difference of elements of `D`. -/
def IsCyclicDifferenceSet (v k lam : ℕ) [NeZero v] (D : Finset (ZMod v)) : Prop :=
  D.card = k ∧ ∀ g : ZMod v, g ≠ 0 → ((D ×ˢ D).filter fun p => p.1 - p.2 = g).card = lam

/-- The number of ordered pairs from `D` with a nonzero difference is `k * (k - 1)`. -/
@[category API, AMS 5 20]
lemma card_nonzero_differences {v k : ℕ} [NeZero v] {D : Finset (ZMod v)} (hD : D.card = k) :
    ((D ×ˢ D).filter fun p => p.1 - p.2 ≠ 0).card = k * (k - 1) := by
  have hdiag : ((D ×ˢ D).filter fun p => p.1 - p.2 = 0).card = k := by
    have himage : (D ×ˢ D).filter (fun p => p.1 - p.2 = 0) = D.image fun x => (x, x) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hdiff⟩
        exact ⟨p.1, h1, Prod.ext rfl (sub_eq_zero.mp hdiff)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨hx, hx⟩, sub_self _⟩
    rw [himage, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h, hD]
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := D ×ˢ D) (fun p => p.1 - p.2 = 0)
  have hprod : (D ×ˢ D).card = k * k := by simp [hD]
  have hnot : ((D ×ˢ D).filter fun p => ¬ p.1 - p.2 = 0) =
      ((D ×ˢ D).filter fun p => p.1 - p.2 ≠ 0) := by
    ext p
    simp
  have hmul : k * k = k * (k - 1) + k := by
    cases k with
    | zero => simp
    | succ k =>
      simp [Nat.succ_mul, Nat.mul_succ, Nat.add_comm]
  rw [hnot] at hsplit
  omega

/-- The fundamental counting identity: `k * (k - 1) = lam * (v - 1)`. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_param_eq {v k lam : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : IsCyclicDifferenceSet v k lam D) :
    k * (k - 1) = lam * (v - 1) := by
  have hcount : ((D ×ˢ D).filter fun p => p.1 - p.2 ≠ 0).card =
      ∑ g ∈ Finset.univ.erase (0 : ZMod v),
        ((D ×ˢ D).filter fun p => p.1 - p.2 = g).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨hp, hne⟩
        exact ⟨p.1 - p.2, hne, hp, rfl⟩
      · rintro ⟨g, hne, hp, rfl⟩
        exact ⟨hp, hne⟩
    · intro g _ g' _ hne
      refine Finset.disjoint_filter.mpr ?_
      intro p _ hp hp'
      exact hne (hp.symm.trans hp')
  have hconst : ∑ g ∈ Finset.univ.erase (0 : ZMod v),
      ((D ×ˢ D).filter fun p => p.1 - p.2 = g).card = lam * (v - 1) := by
    have hcard : (Finset.univ.erase (0 : ZMod v)).card = v - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_congr rfl fun g hg => hD.2 g (Finset.ne_of_mem_erase hg), Finset.sum_const,
      hcard, Nat.nsmul_eq_mul, mul_comm]
  rw [← card_nonzero_differences hD.1, hcount, hconst]

/-- In a nontrivial cyclic difference set, `lam < k`, so the order `k - lam` is positive. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_lam_lt_k {v k lam : ℕ} [NeZero v] (hk : 1 < k) (hv : k + 1 < v)
    {D : Finset (ZMod v)} (hD : IsCyclicDifferenceSet v k lam D) : lam < k := by
  have hparam := cyclicDifferenceSet_param_eq hD
  by_contra hle
  have hk_le : k ≤ lam := Nat.le_of_not_gt hle
  have : k * (k - 1) ≥ k * (v - 1) := by
    rw [hparam]
    exact Nat.mul_le_mul_right _ hk_le
  have hkpos : 0 < k := Nat.zero_lt_of_lt hk
  have : k - 1 ≥ v - 1 := Nat.le_of_mul_le_mul_left this hkpos
  omega

/-- Translation preserves the cyclic difference set property. -/
@[category test, AMS 5 20]
theorem isCyclicDifferenceSet_image_add {v k lam : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (a : ZMod v) (hD : IsCyclicDifferenceSet v k lam D) :
    IsCyclicDifferenceSet v k lam (D.image (· + a)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective a), hD.1]
  · intro g hg
    have hmap :
        ((D.image (· + a) ×ˢ D.image (· + a)).filter fun p => p.1 - p.2 = g) =
          ((D ×ˢ D).filter fun p => p.1 - p.2 = g).image fun p => (p.1 + a, p.2 + a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨x, hx, hxeq⟩, ⟨y, hy, hyeq⟩⟩, hdiff⟩
        refine ⟨(x, y), ⟨⟨hx, hy⟩, ?_⟩, ?_⟩
        · rw [← hxeq, ← hyeq] at hdiff
          simpa [add_sub_add_right_eq_sub] using hdiff
        · exact Prod.ext hxeq hyeq
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hdiff⟩, rfl⟩
        refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
        simpa [add_sub_add_right_eq_sub] using hdiff
    rw [hmap, Finset.card_image_of_injective, hD.2 g hg]
    intro p q hpq
    exact Prod.ext (add_right_cancel (congrArg Prod.fst hpq))
      (add_right_cancel (congrArg Prod.snd hpq))

/-- The Singer set `{1, 2, 4}` is a cyclic `(7, 3, 1)`-difference set. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_fano :
    IsCyclicDifferenceSet 7 3 1 ({1, 2, 4} : Finset (ZMod 7)) := by
  refine ⟨by decide, ?_⟩
  intro g hg
  fin_cases g
  · exact (hg rfl).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- The Fano parameters satisfy Ryser's coprimality condition. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_fano_coprime : Nat.Coprime 7 (3 - 1) := by
  decide

/-- The set `{0, 1, 3, 9}` is a cyclic `(13, 4, 1)`-difference set. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_biplane :
    IsCyclicDifferenceSet 13 4 1 ({0, 1, 3, 9} : Finset (ZMod 13)) := by
  refine ⟨by decide, ?_⟩
  intro g hg
  fin_cases g
  · exact (hg rfl).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- The `(13, 4, 1)` parameters satisfy Ryser's coprimality condition. -/
@[category test, AMS 5 20]
theorem cyclicDifferenceSet_biplane_coprime : Nat.Coprime 13 (4 - 1) := by
  decide

/--
Ryser's conjecture. Every nontrivial cyclic `(v, k, lam)`-difference set satisfies
`gcd(v, k - lam) = 1`.
-/
@[category research open, AMS 5 20]
theorem ryser_cyclic_difference_set_conjecture :
    ∀ (v k lam : ℕ) [NeZero v], 1 < k → k + 1 < v →
      ∀ D : Finset (ZMod v), IsCyclicDifferenceSet v k lam D → Nat.Coprime v (k - lam) := by
  sorry

end RyserCyclicDifferenceSetConjecture
