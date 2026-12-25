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
# Erdős Problem 318

*References:*
  - [erdosproblems.com/318](https://www.erdosproblems.com/318)
  - [ErSt75] Erdős, P. and Straus, E. G., Solution to Problem 387. Nieuw Arch. Wisk. (1975), 183.
  - [Sa75] Sattler, R., Solution to Problem 387. Nieuw Arch. Wisk. (1975), 184-189.
  - [Sa82b] Sattler, R., On Erdős property P₁ for the arithmetical sequence. Nederl. Akad. Wetensch.
    Indag. Math. (1982), 347--352.
  - [ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
    theory. Monographies de L'Enseignement Mathematique (1980).
  - [La26] D. Larsen, [Erdős problem 318](https://github.com/Larsen-Daniel/Erdos-318/blob/main/318.pdf) (2026)
-/

@[expose] public section

open Set Real

namespace Erdos318

/-- A set `A : Set ℕ` is said to have property `P₁` if for any nonconstant sequence
`f : A → {-1, 1}`, one can always select a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, fₙ / n = 0`. This is defined in [Sa82b]. -/
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

set_option linter.style.formal_proof_palomar false in
/-- `ℕ` has property `P₁`. This is proved in [ErSt75]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos318.lean#L761"]
theorem erdos_318.variants.univ : P₁ univ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Sattler proved in [Sa75] that the set of odd numbers has property `P₁`. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos318.lean#L782"]
theorem erdos_318.variants.odd : P₁ {n | Odd n} := by
  sorry

/-- The set of squares does not have property `P₁`. -/
@[category test, AMS 11]
theorem erdos_318.variants.squares : ¬ P₁ ({n | IsSquare n}) := by
  simp only [P₁, not_forall, not_exists, not_and]
  -- Consider the function `f` that sends `1` to `1` and sends all other numbers to `-1`.
  refine ⟨fun n => if n = 1 then 1 else - 1, fun h => ?_, fun h => ?_,
    fun x ⟨y, hy⟩ => ?_, fun S h hs => ?_⟩
  · have : (- 1 : ℝ) = 1 := by simpa using congr_fun h ⟨4, ⟨⟨2, by grind⟩, by grind⟩⟩
    grind
  · have : 1 = (- 1 : ℝ) := by simpa using congr_fun h ⟨1, ⟨IsSquare.one, by grind⟩⟩
    grind
  · by_cases x = 1 <;> grind
  -- Consider two cases: `1 ∈ S` or `1 ∉ S`. In the first case, the finite sum over `S` is bounded
  -- below by `1 - (π ^ 2 / 6 - 1)`, which is positive. In the second case, the finite sum over `S`
  -- is negative.
  by_cases h1 : 1 ∈ S
  · rw [Finset.sum_eq_add_sum_sdiff_singleton 1 _ (by simp [h1]), Finset.sum_congr rfl
      (g := fun n : ℕ => (- 1 : ℝ) / n)]
    · simp only [↓reduceIte, Nat.cast_one, div_self one_ne_zero, ← ne_eq, div_eq_mul_one_div
        (- 1 : ℝ), ← Finset.mul_sum, neg_one_mul (∑ x ∈ S \ {1}, 1 / (x : ℝ)), ← sub_eq_add_neg]
      apply ne_of_gt
      calc
      _ < 1 - (π ^ 2 / 6 - 1) := by
        have : π ^ 2 < 3.15 ^ 2 := by gcongr; exact Real.pi_lt_d2
        linarith
      _ = 1 - (∑' n : ℕ, 1 / (n : ℝ) ^ 2 - 1) := by congr; exact hasSum_zeta_two.tsum_eq.symm
      _ ≤ 1 - ∑ n ∈ S \ {1}, 1 / (n : ℝ) := by
        gcongr
        have : 1 = 1 / ((1 : ℕ) : ℝ) := by norm_cast; grind
        nth_rewrite 3 [this]
        rw [le_sub_iff_add_le, ← Finset.sum_eq_sum_sdiff_singleton_add h1]
        let S' := S.preimage (· ^ 2) (Function.Injective.injOn
          (Nat.pow_left_injective (by decide)))
        have hS' : S'.map ⟨(· ^ 2), Nat.pow_left_injective (by decide)⟩ = S := by
          apply Finset.coe_injective
          have h : (S : Set ℕ) ⊆ Set.range (· ^ 2) :=
            hs.trans (by simp [isSquare_iff_exists_sq, Set.subset_def])
          simpa [S', Set.image_preimage_eq_iff] using h
        rw [← hS', Finset.sum_map, Function.Embedding.coeFn_mk]
        simpa [Nat.cast_pow] using Summable.sum_le_tsum S' (fun _ _ => by positivity) (by simp)
    · intro _ _; grind
  · suffices ∑ n ∈ S, (fun n ↦ if n = 1 then 1 else - 1) n / (n : ℝ) < 0 from by linarith
    refine Finset.sum_neg (fun p hp => ?_) h
    have : p ≠ 1 := by grind
    simp_all [neg_div, zero_lt_iff, (not_iff_not.2 mem_singleton_iff).1 (hs hp).2]

/-- For any infinite set `A` containing exactly one positive even number, `A` does not have
property `P₁`. Sattler [Sa82] credits this observation to Erdős, who presumably found this after
[ErGr80]. The element `0` is not counted, since `P₁` ignores it, and the infinitude hypothesis
excludes degenerate sets such as `{2}`, on which `P₁` holds vacuously. -/
@[category research solved, AMS 11]
theorem erdos_318.variants.contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hA'
  have heA : e ∈ A \ {0} ∧ Even e := (Set.ext_iff.mp he e).mpr rfl
  have hodd : ∀ n ∈ A \ {0}, n ≠ e → Odd n := fun n hn hne ↦
    Nat.not_even_iff_odd.mp fun h ↦ hne ((Set.ext_iff.mp he n).mp ⟨hn, h⟩)
  have key : ∀ T : Finset ℕ, (∀ n ∈ T, Odd n) →
      ∃ a M : ℕ, Odd M ∧ ∑ n ∈ T, (1 : ℝ) / n = a / M := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, 1, odd_one, by simp⟩
    | insert n T hn ih =>
      intro hT
      obtain ⟨a, M, hM, hs⟩ := ih fun m hm ↦ hT m (Finset.mem_insert_of_mem hm)
      have hn' := hT n (Finset.mem_insert_self n T)
      have := hn'.pos.ne'
      have := hM.pos.ne'
      refine ⟨a * n + M, M * n, hM.mul hn', ?_⟩
      rw [Finset.sum_insert hn, hs]
      field_simp
      push_cast
      ring
  obtain ⟨m, hmA, hm⟩ := (hA.sdiff (Set.toFinite {0, e})).nonempty
  have hm' : m ≠ 0 ∧ m ≠ e := by simpa using hm
  intro h
  obtain ⟨S, hSne, hS, hsum⟩ := h (fun n ↦ if n = e then -1 else 1)
    (fun h' ↦ by have := congrFun h' ⟨e, heA.1⟩; norm_num at this)
    (fun h' ↦ by have := congrFun h' ⟨m, hmA, hm'.1⟩; norm_num [hm'.2] at this)
    (by rintro _ ⟨n, rfl⟩; by_cases n = e <;> simp [*])
  by_cases heS : e ∈ S
  · obtain ⟨a, M, hM, hs⟩ := key (S.erase e) fun n hn ↦
      hodd n (hS (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn)
    rw [← Finset.add_sum_erase S _ heS, if_pos rfl,
      Finset.sum_congr rfl fun n hn ↦ by rw [if_neg (Finset.ne_of_mem_erase hn)], hs] at hsum
    have : (e : ℝ) ≠ 0 := by exact_mod_cast heA.1.2
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.pos.ne'
    have hMe : M = a * e := by
      field_simp at hsum
      exact_mod_cast (by linarith : (M : ℝ) = a * e)
    exact Nat.not_even_iff_odd.mpr hM (hMe ▸ heA.2.mul_left a)
  · refine (Finset.sum_pos (fun n hn ↦ ?_) hSne).ne' hsum
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hS hn).2
    simp [show n ≠ e from fun h ↦ heS (h ▸ hn), this]

/-- The odd numbers together with `2` have natural density `1 / 2`. -/
@[category API, AMS 11]
lemma hasDensity_odd_union_two : ({n | Odd n} ∪ {2} : Set ℕ).HasDensity (1 / 2) := by
  have hc (b : ℕ) (hb : 2 < b) : ((({n | Odd n} ∪ {2}) ∩ Iio b).ncard : ℝ) =
      b - ({n : ℕ | Even n} ∩ Iio b).ncard + 1 := by
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (Iio b) {n : ℕ | Even n} (finite_Iio b)
    have e : Iio b \ {n | Even n} = {n | Odd n} ∩ Iio b := by
      ext; simp [Nat.not_even_iff_odd, and_comm]
    have i : ({n | Odd n} ∪ {2}) ∩ Iio b = insert 2 ({n | Odd n} ∩ Iio b) := by
      ext; simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]; grind
    rw [e, ncard_Iio_nat, inter_comm] at h
    rw [i, ncard_insert_of_notMem (by simp) ((finite_Iio b).inter_of_right _)]
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this ⊢
    linarith
  have hE := Nat.hasDensity_even
  simp only [HasDensity, partialDensity, inter_univ, univ_inter, ncard_Iio_nat] at hE ⊢
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).add
    tendsto_one_div_atTop_nhds_zero_nat
  norm_num at hlim
  refine hlim.congr' (Filter.eventually_atTop.2 ⟨3, fun b hb => ?_⟩)
  show _ = (_ : ℝ) / _
  rw [hc b hb]
  have : (b : ℝ) ≠ 0 := by positivity
  field_simp

/-- There exists a set `A` with positive density that does not have property `P₁`.

The density sits in an existential, so `HasPosDensity` is the *stronger* reading here and
weakening it to positive lower density would claim less, which is the opposite of the usual
situation for Erdős' "positive density". It also costs nothing: by
`erdos_318.variants.contain_single_even` a witness only needs exactly one even element, and the
odd numbers together with one even number have density `1 / 2` on the nose. -/
@[category research solved, AMS 11]
theorem erdos_318.parts.i : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A := by
  refine ⟨{n | Odd n} ∪ {2}, ⟨1 / 2, by norm_num, hasDensity_odd_union_two⟩,
    erdos_318.variants.contain_single_even
      (Nat.infinite_of_hasDensity_pos hasDensity_odd_union_two (by norm_num)) ?_⟩
  refine ncard_eq_one.mpr ⟨2, ?_⟩
  ext n
  simp only [mem_sdiff, mem_union, mem_ofPred_eq, mem_singleton_iff]
  grind [Nat.not_even_iff_odd]

set_option linter.style.formal_proof_palomar false in
/-- Every infinite arithmetic progression has property `P₁`. This is proved in [Sa82b]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos318.lean#L599"]
theorem erdos_318.variants.infinite_AP {A : Set ℕ} (hA : A.IsAPOfLength ⊤) : P₁ A := by
  sorry

/--
Does the set of squares excluding 1 have property `P₁`?

Larsen [La26] proved that this set does have property `P₁`.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000040"]
theorem erdos_318.parts.ii : P₁ ({n | IsSquare n} \ {1}) := by
  sorry

end Erdos318
