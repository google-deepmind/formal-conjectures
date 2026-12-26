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
# Erdős Problem 1172

*References:*
- [erdosproblems.com/1172](https://www.erdosproblems.com/1172)
- [ErRa56] Erdős, P. and Rado, R., *A partition calculus in set theory*.
  Bull. Amer. Math. Soc. (1956), 427–489.

This file states the three partition questions under GCH. The fourth question asks for
consistency with GCH and is not included here.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1172

/--
**Erdős–Hajnal Problem 1172, Part 1.** Does GCH imply
$\omega_3 \to (\omega_2, \omega_1 + 2)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part1 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 2.** Does GCH imply
$\omega_3 \to (\omega_2 + \omega_1, \omega_2 + \omega)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part2 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 3.** Does GCH imply
$\omega_2 \to (\omega_1^{\omega+2} + 2, \omega_1 + 2)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part3 :
    GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  sorry

/--
**Erdős–Rado theorem** [ErRa56] specialized under GCH:
$\omega_2 \to (\omega_1 + 1, \omega_1 + 1)^2$. Under GCH, $(2^{\aleph_0})^+ = \aleph_2$,
so the Erdős–Rado theorem at $\kappa = \aleph_0$ gives a monochromatic clique of order
type $\omega_1 + 1$ in any 2-coloring of $K_{\omega_2}$. The statements in Problem 1172
seek strictly larger homogeneous sets and represent open extensions of this theorem.
-/
@[category research solved, AMS 5]
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  intro R B hc; by_contra! hn
  let V := (ω_ 2).ToType
  let G : Bool → SimpleGraph V := fun b => if b then R else B
  let D (s : Bool → Set ℕ) := Σ b, s b
  have card : #(WType D) ≤ 𝔠 := by
    refine WType.cardinalMk_le_of_le ((sum_le_mk_mul_iSup _).trans ?_)
    have p {α : Type} [Countable α] : 𝔠 ^ #α ≤ 𝔠 :=
      (power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0
    simp only [mk_arrow, Cardinal.lift_id, mk_set, mk_nat, two_power_aleph0]
    exact (mul_le_mul' p (ciSup_le' fun _ => p)).trans_eq continuum_mul_self
  let : Nonempty V := nonempty_toType_iff.mpr (omega_pos _).ne'
  let := WellFoundedLT.toOrderBot V; let := WellFoundedLT.conditionallyCompleteLinearOrderBot V
  let read := WType.elim (β := D) V fun p => sInf {z | ∀ i, (G i.1).Adj (p.2 i) z}
  suffices Function.Surjective read by
    have h := (lift_mk_le_lift_mk_of_surjective this).trans (Cardinal.lift_le.mpr card)
    simp [V, show 𝔠 = ℵ_ 1 from hGCH.toCH] at h
  intro y; induction y using WellFoundedLT.induction with | ind y ih
  have aux (b : Bool) : ∃ s : Set ℕ, ∃ f : s → V, (∀ i, f i < y ∧ (G b).Adj (f i) y) ∧
      ∀ x < y, (G b).Adj x y → ¬ ∀ i, (G b).Adj (f i) x := by
    let r := fun x z => x ≤ y ∧ z ≤ y ∧ (G b).Adj x z
    obtain ⟨M, hm, hy⟩ := (IsChain.singleton (r := r) (a := y)).exists_maxChain
    let Y : M := ⟨y, hy rfl⟩
    have pair : (G b).IsClique M := fun _ a _ z n => (hm.1 a z n).elim (·.2.2) (·.2.2.symm)
    have small : typeLT M ≤ ω_ 1 := by
      by_contra! h
      obtain ⟨g⟩ := type_le_iff'.mp ((type_toType (ω_ 1 + 1)).le.trans (Order.succ_le_of_lt h))
      have hg : StrictMono (fun i => (g i).val) := fun _ _ hi => g.map_rel_iff.mpr hi
      have H := pair.subset (Set.range_comp_subset_range g Subtype.val |>.trans (by simp))
      have ht := (hg.orderIso _).ordinalType_congr.symm.trans (type_toType _)
      cases b <;> [exact hn.2 _ H ht; exact hn.1 _ H ht]
    have : Countable (Set.Iio Y) := by
      rw [← mk_le_aleph0_iff, ← card_type LT.lt, type_Iio_lt, card_le_iff, succ_aleph0, ord_aleph]
      exact (typein_lt_type _ Y).trans_le small
    let E := Equiv.ofInjective _ (nonempty_embedding_nat (Set.Iio Y)).some.injective
    refine ⟨_, fun i => (E.symm i).1.1, fun i => ⟨(E.symm i).2,
      pair (E.symm i).1.2 Y.2 (ne_of_lt (E.symm i).2)⟩, ?_⟩
    intro x hx hxy h
    have all (z : V) (hz : z ∈ M) : r z x := by
      by_cases ne : z = y; · subst z; exact ⟨le_rfl, hx.le, hxy.symm⟩
      have l : z ≤ y := (hm.1 hz Y.2 ne).elim (·.1) (·.2.1)
      exact ⟨l, hx.le, by simpa using h (E ⟨⟨z, hz⟩, l.lt_of_ne ne⟩)⟩
    have eq := hm.2 (hm.1.insert fun z hz _ => Or.inr (all z hz)) (Set.subset_insert x M)
    exact (all x (by rw [eq]; exact Set.mem_insert x M)).2.2.ne rfl
  choose s f hf using aux
  choose w hw using fun i : D s => ih (f i.1 i.2) ((hf i.1).1 i.2).1
  refine ⟨WType.mk s w, IsLeast.csInf_eq ?_⟩
  unfold read at hw; simp only [hw]
  refine ⟨fun i => ((hf i.1).1 i.2).2, fun x h => le_of_not_gt fun hx => ?_⟩
  have a : (R ⊔ B).Adj x y := by simpa [hc.sup_eq_top] using hx.ne
  exact a.elim (fun hR => (hf true).2 x hx hR fun i => h ⟨true, i⟩)
    (fun hB => (hf false).2 x hx hB fun i => h ⟨false, i⟩)

end Erdos1172
