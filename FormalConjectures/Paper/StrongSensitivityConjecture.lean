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
# Strong Sensitivity Conjecture (`bs(f) ≤ s(f)^2`)

This file formalizes the *strong* sensitivity conjecture, asserting:

For every Boolean function `f : {0,1}^n → {0,1}`,
`bs(f) ≤ s(f)^2`,
where bs(f) denotes block sensitivity and s(f) denotes sensitivity.

Huang's theorem proves a *quartic* upper bound, `bs(f) ≤ s(f)^4`, thereby
resolving the most widely known form of the sensitivity conjecture.

We now ask whether a stronger upper bound holds. Interestingly, the original
paper of Nisan and Szegedy, where the sensitivity conjecture first appeared,
already speculated that a *quadratic* upper bound might be the correct
relation. On the lower bound side, Rubinstein
(https://link.springer.com/article/10.1007/BF01200762) constructed Boolean functions
exhibiting the first quadratic separation. The best gap known before [OAI26],
due to Ambainis and Sun (https://arxiv.org/abs/1108.3494), was
`bs(f) ≥ (2/3)⋅s(f)^2`.

In September 2026 an internal OpenAI model disproved the quadratic bound [OAI26]: it
constructs total Boolean functions with `bs(f) / s(f)^2` arbitrarily large.

*References:*
* [OAI26] [A superquadratic separation between sensitivity and block sensitivity](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026/paper.pdf)
  by OpenAI, OpenAI Math Release preprint (2026)
* [Induced Subgraphs of Hypercubes and a Proof of the Sensitivity Conjecture](https://arxiv.org/abs/1907.00847)
  by Hao Huang (see Section 3, Concluding Remarks)
* [Variations on the Sensitivity Conjecture](https://arxiv.org/abs/1011.0354)
  by Pooya Hatami, Raghav Kulkarni, and Denis Pankratov (see Question 3.1)
* [On the Degree of Boolean Functions as Real Polynomials](https://link.springer.com/article/10.1007/BF01263419)
  by Noam Nisan, and Mario Szegedy (see Section 4, Open Problems)
-/

@[expose] public section

namespace StrongSensitivityConjecture

open Finset Function

section Sensitivity

variable {n : ℕ}

/-- Flip operator,
`flip x B` returns input `x` with bits in block `B` inverted. -/
def flip (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- Local sensitivity s(f,x),
number of indices where flipping one bit changes the value of `f`. -/
def sensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  #{i | f (flip x {i}) ≠ f x}

/-- Global sensitivity s(f),
maximum sensitivity of `f` over all inputs. -/
def sensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (sensitivityAt f)

/-- Check validity of block collection (disjoint and sensitive),
A collection of blocks `cB` is valid for `f` at `x` if the blocks are
disjoint and flipping any block changes `f(x)`. -/
def IsValidBlockConfig (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (cB : Finset (Finset (Fin n))) : Prop :=
  (cB : Set (Finset (Fin n))).PairwiseDisjoint id ∧
  ∀ B ∈ cB, f (flip x B) ≠ f x

/-- Local block sensitivity bs(f,x),
maximum size of a collection of sensitive, disjoint blocks for `f` at `x`. -/
noncomputable def blockSensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  open scoped Classical in
  Finset.sup {cB | IsValidBlockConfig f x cB} card

/-- Global block sensitivity of `f`,
maximum block sensitivity of `f` over all inputs. -/
noncomputable def blockSensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (blockSensitivityAt f)

set_option linter.style.formal_proof_palomar false in
/-- Strong Sensitivity Conjecture,
for every Boolean function `f : {0,1}^n → {0,1}`,
`bs(f) ≤ s(f)^2`.

We call this the *strong* sensitivity conjecture because the original sensitivity
conjecture only asked for a polynomial bound in terms of `s(f)`. Huang's
celebrated result (often called the sensitivity theorem) gives a quartic bound,
`bs(f) ≤ s(f)^4`, thereby settling the original conjecture.

The quadratic bound is false. This was disproved by an internal OpenAI model in September 2026
[OAI26]; see the linked Lean proof. -/
@[category research solved, AMS 68, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Sensitivity/Separation.lean#L12"]
theorem strong_sensitivity_conjecture :
    ¬ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), blockSensitivity f ≤ sensitivity f ^ 2 := by
  sorry


/-- Simple test example.
For multiples of four with $n \ge 12$, this Boolean function has block sensitivity
strictly greater than its sensitivity. Source:
[Nisan1989](https://dl.acm.org/doi/10.1145/73007.73038).

`nisanExample(x) = 1` iff the Hamming weight of $x$ is either
$n/2$ or $n/2 + 1$.
The function is symmetric, so its value only depends on the Hamming weight
of the input. -/
@[category test, AMS 68]
def nisanExample (n : ℕ) (x : Fin n → Bool) : Bool :=
  let w := #{i | x i}
  decide ((w : ℚ) ∈ ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))

/-- Assuming `n` is a positive multiple of 4, the sensitivity of `nisanExample`
is $n/2 + 2$. It is achieved by any $x$ with Hamming weight $n/2 + 2$: flipping
any of its $n/2 + 2$ one-bits moves the input into the accepting layer of weight $n/2 + 1$. -/
@[category test, AMS 68]
lemma nisanExample_sensitivity (n : ℕ) (hn : 4 ∣ n) (hn_pos : 0 < n) :
    sensitivity (nisanExample n) = n / 2 + 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := by omega
  have hdiv : 4 * k / 2 = 2 * k := by omega
  have hnisan : ∀ x : Fin (4 * k) → Bool,
      nisanExample (4 * k) x = true ↔ #{i | x i} = 2 * k ∨ #{i | x i} = 2 * k + 1 := by
    intro x
    unfold nisanExample
    rw [decide_eq_true_eq, mem_insert, mem_singleton]
    have hq : ((4 * k : ℕ) : ℚ) / 2 = (2 * k : ℚ) := by push_cast; ring
    rw [hq]
    constructor <;> rintro (h | h)
    · left; exact_mod_cast h
    · right; exact_mod_cast (show (#{i | x i} : ℚ) = ((2 * k + 1 : ℕ) : ℚ) by push_cast; linarith)
    · left; exact_mod_cast h
    · right; rw [h]; push_cast; ring
  have hflip_t : ∀ (x : Fin (4 * k) → Bool) (i : Fin (4 * k)),
      x i = true → #{j | flip x {i} j} = #{j | x j} - 1 := by
    intro x i hi
    have heq : Finset.univ.filter (fun j => flip x {i} j = true) =
        (Finset.univ.filter (fun j => x j = true)).erase i := by
      ext j; by_cases hji : j = i <;> simp [flip, hji, hi]
    rw [heq]
    exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hflip_f : ∀ (x : Fin (4 * k) → Bool) (i : Fin (4 * k)),
      x i = false → #{j | flip x {i} j} = #{j | x j} + 1 := by
    intro x i hi
    have heq : Finset.univ.filter (fun j => flip x {i} j = true) =
        insert i (Finset.univ.filter (fun j => x j = true)) := by
      ext j; by_cases hji : j = i <;> simp [flip, hji, hi]
    rw [heq, Finset.card_insert_of_notMem (by simp [hi])]
  have hupper : sensitivity (nisanExample (4 * k)) ≤ 2 * k + 2 := by
    refine Finset.sup_le fun x _ => ?_
    set w := #{j | x j}
    have hw : w ≤ 4 * k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hfalse : ∀ f : Fin (4 * k) → Bool,
        nisanExample (4 * k) f = false ↔ ¬nisanExample (4 * k) f = true := by
      intro f; cases nisanExample (4 * k) f <;> simp
    by_cases hgt : 2 * k + 2 < w
    · have hempty : Finset.univ.filter
          (fun i => nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hne
        have hfx : nisanExample (4 * k) x = false := (hfalse _).2 (by rw [hnisan]; omega)
        have hff : nisanExample (4 * k) (flip x {i}) = false := by
          rw [hfalse, hnisan]
          cases hi : x i
          · rw [hflip_f x i hi]; omega
          · rw [hflip_t x i hi]; omega
        exact hne (hff.trans hfx.symm)
      simp [sensitivityAt, hempty]
    · by_cases hmid : w = 2 * k - 1 ∨ w = 2 * k + 1
      · have hsub : Finset.univ.filter
            (fun i => nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) ⊆
            Finset.univ.filter (fun i => x i = false) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnt
          have ht : x i = true := Bool.eq_true_of_not_eq_false hnt
          apply hi.2
          rcases hmid with hw1 | hw2
          · have hfx : nisanExample (4 * k) x = false := (hfalse _).2 (by rw [hnisan]; omega)
            have hff : nisanExample (4 * k) (flip x {i}) = false := by
              rw [hfalse, hnisan, hflip_t x i ht]; omega
            exact hff.trans hfx.symm
          · have hfx : nisanExample (4 * k) x = true := (hnisan x).2 (Or.inr hw2)
            have hff : nisanExample (4 * k) (flip x {i}) = true := by
              rw [hnisan, hflip_t x i ht]; omega
            exact hff.trans hfx.symm
        have hcomp : #{j | x j = false} + w = 4 * k := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (4 * k))))
            (p := fun j => x j = true)
          simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at this
          omega
        exact (Finset.card_le_card hsub).trans (by omega)
      · have hsub : Finset.univ.filter
            (fun i => nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) ⊆
            Finset.univ.filter (fun i => x i = true) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnt
          have hf : x i = false := Bool.eq_false_of_not_eq_true hnt
          apply hi.2
          by_cases hw2k : w = 2 * k
          · have hfx : nisanExample (4 * k) x = true := (hnisan x).2 (Or.inl hw2k)
            have hff : nisanExample (4 * k) (flip x {i}) = true := by
              rw [hnisan, hflip_f x i hf]; omega
            exact hff.trans hfx.symm
          · have hfx : nisanExample (4 * k) x = false := (hfalse _).2 (by rw [hnisan]; omega)
            have hff : nisanExample (4 * k) (flip x {i}) = false := by
              rw [hfalse, hnisan, hflip_f x i hf]; omega
            exact hff.trans hfx.symm
        exact (Finset.card_le_card hsub).trans (by omega)
  have hlower : 2 * k + 2 ≤ sensitivity (nisanExample (4 * k)) := by
    let x0 : Fin (4 * k) → Bool := fun i => decide (i.val < 2 * k + 2)
    have hx0_w : #{j | x0 j} = 2 * k + 2 := by
      rw [← Finset.card_range (2 * k + 2)]
      refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro j hj; simp [x0] at hj; exact Finset.mem_range.2 hj
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, by simp [x0, hb], rfl⟩
    have hsub : Finset.univ.filter (fun j => x0 j = true) ⊆ Finset.univ.filter
        (fun i => nisanExample (4 * k) (flip x0 {i}) ≠ nisanExample (4 * k) x0) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hff : nisanExample (4 * k) (flip x0 {i}) = true := by
        rw [hnisan, hflip_t x0 i hi.2, hx0_w]; omega
      have hfx : nisanExample (4 * k) x0 = false := by
        cases h : nisanExample (4 * k) x0 with
        | false => rfl
        | true => rw [hnisan, hx0_w] at h; omega
      simp [hff, hfx]
    have hle := Finset.card_le_card hsub
    rw [hx0_w] at hle
    exact hle.trans (Finset.le_sup (f := sensitivityAt (nisanExample (4 * k))) (Finset.mem_univ x0))
  rw [hdiv]
  exact le_antisymm hupper hlower

/-- Assuming `n` is a multiple of 4 and $n \ge 8$, the block sensitivity of
`nisanExample` is $3n/4$, achieved by any $x$ with Hamming weight $n/2$.
An optimal block configuration uses all $n/2$ one-bits as singleton blocks
and forms $n/4$ disjoint size-2 blocks from the zero-bits. -/
@[category test, AMS 68]
lemma nisanExample_blockSensitivity (n : ℕ) (hn : 4 ∣ n) (hn_large : 8 ≤ n) :
    blockSensitivity (nisanExample n) = 3 * n / 4 := by
  sorry

end Sensitivity
end StrongSensitivityConjecture
