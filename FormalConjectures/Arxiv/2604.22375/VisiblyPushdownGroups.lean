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
# Visibly pushdown sets in groups

*Reference:* [arxiv/2604.22375](https://arxiv.org/abs/2604.22375)
**Visibly Pushdown Languages in Groups**
by *Laura Ciobanu, Daniel Turaev*

Let $G = \langle X \rangle$ be a group with a finite generating set $X$. The alphabet
$\Sigma = X \cup X^{-1}$ has two formal letters $x$ and $x^{-1}$ for each $x \in X$, and
$\pi : \Sigma^* \to G$ is the canonical projection. A set $S \subseteq G$ is
$\mathrm{VPL}^\forall$ if its full preimage $\pi^{-1}(S)$ is a visibly pushdown language over some
split of $\Sigma$ into call, internal and return letters (`Language.IsVPL`). It is
*recognisable* if $\pi^{-1}(S)$ is regular.

Every recognisable set is $\mathrm{VPL}^\forall$, with all letters internal (Remark 1).
Conjecture 1 asks for the converse in every group, proved below in `isRegular_preimage_of_isVPL`.
Theorem 2 proves it for every split that is not symmetric. Theorem 1 is the case $S = \{1\}$:
a group whose word problem is visibly pushdown is finite.

The numbering follows version 1 of the arXiv paper.
-/

@[expose] public section

namespace Arxiv.«2604.22375»

variable {G : Type*} [Group G]

/-- The group element of a letter of $\Sigma$: `(x, true)` stands for $x$ and `(x, false)` for
$x^{-1}$. -/
def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

/-- The formal inverse of a letter of $\Sigma$. -/
def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

/-- The canonical projection $\pi : \Sigma^* \to G$. -/
def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

/-- The full preimage $\pi^{-1}(S) \subseteq \Sigma^*$ of a set $S \subseteq G$. -/
def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

/-- A split of $\Sigma$ into call, internal and return letters is *symmetric* if every call
letter has infinite order in $G$, the formal inverse of every call letter is a return letter, and
the formal inverse of every return letter is a call letter. -/
def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

/-- Every recognisable set is $\mathrm{VPL}^\forall$ (Remark 1): a regular language is visibly
pushdown when every letter is internal. -/
@[category test, AMS 20 68]
theorem isVPL_preimage_of_isRegular (X S : Set G) (h : (preimage X S).IsRegular) :
    (preimage X S).IsVPL :=
  h.isVPL

/--
**Theorem 1 (Ciobanu-Turaev, 2026).** If the word problem $\pi^{-1}(1)$ of a group $G$ with a
finite generating set $X$ is a visibly pushdown language, then $G$ is finite.

The paper also assumes $G \neq 1$, which is not needed here. It concludes as well that the word
problem is regular, which then follows from Anisimov's theorem.
-/
@[category research solved, AMS 20 68, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000095"]
theorem finite_of_isVPL_preimage_one (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G := by
  sorry

/--
**Theorem 2 (Ciobanu-Turaev, 2026).** Let $G$ be a group with a finite generating set $X$, and
fix a split of $\Sigma$ into call, internal and return letters that is not symmetric. If
$\pi^{-1}(S)$ is a visibly pushdown language over this split, then $S$ is recognisable.
-/
@[category research solved, AMS 20 68]
theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular := by
  have _ := hX; have _ := hkind
  have hsurj : Function.Surjective (proj X) := by
    have hinv : ∀ u : List (X × Bool), proj X (u.map letterInv).reverse = (proj X u)⁻¹ := by
      intro u
      induction u with
      | nil => simp [proj]
      | cons a u ih =>
        have ha : letterVal (letterInv a) = (letterVal a)⁻¹ := by
          rcases a with ⟨x, b⟩; cases b <;> simp [letterVal, letterInv]
        simp only [List.map_cons, List.reverse_cons, proj, List.map_append, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ha]
        rw [← proj, ih]; rfl
    intro g
    refine Subgroup.closure_induction (p := fun g _ => ∃ w, proj X w = g)
      (fun x hx => ⟨[(⟨x, hx⟩, true)], by simp [proj, letterVal]⟩)
      ⟨[], by simp [proj]⟩
      (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u ++ v, by rw [← hu, ← hv]; simp [proj]⟩)
      (fun _ _ ⟨u, hu⟩ => ⟨(u.map letterInv).reverse, by rw [hinv, hu]⟩)
      (hgen ▸ Subgroup.mem_top g)
  exact h.isRegular_of_group_preimage letterVal hsurj S

/--
**Conjecture 1 (Ciobanu-Turaev, 2026).** In every group, every $\mathrm{VPL}^\forall$ set is
recognisable: if $G$ has a finite generating set $X$ and the full preimage $\pi^{-1}(S)$ of
$S \subseteq G$ is a visibly pushdown language, then $\pi^{-1}(S)$ is regular.
-/
@[category research solved, AMS 20 68]
theorem isRegular_preimage_of_isVPL (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular := by
  have _ := hX
  obtain ⟨_, hkind⟩ := h
  have hsurj : Function.Surjective (proj X) := by
    have hinv : ∀ u : List (X × Bool), proj X (u.map letterInv).reverse = (proj X u)⁻¹ := by
      intro u
      induction u with
      | nil => simp [proj]
      | cons a u ih =>
        have ha : letterVal (letterInv a) = (letterVal a)⁻¹ := by
          rcases a with ⟨x, b⟩; cases b <;> simp [letterVal, letterInv]
        simp only [List.map_cons, List.reverse_cons, proj, List.map_append, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ha]
        rw [← proj, ih]; rfl
    intro g
    refine Subgroup.closure_induction (p := fun g _ => ∃ w, proj X w = g)
      (fun x hx => ⟨[(⟨x, hx⟩, true)], by simp [proj, letterVal]⟩)
      ⟨[], by simp [proj]⟩
      (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u ++ v, by rw [← hu, ← hv]; simp [proj]⟩)
      (fun _ _ ⟨u, hu⟩ => ⟨(u.map letterInv).reverse, by rw [hinv, hu]⟩)
      (hgen ▸ Subgroup.mem_top g)
  exact hkind.isRegular_of_group_preimage letterVal hsurj S

end Arxiv.«2604.22375»
