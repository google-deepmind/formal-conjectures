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
# Problem 21.79

by Y. Lodha and A. Navas

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.79.
-/

@[expose] public section

namespace Kourovka.«21.79»

open Filter
open scoped Topology

/--
A group $G$ is *left-orderable* if it admits a linear order $\le$ that is invariant under left
multiplication: $a \le b$ implies $ca \le cb$ for all $c$.
-/
def IsLeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop,
    (∀ a, le a a) ∧
    (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    (∀ a b, le a b ∨ le b a) ∧
    (∀ a b c, le a b → le (c * a) (c * b))

/--
The word length of $g \in H$ with respect to a finite generating set $S$ of $H$: the least length
of a word in elements of $S$ and their inverses representing $g$. This is Mathlib's
`Group.Generators.wordLength` for the generating family indexed by the subtype of $S$.
-/
noncomputable def wordLength {H : Type*} [Group H]
    (S : {S : Finset H // Subgroup.closure (S : Set H) = ⊤}) (g : H) : ℕ :=
  Group.Generators.wordLength
    (⟨fun x : (S.1 : Set H) => (x : H), by
      rw [Subtype.range_coe]
      exact S.2⟩ : Group.Generators H (S.1 : Set H)) g

/--
An element $g$ of a finitely generated group $H$ is *distorted in $H$* if
$L_S(g^n)/n \to 0$ as $n \to \infty$, where $L_S$ is the word length with respect to some
(equivalently, any) finite generating set $S$ of $H$.
-/
def IsDistortedIn {H : Type*} [Group H] (g : H) : Prop :=
  ∃ S : {S : Finset H // Subgroup.closure (S : Set H) = ⊤},
    Tendsto (fun n : ℕ => (wordLength S (g ^ n) : ℝ) / n) atTop (𝓝 0)

/--
An element $g$ of a group $G$ is *distorted* if there is a finitely generated subgroup $H$ of $G$
containing $g$ in which $g$ is distorted.
-/
def IsDistorted {G : Type*} [Group G] (g : G) : Prop :=
  ∃ H : Subgroup G, H.FG ∧ ∃ hg : g ∈ H, IsDistortedIn (⟨g, hg⟩ : H)

/--
Do there exist nontrivial finitely generated left-orderable groups in which every nontrivial
element is distorted?

Note that it is straightforward to construct countable (not finitely generated) left-orderable
groups with this property using HNN-extensions and applying results of V. V. Bludov and
A. M. W. Glass.

The answer is yes: there is a nontrivial finitely generated left-orderable group with one finite
generating family giving sublinear word length for every element; see the
[Nilradical result](https://nilradical.ai/results/kourovka-21-79/). The nontriviality requirement
excludes the trivial group, which would otherwise be a witness.
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_21_79 :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.FG G ∧ IsLeftOrderable G ∧
      ∀ g : G, g ≠ 1 → IsDistorted g := by
  sorry

/-- A subsingleton group is left-orderable. -/
@[category test, AMS 20]
theorem isLeftOrderable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsLeftOrderable G :=
  ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun a b _ _ => Subsingleton.elim a b,
    fun _ _ => Or.inl trivial, fun _ _ _ _ => trivial⟩

/-- In a finite group every element is distorted, since the powers of $g$ have bounded word
length. -/
@[category test, AMS 20]
theorem isDistorted_of_finite (G : Type*) [Group G] [Finite G] (g : G) : IsDistorted g := by
  have : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hfg : (⊤ : Subgroup G).FG := by
    rw [Subgroup.fg_iff]
    exact ⟨Set.univ, by rw [Subgroup.closure_univ], Set.finite_univ⟩
  have hgen : Subgroup.closure ((Finset.univ : Finset (⊤ : Subgroup G)) : Set (⊤ : Subgroup G)) = ⊤ := by
    rw [Finset.coe_univ, Subgroup.closure_univ]
  refine ⟨⊤, hfg, Subgroup.mem_top g, ⟨Finset.univ, hgen⟩, ?_⟩
  set C : ℕ := Finset.univ.sup fun x : (⊤ : Subgroup G) => wordLength ⟨Finset.univ, hgen⟩ x
  refine squeeze_zero (f := fun n : ℕ => (wordLength ⟨Finset.univ, hgen⟩ ((⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)) ^ n) : ℝ) / n)
    (g := fun n : ℕ => (C : ℝ) / n) (fun n => by positivity) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
  gcongr
  exact_mod_cast Finset.le_sup (f := fun x : (⊤ : Subgroup G) => wordLength ⟨Finset.univ, hgen⟩ x)
    (Finset.mem_univ _)

end Kourovka.«21.79»
