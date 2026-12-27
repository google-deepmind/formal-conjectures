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
# Conjecture 2.5

by V. G. Vilyatser

According to Plotkin, a group is called an $NR$-group if the set of its nil-elements coincides
with the locally nilpotent radical, or, which is equivalent, if every inner automorphism of it is
locally stable. Can an $NR$-group have a nil-automorphism that is not locally stable?

We use the following standard meanings of the terms.

* A nil-element (Engel element) of $G$ is an element $g$ such that for every $x \in G$ there is
  $n$ with $[x, {}_n g] = 1$.
* The locally nilpotent radical (Hirsch–Plotkin radical) of $G$ is the largest normal locally
  nilpotent subgroup. Its elements are the elements lying in some normal locally nilpotent
  subgroup.
* An automorphism $\varphi$ is a nil-automorphism if for every $a \in G$ there is $n$ with
  $[a, {}_n \varphi] = 1$, where $[a, \varphi] = a^{-1} \varphi(a)$.
* An automorphism $\varphi$ is stable on a $\varphi$-invariant subgroup $K$ if $K$ has an
  ascending, possibly transfinite, series
  $1 = H_0 \le H_1 \le \dots \le H_\alpha \le \dots \le H_\gamma = K$ of
  $\varphi$-invariant subgroups, each normal in the next and with unions at limit ordinals,
  such that
  $\varphi$ acts trivially on every factor $H_{\alpha + 1} / H_\alpha$.
* An automorphism $\varphi$ is locally stable if $G$ has a local system of $\varphi$-invariant
  subgroups such that $\varphi$ is stable on each of its members. A local system is a family of
  subgroups that covers $G$ and in which any two members are contained in a third.

The last two definitions follow [Pl61], §1, pp. 100–101. Plotkin calls the variant in which all the
series have finite length *local finite stability*; that is a different notion.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 2.5.
- [Pl61] Plotkin, B. I.,
  [*Locally stable groups of automorphisms*](https://www.mathnet.ru/eng/smj4718),
  Sibirsk. Mat. Zh. 2 (1961), no. 1, 100–114.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«2.5»

universe u

variable {G : Type*} [Group G]

/-- The iterated commutator $[x, {}_n y]$, defined by $[x, {}_0 y] = x$ and
$[x, {}_{n+1} y] = [[x, {}_n y], y]$. -/
def engelCommutator (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x y n, y⁆

/-- A nil-element (Engel element) of a group: an element $g$ such that for every $x$ there is $n$
with $[x, {}_n g] = 1$. -/
def IsNilElement (g : G) : Prop :=
  ∀ x : G, ∃ n : ℕ, engelCommutator x g n = 1

/-- A subgroup is locally nilpotent if each of its finitely generated subgroups is nilpotent. -/
def IsLocallyNilpotent (N : Subgroup G) : Prop :=
  ∀ K : Subgroup G, K ≤ N → K.FG → Group.IsNilpotent K

/-- The locally nilpotent radical (Hirsch–Plotkin radical) of a group, as a set: the union of all
normal locally nilpotent subgroups. By the theorem of Hirsch and Plotkin this is the largest
normal locally nilpotent subgroup. -/
def locallyNilpotentRadical (G : Type*) [Group G] : Set G :=
  {g | ∃ N : Subgroup G, N.Normal ∧ IsLocallyNilpotent N ∧ g ∈ N}

/-- An $NR$-group (in the sense of Plotkin) is a group whose set of nil-elements coincides with the
locally nilpotent radical. -/
def IsNRGroup (G : Type*) [Group G] : Prop :=
  {g : G | IsNilElement g} = locallyNilpotentRadical G

/-- The iterated commutator $[a, {}_n \varphi]$ of an element with an automorphism, defined by
$[a, {}_0 \varphi] = a$ and
$[a, {}_{n+1} \varphi] = [a, {}_n \varphi]^{-1} \varphi([a, {}_n \varphi])$. -/
def autCommutator (φ : G ≃* G) (a : G) : ℕ → G
  | 0 => a
  | n + 1 => (autCommutator φ a n)⁻¹ * φ (autCommutator φ a n)

/-- A nil-automorphism: for every $a$ there is $n$ with $[a, {}_n \varphi] = 1$. -/
def IsNilAutomorphism (φ : G ≃* G) : Prop :=
  ∀ a : G, ∃ n : ℕ, autCommutator φ a n = 1

/-- The automorphism $\varphi$ is stable on the subgroup $K$: there is an ascending, possibly
transfinite, series $1 = S_0 \le S_1 \le \dots \le S_\gamma = K$ of $\varphi$-invariant subgroups,
with unions at limit ordinals, such that each $S_\alpha$ is normal in $S_{\alpha + 1}$ and
$\varphi$ acts
trivially on each factor $S_{\alpha + 1} / S_\alpha$. -/
def IsStableOn {G : Type u} [Group G] (φ : G ≃* G) (K : Subgroup G) : Prop :=
  ∃ (γ : Ordinal.{u}) (S : Ordinal.{u} → Subgroup G), S 0 = ⊥ ∧ S γ = K ∧ Monotone S ∧
    (∀ α ≤ γ, (S α).map φ.toMonoidHom = S α) ∧
    (∀ α ≤ γ, Order.IsSuccLimit α → S α = ⨆ β : Set.Iio α, S β) ∧
    ∀ α < γ, ((S α).subgroupOf (S (Order.succ α))).Normal ∧
      ∀ x ∈ S (Order.succ α), x⁻¹ * φ x ∈ S α

/-- A local system of a group: a family of subgroups that covers the group and in which any two
members are contained in a third. -/
def IsLocalSystem (L : Set (Subgroup G)) : Prop :=
  (∀ g : G, ∃ K ∈ L, g ∈ K) ∧ DirectedOn (· ≤ ·) L

/-- The automorphism $\varphi$ is locally stable (in the sense of Plotkin) if the group has a local
system of $\varphi$-invariant subgroups on each of which $\varphi$ is stable. -/
def IsLocallyStable (φ : G ≃* G) : Prop :=
  ∃ L : Set (Subgroup G), IsLocalSystem L ∧
    ∀ K ∈ L, K.map φ.toMonoidHom = K ∧ IsStableOn φ K

/--
Can an $NR$-group have a nil-automorphism that is not locally stable?
-/
@[category research open, question, AMS 20]
theorem kourovka_2_5 :
    ∃ (G : Type) (_ : Group G), IsNRGroup G ∧
      ∃ φ : G ≃* G, IsNilAutomorphism φ ∧ ¬ IsLocallyStable φ := by
  sorry

/-- In an abelian group every element is a nil-element. -/
@[category test, AMS 20]
theorem isNilElement_of_commGroup {A : Type*} [CommGroup A] (a : A) : IsNilElement a := by
  intro x
  refine ⟨1, ?_⟩
  simp [engelCommutator, commutatorElement_def]

/-- Abelian groups are locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_top_of_commGroup {A : Type*} [CommGroup A] :
    IsLocallyNilpotent (⊤ : Subgroup A) := by
  intro K _ _
  infer_instance

/-- Abelian groups are $NR$-groups. -/
@[category test, AMS 20]
theorem isNRGroup_of_commGroup (A : Type*) [CommGroup A] : IsNRGroup A := by
  ext g
  exact ⟨fun _ => ⟨⊤, inferInstance, isLocallyNilpotent_top_of_commGroup, trivial⟩,
    fun _ => isNilElement_of_commGroup g⟩

/-- The identity automorphism is a nil-automorphism. -/
@[category test, AMS 20]
theorem isNilAutomorphism_refl : IsNilAutomorphism (MulEquiv.refl G) := by
  intro a
  exact ⟨1, by simp [autCommutator]⟩

/-- The identity automorphism is locally stable. -/
@[category test, AMS 20]
theorem isLocallyStable_refl : IsLocallyStable (MulEquiv.refl G) := by
  have hmap (K : Subgroup G) : K.map (MulEquiv.refl G).toMonoidHom = K := K.map_id
  refine ⟨{⊤}, ⟨fun g => ⟨⊤, rfl, trivial⟩, directedOn_singleton _⟩, ?_⟩
  rintro K rfl
  refine ⟨hmap _, 1, fun α => if α = 0 then ⊥ else ⊤, by simp, by simp, ?_,
    fun _ _ => hmap _, ?_, ?_⟩
  · intro α β hαβ
    by_cases hα : α = 0
    · simp [hα]
    · simp [hα, (pos_iff_ne_zero.2 hα |>.trans_le hαβ).ne']
  · intro α hα hlim
    exact absurd hα (by simpa using hlim.succ_lt hlim.bot_lt)
  · intro α hα
    obtain rfl := Order.lt_one_iff.1 hα
    refine ⟨?_, fun x _ => by simp⟩
    simp only [↓reduceIte, Subgroup.bot_subgroupOf]
    infer_instance

/-- A locally stable automorphism is a nil-automorphism. The question asks about the converse in
$NR$-groups. -/
@[category test, AMS 20]
theorem IsLocallyStable.isNilAutomorphism {φ : G ≃* G} (h : IsLocallyStable φ) :
    IsNilAutomorphism φ := by
  have hshift (a : G) (n : ℕ) : autCommutator φ (a⁻¹ * φ a) n = autCommutator φ a (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [autCommutator, ih, ← autCommutator]
  intro a
  obtain ⟨L, ⟨hcov, -⟩, hL⟩ := h
  obtain ⟨K, hK, ha⟩ := hcov a
  obtain ⟨-, γ, S, h0, rfl, hmono, -, hlim, hstep⟩ := hL K hK
  suffices H : ∀ α ≤ γ, ∀ x ∈ S α, ∃ n, autCommutator φ x n = 1 from H γ le_rfl a ha
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => exact fun _ x hx => ⟨0, by simpa [h0, autCommutator] using hx⟩
  | add_one α ih =>
    intro hα x hx
    rw [← Order.succ_eq_add_one] at hα hx
    have hlt := Order.succ_le_iff.1 hα
    obtain ⟨n, hn⟩ := ih hlt.le _ ((hstep α hlt).2 x hx)
    exact ⟨n + 1, by rw [← hshift, hn]⟩
  | limit α hl ih =>
    intro hα x hx
    have : Nonempty (Set.Iio α) := ⟨⟨0, hl.bot_lt⟩⟩
    rw [hlim α hα hl, Subgroup.mem_iSup_of_directed
      (Monotone.directed_le (f := fun β : Set.Iio α => S β) fun _ _ hβ => hmono hβ)] at hx
    obtain ⟨β, hβ⟩ := hx
    exact ih β β.2 (β.2.le.trans hα) x hβ

end Kourovka.«2.5»
