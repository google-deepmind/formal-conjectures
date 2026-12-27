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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible

@[expose] public section

/-!
# Normally and subnormally monomial groups, derived length and nilpotence length

This file collects predicates used in questions about monomial finite groups:

* `inducedLinearCharacter H lam`: the character of the representation induced from a linear
  character `lam` of a subgroup `H`;
* `IsNormallyMonomial G` and `IsSubnormallyMonomial G`: every irreducible character of the
  finite group `G` is induced from a linear character of a normal, respectively subnormal,
  subgroup;
* `DerivedLengthGE G n`: the derived length of `G` is at least `n`;
* `IsNilpotentFactor A B`: the factor `B / A` is nilpotent, expressed through the lower
  central series of `B`;
* `HasNilpotentSeriesLength G k` and `NilpotenceLengthGE G n`: normal series with nilpotent
  factors, and the nilpotence length being at least `n`.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.51.
-/

/-- The character of the representation of $G$ induced from the linear character $\lambda$ of a
subgroup $H \leqslant G$, computed by the formula
$(\lambda^G)(g) = \frac{1}{|H|} \sum_{x \in G} \dot\lambda(x^{-1} g x)$, where
$\dot\lambda$ equals $\lambda$ on $H$ and $0$ outside $H$. -/
noncomputable def inducedLinearCharacter {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    (lam : H →* ℂˣ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G,
    @dite ℂ (x⁻¹ * g * x ∈ H) (Classical.propDecidable _)
      (fun h => ((lam ⟨x⁻¹ * g * x, h⟩ : ℂˣ) : ℂ)) (fun _ => 0)

/-- A finite group is *normally monomial* if each irreducible character is induced from a
linear character of some normal subgroup. -/
def IsNormallyMonomial (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ V : FDRep ℂ G, Representation.IsIrreducible V.ρ →
    ∃ (H : Subgroup G) (_ : H.Normal) (lam : H →* ℂˣ),
      ∀ g : G, V.character g = inducedLinearCharacter H lam g

/-- A finite group is *subnormally monomial* if each irreducible character is induced from a
linear character of some subnormal subgroup. -/
def IsSubnormallyMonomial (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ V : FDRep ℂ G, Representation.IsIrreducible V.ρ →
    ∃ (H : Subgroup G) (_ : H.IsSubnormal) (lam : H →* ℂˣ),
      ∀ g : G, V.character g = inducedLinearCharacter H lam g

/-- The derived length of $G$ is at least $n$. This holds for $n = 0$, and for $n = m + 1$ it
means that the $m$-th term of the derived series of $G$ is nontrivial. -/
def DerivedLengthGE (G : Type) [Group G] : ℕ → Prop
  | 0 => True
  | m + 1 => Subgroup.derivedSeries G m ≠ ⊥

/-- The factor $B/A$ is nilpotent, expressed without forming the quotient: some term of the
lower central series of $B$, which starts at $B$ and iterates the commutator with $B$, lies
inside $A$. -/
def IsNilpotentFactor {G : Type} [Group G] (A B : Subgroup G) : Prop :=
  ∃ m : ℕ, B.lowerCentralSeries m ≤ A

/-- $G$ has a normal series $1 = N_0 \leqslant N_1 \leqslant \dots \leqslant N_k = G$ of length
$k$ with nilpotent factors, all terms normal in $G$. The nilpotence length is the least such
$k$. -/
def HasNilpotentSeriesLength (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ N : ℕ → Subgroup G, N 0 = ⊥ ∧ N k = ⊤ ∧
    ∀ i < k, N i ≤ N (i + 1) ∧ (N i).Normal ∧ (N (i + 1)).Normal ∧
      IsNilpotentFactor (N i) (N (i + 1))

/-- The nilpotence length of $G$ is at least $n$ if $G$ has no normal series with nilpotent
factors of length less than $n$. -/
def NilpotenceLengthGE (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ k < n, ¬ HasNilpotentSeriesLength G k

section API

variable {G : Type} [Group G]

/-- Every group has derived length at least $0$, including the trivial group. -/
@[category test, AMS 20]
theorem derivedLengthGE_zero : DerivedLengthGE G 0 := trivial

/-- The derived length is at least $1$ exactly when $G$ is nontrivial. -/
@[category test, AMS 20]
theorem derivedLengthGE_one_iff : DerivedLengthGE G 1 ↔ Nontrivial G := by
  rw [DerivedLengthGE, Subgroup.derivedSeries_zero]
  constructor
  · intro h
    by_contra hG
    rw [not_nontrivial_iff_subsingleton] at hG
    exact h (Subsingleton.elim _ _)
  · intro h htop
    have hs : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]⟩
    exact not_subsingleton G hs

/-- The trivial group has derived length at least $0$. -/
@[category test, AMS 20]
example : DerivedLengthGE (Multiplicative (ZMod 1)) 0 := derivedLengthGE_zero

/-- A subgroup is a nilpotent factor over itself. -/
@[category test, AMS 20]
theorem isNilpotentFactor_self (A : Subgroup G) : IsNilpotentFactor A A :=
  ⟨0, le_rfl⟩

/-- Every group has nilpotence length at least $0$. -/
@[category test, AMS 20]
theorem nilpotenceLengthGE_zero : NilpotenceLengthGE G 0 :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

end API
