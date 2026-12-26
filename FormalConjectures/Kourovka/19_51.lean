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
# Problem 19.51

by A. Mann

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.51.
-/

@[expose] public section

namespace Kourovka.«19.51»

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

/-- The derived length of a finite solvable group is at least $n$ if the $(n-1)$-st term of
its derived series is nontrivial. -/
def DerivedLengthGE (G : Type) [Group G] (n : ℕ) : Prop :=
  Subgroup.derivedSeries G (n - 1) ≠ ⊥

/-- The factor $N_{i+1}/N_i$ is nilpotent, expressed without forming the quotient: the
relative lower central series of $N_{i+1}$, given by $L_0 = N_{i+1}$ and
$L_{j+1} = \lbrack L_j, N_{i+1}\rbrack$, lands inside $N_i$ after finitely many steps. -/
def IsNilpotentFactor (G : Type) [Group G] (A B : Subgroup G) : Prop :=
  ∃ m : ℕ, (fun L => ⁅L, B⁆)^[m] B ≤ A

/-- $G$ has a normal series $1 = N_0 \leqslant N_1 \leqslant \dots \leqslant N_k = G$ of length
$k$ with nilpotent factors, all terms normal in $G$. The nilpotence length is the least such
$k$. -/
def HasNilpotentSeriesLength (G : Type) [Group G] (k : ℕ) : Prop :=
  ∃ N : ℕ → Subgroup G, N 0 = ⊥ ∧ N k = ⊤ ∧
    ∀ i < k, N i ≤ N (i + 1) ∧ (N i).Normal ∧ (N (i + 1)).Normal ∧
      IsNilpotentFactor G (N i) (N (i + 1))

/-- The nilpotence length of $G$ is at least $n$ if $G$ has no normal series with nilpotent
factors of length less than $n$. -/
def NilpotenceLengthGE (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ k < n, ¬ HasNilpotentSeriesLength G k

/--
A finite group is monomial if each irreducible character of it is induced from a linear
character of some subgroup. The group is normally (subnormally) monomial if each irreducible
character is induced from a linear character of some normal (respectively, subnormal) subgroup.

a) For a given prime $p$, do there exist normally monomial finite $p$-groups of arbitrarily
large derived length?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_51a :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        IsPGroup p G ∧ IsNormallyMonomial G ∧ DerivedLengthGE G n := by
  sorry

/--
b) Do there exist subnormally monomial groups of arbitrarily large nilpotence length?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_51b :
    ∀ n : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        IsSubnormallyMonomial G ∧ NilpotenceLengthGE G n := by
  sorry

end Kourovka.«19.51»
