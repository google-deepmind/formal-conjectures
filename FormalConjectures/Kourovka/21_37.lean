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
# Conjecture 21.37

by G. C. Cook

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.37.

- [CC20] G. C. Cook, I. Castellano, *Finiteness properties of totally disconnected locally
  compact groups*, J. Algebra 543 (2020), 54–97.
-/

@[expose] public section

namespace Kourovka.«21.37»

/-- A bundled totally disconnected, locally compact (tdlc) Hausdorff topological group. -/
structure TDLCGroup where
  carrier : Type
  [group : Group carrier]
  [top : TopologicalSpace carrier]
  [topGroup : IsTopologicalGroup carrier]
  [t2 : T2Space carrier]
  [lc : LocallyCompactSpace carrier]
  [td : TotallyDisconnectedSpace carrier]

attribute [instance] TDLCGroup.group TDLCGroup.top TDLCGroup.topGroup
  TDLCGroup.t2 TDLCGroup.lc TDLCGroup.td

/-- A topological group isomorphism between two tdlc groups. -/
def IsTopGroupIso (G H : TDLCGroup) : Prop :=
  ∃ e : G.carrier ≃* H.carrier, Continuous e ∧ Continuous e.symm

/-- A tdlc group $G$ is a *profinite extension* of a tdlc group $N$ if $N$ embeds as a
closed normal subgroup of $G$ (topologically and algebraically) with compact (hence
profinite) quotient $G / N$. -/
def IsProfiniteExtension (G N : TDLCGroup) : Prop :=
  ∃ (U : Subgroup G.carrier) (_ : U.Normal),
    IsClosed (U : Set G.carrier) ∧
    (∃ e : N.carrier ≃* U, Continuous e ∧ Continuous e.symm) ∧
    CompactSpace (G.carrier ⧸ U)

/-- A tdlc group $G$ is an *ascending HNN-extension* of a tdlc group $B$ if $G$ contains
an open subgroup $U \cong B$ and an element $t \in G$ such that $t U t^{-1} \le U$,
$G = \langle U, t \rangle$, and $G$ satisfies the universal property of the ascending
HNN-extension of $U$ along the conjugation endomorphism $u \mapsto t u t^{-1}$. -/
def IsAscendingHNNExtension (G B : TDLCGroup) : Prop :=
  ∃ (U : Subgroup G.carrier),
    IsOpen (U : Set G.carrier) ∧
    (∃ e : B.carrier ≃* U, Continuous e ∧ Continuous e.symm) ∧
    ∃ (t : G.carrier) (ht : ∀ u ∈ U, t * u * t⁻¹ ∈ U),
      Subgroup.closure ((U : Set G.carrier) ∪ {t}) = ⊤ ∧
      ∀ (H : Type) [Group H] (ψ : U →* H) (h : H),
        (∀ u : U, h * ψ u * h⁻¹ = ψ ⟨t * u.val * t⁻¹, ht u.val u.prop⟩) →
        ∃! φ : G.carrier →* H,
          (∀ u : U, φ u.val = ψ u) ∧ φ t = h

/-- A tdlc group is *constructible* if it can be obtained from the trivial group by a finite
sequence of profinite extensions and ascending HNN-extensions. -/
inductive IsConstructibleTDLC : TDLCGroup → Prop
  | trivial (G : TDLCGroup) (h : Subsingleton G.carrier) : IsConstructibleTDLC G
  | of_iso {G H : TDLCGroup} : IsTopGroupIso G H → IsConstructibleTDLC G →
      IsConstructibleTDLC H
  | profinite_ext {G N : TDLCGroup} :
      IsConstructibleTDLC N → IsProfiniteExtension G N → IsConstructibleTDLC G
  | ascending_hnn {G B : TDLCGroup} :
      IsConstructibleTDLC B → IsAscendingHNNExtension G B → IsConstructibleTDLC G

/-- The augmentation homomorphism $\mathbb{Z}[G] \to \mathbb{Z}$. -/
noncomputable def augmentation (G : Type) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

/-- A discrete $\mathbb{Z}[G]$-module for a tdlc group $G$: a $\mathbb{Z}[G]$-module in
which every element has an open stabilizer in $G$. -/
structure DiscreteZGModule (G : TDLCGroup) where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (MonoidAlgebra ℤ G.carrier) carrier]
  open_stab : ∀ m : carrier,
    IsOpen { g : G.carrier | MonoidAlgebra.single g (1 : ℤ) • m = m }

attribute [instance] DiscreteZGModule.addCommGroup DiscreteZGModule.module

/-- The trivial discrete $\mathbb{Z}[G]$-module $\mathbb{Z}$. -/
noncomputable def trivialDiscreteZGModule (G : TDLCGroup) : DiscreteZGModule G where
  carrier := ℤ
  addCommGroup := inferInstance
  module := Module.compHom ℤ (augmentation G.carrier)
  open_stab := fun m => by
    let _ : Module (MonoidAlgebra ℤ G.carrier) ℤ := Module.compHom ℤ (augmentation G.carrier)
    have hset : { g : G.carrier | MonoidAlgebra.single g (1 : ℤ) • m = m } = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      change augmentation G.carrier (MonoidAlgebra.single g (1 : ℤ)) * m = m
      simp [augmentation]
    rw [hset]
    exact isOpen_univ

/-- A discrete $\mathbb{Z}[G]$-module is a *proper discrete permutation module* if it is a
finite direct sum of modules $\mathbb{Z}[G/U]$, where $U$ ranges over the compact open subgroups
of $G$. Such a module need not be projective in the category of discrete
$\mathbb{Z}[G]$-modules. -/
def IsProperDiscretePermutation {G : TDLCGroup} (P : DiscreteZGModule G) : Prop :=
  ∃ (k : ℕ) (U : Fin k → Subgroup G.carrier), (∀ i, IsOpen (U i : Set G.carrier)) ∧
    (∀ i, IsCompact (U i : Set G.carrier)) ∧
    ∃ e : P.carrier ≃ₗ[ℤ] Π i, MonoidAlgebra ℤ (G.carrier ⧸ U i),
      ∀ (g : G.carrier) (m : P.carrier),
        e (MonoidAlgebra.single g (1 : ℤ) • m) =
          fun i => MonoidAlgebra.mapDomain (fun q => g • q) (e m i)

/-- Projectivity of a discrete $\mathbb{Z}[G]$-module in the category of discrete
$\mathbb{Z}[G]$-modules. -/
def IsDiscreteProjective {G : TDLCGroup} (P : DiscreteZGModule G) : Prop :=
  ∀ (A B : DiscreteZGModule G)
    (π : A.carrier →ₗ[MonoidAlgebra ℤ G.carrier] B.carrier)
    (f : P.carrier →ₗ[MonoidAlgebra ℤ G.carrier] B.carrier),
    Function.Surjective π →
    ∃ g : P.carrier →ₗ[MonoidAlgebra ℤ G.carrier] A.carrier, π.comp g = f

/-- Type $\mathrm{FP}_\infty$ for a tdlc group $G$: the trivial discrete
$\mathbb{Z}[G]$-module $\mathbb{Z}$ admits an exact resolution by finitely generated proper
discrete permutation $\mathbb{Z}[G]$-modules, that is, finite direct sums of modules
$\mathbb{Z}[G/U]$ with $U$ a compact open subgroup of $G$. Following Castellano and Corob Cook,
these modules are not required to be projective over $\mathbb{Z}[G]$. -/

def HasTypeFPInftyTDLC (G : TDLCGroup) : Prop :=
  ∃ (P : ℕ → DiscreteZGModule G),
    (∀ n, Module.Finite (MonoidAlgebra ℤ G.carrier) (P n).carrier) ∧
    (∀ n, IsProperDiscretePermutation (P n)) ∧
    ∃ (ε : (P 0).carrier →ₗ[MonoidAlgebra ℤ G.carrier]
        (trivialDiscreteZGModule G).carrier),
      Function.Surjective ε ∧
      ∃ (d : ∀ n : ℕ,
          (P (n + 1)).carrier →ₗ[MonoidAlgebra ℤ G.carrier] (P n).carrier),
        LinearMap.range (d 0) = LinearMap.ker ε ∧
        ∀ n : ℕ, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)

/--
By definition, a constructible totally disconnected, locally compact (tdlc) group is the
result of a sequence of profinite extensions and ascending HNN-extensions starting from the
trivial group. As in the discrete case, soluble constructible tdlc groups have type
$\mathrm{FP}_\infty$ [CC20].

Are soluble tdlc groups of type $\mathrm{FP}_\infty$ constructible?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_21_37 (G : TDLCGroup)
    (hsol : Group.IsSolvable G.carrier)
    (hfp : HasTypeFPInftyTDLC G) :
    IsConstructibleTDLC G := by
  sorry

end Kourovka.«21.37»
