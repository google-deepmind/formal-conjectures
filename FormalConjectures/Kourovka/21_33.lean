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
# Conjecture 21.33

by I. Castellano

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.33.

- [CW16] I. Castellano and Th. Weigel, *Rational discrete cohomology for totally disconnected
  locally compact groups*, J. Algebra 453 (2016), 101--159.
-/

@[expose] public section

namespace Kourovka.«21.33»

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

/-- A discrete $\mathbb{Q}[G]$-module for a tdlc group $G$: a $\mathbb{Q}$-vector space with
a $\mathbb{Q}$-linear $G$-action whose point stabilizers are open in $G$. -/
structure DiscreteQModule (G : TDLCGroup) where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [moduleQ : Module ℚ carrier]
  [smulG : DistribMulAction G.carrier carrier]
  [smulComm : SMulCommClass G.carrier ℚ carrier]
  open_stab : ∀ m : carrier, IsOpen { g : G.carrier | g • m = m }

attribute [instance] DiscreteQModule.addCommGroup DiscreteQModule.moduleQ
  DiscreteQModule.smulG DiscreteQModule.smulComm

/-- A $G$-equivariant $\mathbb{Q}$-linear map between discrete $\mathbb{Q}[G]$-modules. -/
structure DiscreteQHom {G : TDLCGroup} (M N : DiscreteQModule G) where
  toLinearMap : M.carrier →ₗ[ℚ] N.carrier
  map_smul' : ∀ (g : G.carrier) (m : M.carrier), toLinearMap (g • m) = g • toLinearMap m

/-- The trivial discrete $\mathbb{Q}[G]$-module $\mathbb{Q}$. -/
def trivialDiscreteQModule (G : TDLCGroup) : DiscreteQModule G :=
  letI : DistribMulAction G.carrier ℚ :=
    { smul := fun _ q => q
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  { carrier := ℚ
    addCommGroup := inferInstance
    moduleQ := inferInstance
    smulG := this
    smulComm := { smul_comm := fun _ _ _ => rfl }
    open_stab := fun m => by
      have h : { g : G.carrier | g • m = m } = Set.univ := by
        ext g; exact iff_true_intro rfl
      rw [h]
      exact isOpen_univ }

/-- Projectivity in the category of discrete $\mathbb{Q}[G]$-modules. -/
def IsProjectiveDiscrete {G : TDLCGroup} (P : DiscreteQModule G) : Prop :=
  ∀ (M N : DiscreteQModule G) (f : DiscreteQHom M N) (g : DiscreteQHom P N),
    Function.Surjective f.toLinearMap →
    ∃ h : DiscreteQHom P M, ∀ p : P.carrier, f.toLinearMap (h.toLinearMap p) = g.toLinearMap p

/-- A tdlc group $G$ has *rational discrete cohomological dimension at most $1$*,
$\mathrm{cd}_{\mathbb{Q}}(G) \le 1$, if the trivial discrete $\mathbb{Q}[G]$-module
$\mathbb{Q}$ admits a projective resolution $0 \to P_1 \to P_0 \to \mathbb{Q} \to 0$
of length $1$ in the category of discrete $\mathbb{Q}[G]$-modules. -/
def HasRationalDiscreteCDLeOne (G : TDLCGroup) : Prop :=
  ∃ (P₀ P₁ : DiscreteQModule G),
    IsProjectiveDiscrete P₀ ∧
    IsProjectiveDiscrete P₁ ∧
    ∃ (ε : DiscreteQHom P₀ (trivialDiscreteQModule G)) (d : DiscreteQHom P₁ P₀),
      Function.Surjective ε.toLinearMap ∧
      Function.Injective d.toLinearMap ∧
      LinearMap.range d.toLinearMap = LinearMap.ker ε.toLinearMap

/-- By Bass--Serre theory for tdlc groups, $G$ is topologically isomorphic to the fundamental
group of a graph of profinite groups if and only if $G$ acts continuously (with open vertex
stabilizers) and without edge inversions on a simplicial tree $T$ such that every vertex
stabilizer is compact (hence profinite) and open. -/
def IsFundamentalGroupOfGraphOfProfiniteGroups (G : TDLCGroup) : Prop :=
  ∃ (V : Type) (T : SimpleGraph V) (_ : T.IsTree) (_ : MulAction G.carrier V),
    (∀ (g : G.carrier) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) ∧
    (∀ (g : G.carrier) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u)) ∧
    (∀ v : V, IsOpen { g : G.carrier | g • v = v }) ∧
    (∀ v : V, IsCompact { g : G.carrier | g • v = v })

/--
Does an analogue of Dunwoody's theorem hold for totally disconnected locally compact groups,
that is, must a tdlc group of rational discrete cohomological dimension at most $1$ be
topologically isomorphic to the fundamental group of a graph of profinite groups?
-/
@[category research open, question, AMS 20 22]
theorem kourovka_21_33 :
    ∀ G : TDLCGroup, HasRationalDiscreteCDLeOne G →
      IsFundamentalGroupOfGraphOfProfiniteGroups G := by
  sorry

end Kourovka.«21.33»
