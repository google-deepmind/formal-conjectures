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
# Conjecture 21.36

by G. C. Cook

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.36.

- [Kro93] P. H. Kropholler, *On groups of type $(\mathrm{FP})_\infty$*, J. Pure Appl. Algebra
  90 (1993), 55--67.
-/

@[expose] public section

namespace Kourovka.«21.36»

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

/-- A tdlc group is *profinite* if it is compact (and hence compact, Hausdorff, and totally
disconnected). -/
def IsProfinite (G : TDLCGroup) : Prop :=
  CompactSpace G.carrier

/-- An open subgroup of a tdlc group, viewed as a tdlc group with the subspace topology. -/
def openSubgroupTDLC (G : TDLCGroup) (U : Subgroup G.carrier) (hU : IsOpen (U : Set G.carrier)) :
    TDLCGroup where
  carrier := U
  group := inferInstance
  top := inferInstance
  topGroup := inferInstance
  t2 := inferInstance
  lc := IsOpen.locallyCompactSpace hU
  td := inferInstance

/-- A finite-dimensional contractible cellular complex with a cellular group action,
abstracted via a finite-dimensional contractible topological space with a cell decomposition
indexed by a type of cells. -/
structure AdmissibleTDLCAction (G : TDLCGroup) where
  /-- Dimension bound of the complex. -/
  dim : ℕ
  /-- Underlying topological space of the complex. -/
  space : Type
  [topSpace : TopologicalSpace space]
  /-- Contractibility of the complex. -/
  contractible : ContractibleSpace space
  /-- Indexing type of cells. -/
  cells : Type
  /-- Action of $G$ on the cells. -/
  [cellAction : MulAction G.carrier cells]
  /-- Every cell stabilizer is an open subgroup of $G$. -/
  open_stab : ∀ σ : cells, IsOpen (MulAction.stabilizer G.carrier σ : Set G.carrier)

attribute [instance] AdmissibleTDLCAction.topSpace AdmissibleTDLCAction.cellAction

/-- Kropholler's transfinite hierarchy $H_\alpha \mathcal{K}$ for tdlc groups starting from
the class $\mathcal{K}$ of profinite groups: $H_0 \mathcal{K} = \mathcal{K}$,
$H_{\alpha+1} \mathcal{K} = H_1(H_\alpha \mathcal{K})$ (groups admitting an admissible action
on a finite-dimensional contractible complex with open cell stabilizers in
$H_\alpha \mathcal{K}$), and at limit ordinals
$H_\lambda \mathcal{K} = \bigcup_{\beta < \lambda} H_\beta \mathcal{K}$. -/
inductive InKrophollerHierarchy : Ordinal.{0} → TDLCGroup → Prop
  | base (G : TDLCGroup) : IsProfinite G → InKrophollerHierarchy 0 G
  | succ (α : Ordinal.{0}) (G : TDLCGroup) (act : AdmissibleTDLCAction G) :
      (∀ σ : act.cells,
        InKrophollerHierarchy α
          (openSubgroupTDLC G (MulAction.stabilizer G.carrier σ) (act.open_stab σ))) →
      InKrophollerHierarchy (Order.succ α) G
  | limit (α β : Ordinal.{0}) (G : TDLCGroup) :
      β < α → InKrophollerHierarchy β G → InKrophollerHierarchy α G

/-- A tdlc group $G$ is a *profinite extension* of a group in class $\mathcal{C}$
(i.e. $G \in \mathcal{C}\mathcal{K}$) if $G$ has a closed normal subgroup $N$
(with subspace topology) in $\mathcal{C}$ such that $G / N$ is compact (hence profinite). -/
def IsProfiniteExtensionOf (C : TDLCGroup → Prop) (G : TDLCGroup) : Prop :=
  ∃ (N : Subgroup G.carrier) (_ : N.Normal) (hN : IsClosed (N : Set G.carrier)),
    C { carrier := N
        group := inferInstance
        top := inferInstance
        topGroup := inferInstance
        t2 := inferInstance
        lc := hN.locallyCompactSpace
        td := inferInstance } ∧
    CompactSpace (G.carrier ⧸ N)

/--
Let $H\mathcal{K}$ be the analogue of Kropholler's hierarchy for tdlc groups, with
$\mathcal{K}$ the class of profinite groups and with cell stabilizers of admissible actions
required to be open. Is it true that $H\mathcal{K}$ is closed under profinite extensions,
that is, $(H_\alpha \mathcal{K})\mathcal{K} \subseteq H_\alpha \mathcal{K}$ for every
ordinal $\alpha$?
-/
@[category research open, AMS 20 22]
theorem kourovka_21_36 :
    ∀ (α : Ordinal.{0}) (G : TDLCGroup),
      IsProfiniteExtensionOf (InKrophollerHierarchy α) G →
        InKrophollerHierarchy α G := by
  sorry

end Kourovka.«21.36»
