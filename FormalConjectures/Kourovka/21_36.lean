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

/-- A finite-dimensional contractible cellular complex with a cellular group action. The cells are
the cells of an actual CW structure on the underlying space, finite dimensionality is a bound on
the dimensions of those cells, the action carries cells to cells, and the setwise stabilizer of
each cell fixes that cell pointwise. The induced cell stabilizers are required to be open. -/
structure AdmissibleTDLCAction (G : TDLCGroup) where
  /-- Dimension bound of the complex. -/
  dim : ℕ
  /-- Underlying topological space of the complex. -/
  space : Type
  [topSpace : TopologicalSpace space]
  /-- Contractibility of the complex. -/
  contractible : ContractibleSpace space
  /-- CW structure on the underlying space. -/
  [cw : Topology.CWComplex (Set.univ : Set space)]
  /-- The complex is finite-dimensional: it has no cells of dimension greater than `dim`. -/
  finiteDimensional : ∀ n : ℕ, dim < n → IsEmpty (Topology.CWComplex.cell (C := (Set.univ : Set space)) n)
  /-- Continuous action of $G$ on the underlying space. -/
  [action : MulAction G.carrier space]
  [continuousAction : ContinuousConstSMul G.carrier space]
  /-- The action carries open cells to open cells. -/
  mapsCells : ∀ (n : ℕ) (i : Topology.CWComplex.cell (C := (Set.univ : Set space)) n) (g : G.carrier),
    ∃ j : Topology.CWComplex.cell (C := (Set.univ : Set space)) n,
      (fun x => g • x) '' Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i =
        Topology.CWComplex.openCell (C := (Set.univ : Set space)) n j
  /-- If an element of $G$ preserves an open cell setwise, it fixes that cell pointwise. -/
  fixesCellsPointwise : ∀ (n : ℕ) (i : Topology.CWComplex.cell (C := (Set.univ : Set space)) n) (g : G.carrier),
    (fun x => g • x) '' Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i =
      Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i →
    ∀ x ∈ Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i, g • x = x
  /-- Every setwise cell stabilizer is an open subgroup of $G$. -/
  open_stab : ∀ (n : ℕ) (i : Topology.CWComplex.cell (C := (Set.univ : Set space)) n),
    IsOpen {g : G.carrier |
      (fun x => action.smul g x) '' Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i =
        Topology.CWComplex.openCell (C := (Set.univ : Set space)) n i}

attribute [instance] AdmissibleTDLCAction.topSpace AdmissibleTDLCAction.cw
  AdmissibleTDLCAction.action AdmissibleTDLCAction.continuousAction

/-- The cells of the CW structure of an admissible action, indexed by dimension. -/
abbrev AdmissibleTDLCAction.cells {G : TDLCGroup} (act : AdmissibleTDLCAction G) : Type :=
  Σ n : ℕ, Topology.CWComplex.cell (Set.univ : Set act.space) n

/-- The open cell of the CW structure indexed by a cell. -/
def AdmissibleTDLCAction.openCell {G : TDLCGroup} (act : AdmissibleTDLCAction G)
    (σ : act.cells) : Set act.space :=
  Topology.CWComplex.openCell (C := (Set.univ : Set act.space)) σ.1 σ.2

/-- The set of elements of $G$ that preserve an open cell setwise. -/
def AdmissibleTDLCAction.cellStabilizerSet {G : TDLCGroup} (act : AdmissibleTDLCAction G)
    (σ : act.cells) : Set G.carrier :=
  {g | (fun x => act.action.smul g x) '' act.openCell σ = act.openCell σ}

/-- The setwise stabilizer of a cell is a subgroup of $G$. -/
def AdmissibleTDLCAction.cellStabilizer {G : TDLCGroup} (act : AdmissibleTDLCAction G)
    (σ : act.cells) : Subgroup G.carrier where
  carrier := act.cellStabilizerSet σ
  mul_mem' {g h} hg hh := by
    change (fun x => act.action.smul (g * h) x) '' act.openCell σ = act.openCell σ
    have hg' : (fun x => act.action.smul g x) '' act.openCell σ = act.openCell σ := hg
    have hh' : (fun x => act.action.smul h x) '' act.openCell σ = act.openCell σ := hh
    have hcomp : (fun x => act.action.smul (g * h) x) =
        (fun x => act.action.smul g x) ∘ (fun x => act.action.smul h x) := by
      funext x; exact act.action.mul_smul g h x
    rw [hcomp, Set.image_comp, hh', hg']
  one_mem' := by
    change (fun x => act.action.smul (1 : G.carrier) x) '' act.openCell σ = act.openCell σ
    have hid : (fun x => act.action.smul (1 : G.carrier) x) = id := by
      funext x
      exact letI := act.action; one_smul G.carrier x
    rw [hid, Set.image_id]
  inv_mem' {g} hg := by
    have hg' : (fun x => act.action.smul g x) '' act.openCell σ = act.openCell σ := hg
    change (fun x => act.action.smul g⁻¹ x) '' act.openCell σ = act.openCell σ
    calc (fun x => act.action.smul g⁻¹ x) '' act.openCell σ
        = (fun x => act.action.smul g⁻¹ x) ''
            ((fun x => act.action.smul g x) '' act.openCell σ) := by rw [hg']
      _ = act.openCell σ := by
        rw [← Set.image_comp]
        have hid : ((fun x => act.action.smul g⁻¹ x) ∘ (fun x => act.action.smul g x)) =
            id := by
          funext x
          exact letI := act.action; inv_smul_smul g x
        rw [hid, Set.image_id]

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
          (openSubgroupTDLC G (act.cellStabilizer σ)
            (act.open_stab σ.1 σ.2))) →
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
@[category research open, question, AMS 20 22]
theorem kourovka_21_36 :
    ∀ (α : Ordinal.{0}) (G : TDLCGroup),
      IsProfiniteExtensionOf (InKrophollerHierarchy α) G →
        InKrophollerHierarchy α G := by
  sorry

end Kourovka.«21.36»
