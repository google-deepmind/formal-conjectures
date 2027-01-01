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
# Whitehead asphericity conjecture

A topological space $X$ is *aspherical* if all of its higher homotopy groups vanish, i.e.,
$\pi_n(X, x) = 0$ for every $n \ge 2$ and every base point $x \in X$. In 1941, J. H. C. Whitehead
conjectured that every connected subcomplex of a two-dimensional aspherical CW complex is
aspherical. Bestvina and Brady (1997) showed that the Whitehead asphericity conjecture and the
Eilenberg–Ganea conjecture cannot both be true.

In December 2026, Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, and Roman Mikhailov proved the
Whitehead asphericity conjecture (without assuming connectedness or finiteness of the ambient
complex), together with local indicability of the kernel of the induced map on fundamental groups,
with a Lean 4 formalization registered in Palomar as `PALOMAR-2026-12-19-000080`.

*References:*
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- J. H. C. Whitehead, *On adding relations to homotopy groups*, Annals of Mathematics **42**
  (1941), no. 2, 409–428.
- M. Bestvina and N. Brady, *Morse theory and finiteness properties of groups*, Inventiones
  Mathematicae **129** (1997), no. 3, 445–470.
- J. Howie, *Some remarks on the Whitehead asphericity conjecture*, Illinois Journal of Mathematics
  **43** (1999), no. 4, 717–729,
  [doi:10.1215/ijm/1256060692](https://doi.org/10.1215/ijm/1256060692).
- L. Bartholdi, V. Ionin, A. Kuzminskiy, and R. Mikhailov,
  [On the Whitehead asphericity conjecture](https://arxiv.org/abs/2612.22493), 2026;
  Lean 4 formalization (`PALOMAR-2026-12-19-000080`) on
  [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1).
-/

@[expose] public section

open Topology
open scoped Topology.Homotopy unitInterval

namespace WhiteheadAsphericity

universe u

/- ### Core definitions -/

/-- A topological space `X` is *aspherical* if all of its higher homotopy groups $\pi_n(X, x)$
($n \ge 2$) are trivial at every base point `x : X`. -/
def IsAspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), Subsingleton (π_ (n + 2) X x)

/-- A CW complex `C` has dimension at most two if it has no cells of dimension strictly greater
than two. -/
def DimLETwo {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C] : Prop :=
  ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)

/-- A group `G` is *locally indicable* if every nontrivial finitely generated subgroup of `G`
admits a surjective group homomorphism onto $\mathbb{Z}$ (written multiplicatively). -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Nontrivial H →
    ∃ q : H →* Multiplicative ℤ, Function.Surjective q

/- ### Basic API and sanity checks -/

/-- A subcomplex of a CW complex of dimension at most two also has dimension at most two. -/
@[category API, AMS 55 57]
theorem DimLETwo.subcomplex {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (h : DimLETwo C) (K : CWComplex.Subcomplex C) :
    DimLETwo (K : Set X) :=
  fun n hn => ⟨fun j => (h n hn).false j.val⟩

/-- Every CW complex of dimension at most two is finite dimensional. -/
@[category API, AMS 55 57]
theorem DimLETwo.finiteDimensional {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] (h : DimLETwo C) :
    CWComplex.FiniteDimensional C :=
  ⟨Filter.eventually_atTop.mpr ⟨3, fun n hn => h n (by omega)⟩⟩

/-- Every discrete space carries a 0-dimensional CW structure, hence has dimension at most two. -/
@[category API, AMS 55 57]
theorem dimLETwo_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    DimLETwo (Set.univ : Set X) := by
  intro n hn
  cases n with
  | zero => omega
  | succ _ => exact ⟨fun e => PEmpty.elim e⟩

/-- Every subsingleton topological space is aspherical. -/
@[category API, AMS 55]
theorem isAspherical_of_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    IsAspherical X := by
  intro x n
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  exact congrArg Quotient.mk'' (GenLoop.ext f g fun _ => Subsingleton.elim _ _)

/-- Every discrete topological space is aspherical because the unit cube is connected, so every
generalized loop is constant. -/
@[category API, AMS 55]
theorem isAspherical_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    IsAspherical X := by
  intro x n
  have hconst : ∀ f : Ω^ (Fin (n + 2)) X x, f = GenLoop.const := by
    intro f
    ext y
    have hclopen : IsClopen (f ⁻¹' {f (fun _ => 0)}) :=
      (isClopen_discrete _).preimage f.1.continuous
    have hval : f y = f (fun _ => 0) := by
      rcases isClopen_iff.mp hclopen with hemp | huniv
      · exact absurd (Set.mem_preimage.mpr rfl) (hemp ▸ Set.notMem_empty _)
      · exact Set.mem_preimage.mp (huniv.symm ▸ Set.mem_univ y)
    have h0 : f (fun _ => 0) = x := f.2 (fun _ => 0) ⟨0, Or.inl rfl⟩
    exact hval.trans h0
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  rw [hconst f, hconst g]

/-- Every real normed space is aspherical via the straight-line homotopy to the base point. -/
@[category API, AMS 55]
theorem isAspherical_of_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAspherical E := by
  intro x n
  have hnull : ∀ f : Ω^ (Fin (n + 2)) E x, GenLoop.Homotopic f GenLoop.const := by
    intro f
    refine ⟨⟨⟨⟨fun p => (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • x, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro y; simp
    · intro y; simp
    · intro t y hy
      dsimp only [ContinuousMap.coe_mk]
      rw [GenLoop.boundary f y hy, ← add_smul, sub_add_cancel, one_smul]
      exact (GenLoop.boundary f y hy).symm
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  exact (Quotient.sound (hnull f)).trans (Quotient.sound (hnull g)).symm

/-- Every trivial (subsingleton) group is locally indicable. -/
@[category API, AMS 20]
theorem locallyIndicable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    LocallyIndicable G := by
  intro H _ hnt
  exfalso
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  exact hab (Subtype.ext (Subsingleton.elim a.1 b.1))

/-- Local indicability is inherited along injective group homomorphisms. -/
@[category API, AMS 20]
theorem locallyIndicable_of_injective {G G' : Type*} [Group G] [Group G']
    (h : LocallyIndicable G') (f : G →* G') (hf : Function.Injective f) :
    LocallyIndicable G := by
  intro H hfg hnt
  let e := H.equivMapOfInjective f hf
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hfg
  have fg : (H.map f).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  have nt : Nontrivial (H.map f) := ⟨e a, e b, fun h' => hab (e.injective h')⟩
  obtain ⟨q, hq⟩ := h _ fg nt
  exact ⟨q.comp e.toMonoidHom, hq.comp e.surjective⟩

/-- No nontrivial finite group is locally indicable, since it cannot surject onto the infinite
group $\mathbb{Z}$. -/
@[category API, AMS 20]
theorem not_locallyIndicable_of_finite_nontrivial (G : Type*) [Group G] [Finite G]
    [Nontrivial G] : ¬ LocallyIndicable G := by
  intro h
  have hfg : (⊤ : Subgroup G).FG :=
    ⟨Set.finite_univ.toFinset, by ext x; simp⟩
  have hnt : Nontrivial (⊤ : Subgroup G) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    exact ⟨⟨a, trivial⟩, ⟨b, trivial⟩, fun heq => hab (congrArg Subtype.val heq)⟩
  obtain ⟨q, hq⟩ := h ⊤ hfg hnt
  have : Finite (Multiplicative ℤ) := Finite.of_surjective q hq
  exact not_finite (Multiplicative ℤ)

@[category test, AMS 55 57]
theorem isAspherical_and_dimLETwo_unit :
    IsAspherical PUnit ∧ DimLETwo (Set.univ : Set PUnit) :=
  ⟨isAspherical_of_subsingleton PUnit, dimLETwo_of_discrete PUnit⟩

@[category test, AMS 55 57]
theorem isAspherical_subcomplex_bool (K : CWComplex.Subcomplex (Set.univ : Set Bool)) :
    IsAspherical (K : Set Bool) ∧ DimLETwo (K : Set Bool) :=
  ⟨isAspherical_of_discrete (K : Set Bool), (dimLETwo_of_discrete Bool).subcomplex K⟩

@[category test, AMS 55]
theorem isAspherical_real : IsAspherical ℝ :=
  isAspherical_of_normedSpace ℝ

@[category test, AMS 20]
theorem not_locallyIndicable_zmod_two : ¬ LocallyIndicable (Multiplicative (ZMod 2)) :=
  not_locallyIndicable_of_finite_nontrivial (Multiplicative (ZMod 2))

/- ### Whitehead asphericity conjecture and its strengthened forms -/

/-- **Whitehead asphericity conjecture** (Whitehead, 1941): every connected subcomplex of a
two-dimensional aspherical Hausdorff CW complex is aspherical.

Proved and formalized in Lean 4 by L. Bartholdi, V. Ionin, A. Kuzminskiy, and R. Mikhailov
([arXiv:2612.22493](https://arxiv.org/abs/2612.22493);
[Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1)). -/
@[category research solved, AMS 20 55 57, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1"]
theorem whitehead_asphericity
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : IsAspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) [ConnectedSpace (K : Set L)] :
    IsAspherical (K : Set L) := by
  sorry

/-- General (not necessarily connected) version of the Whitehead asphericity conjecture: every
subcomplex of a two-dimensional aspherical Hausdorff CW complex is aspherical.
See Corollary C of [arXiv:2612.22493](https://arxiv.org/abs/2612.22493). -/
@[category research solved, AMS 20 55 57, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1"]
theorem whitehead_asphericity.variants.general
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : IsAspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    IsAspherical (K : Set L) := by
  sorry

/-- Second homotopy group form of the Whitehead asphericity conjecture: for every subcomplex $K$
of a two-dimensional aspherical Hausdorff CW complex $L$ and every base point $x \in K$,
$\pi_2(K, x) = 0$. -/
@[category research solved, AMS 20 55 57, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1"]
theorem whitehead_asphericity.variants.pi_two
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : IsAspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) (x : (K : Set L)) :
    Subsingleton (π_ 2 (K : Set L) x) := by
  sorry

/-- **Corollary B** of Bartholdi, Ionin, Kuzminskiy, and Mikhailov
([arXiv:2612.22493](https://arxiv.org/abs/2612.22493)): every subcomplex $K$ of a contractible
two-dimensional Hausdorff CW complex $L$ is aspherical and has locally indicable fundamental group
$\pi_1(K, x)$ at every base point $x \in K$. -/
@[category research solved, AMS 20 55 57, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1"]
theorem whitehead_asphericity.variants.contractible_ambient
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    [ContractibleSpace L] (hd : DimLETwo (Set.univ : Set L))
    (K : CWComplex.Subcomplex (Set.univ : Set L)) :
    IsAspherical (K : Set L) ∧
      ∀ x : (K : Set L), LocallyIndicable (FundamentalGroup (K : Set L) x) := by
  sorry

/-- **Corollary C** (kernel local indicability) of Bartholdi, Ionin, Kuzminskiy, and Mikhailov
([arXiv:2612.22493](https://arxiv.org/abs/2612.22493)): for every subcomplex $K$ of a
two-dimensional aspherical Hausdorff CW complex $L$ and every base point $x \in K$, the kernel of
the inclusion-induced homomorphism $i_* : \pi_1(K, x) \to \pi_1(L, x)$ is locally indicable. -/
@[category research solved, AMS 20 55 57, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1"]
theorem whitehead_asphericity.variants.kernel_locally_indicable
    {L : Type u} [TopologicalSpace L] [T2Space L] [CWComplex (Set.univ : Set L)]
    (hd : DimLETwo (Set.univ : Set L)) (hL : IsAspherical L)
    (K : CWComplex.Subcomplex (Set.univ : Set L)) (x : (K : Set L)) :
    LocallyIndicable
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((K : Set L), L)) x).ker := by
  sorry

end WhiteheadAsphericity
