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
# Whitehead asphericity conjecture and Wall's $D(2)$ problem for finite groups

A topological space $X$ is *aspherical* if all of its higher homotopy groups vanish, i.e.,
$\pi_n(X, x) = 0$ for every $n \ge 2$ and every base point $x \in X$. In 1941, J. H. C. Whitehead
conjectured that every connected subcomplex of a two-dimensional aspherical CW complex is
aspherical. Bestvina and Brady (1997) showed that the Whitehead asphericity conjecture and the
Eilenberg–Ganea conjecture cannot both be true.

In December 2026, Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, and Roman Mikhailov proved the
Whitehead asphericity conjecture (without assuming connectedness or finiteness of the ambient
complex), together with local indicability of the kernel of the induced map on fundamental groups,
with a Lean 4 formalization registered in Palomar as `PALOMAR-2026-12-19-000080`.

Closely linked to Whitehead's asphericity conjecture in the homotopy theory of two-dimensional CW
complexes is **C. T. C. Wall's $D(2)$ problem** (1965): a connected CW complex $X$ with universal
covering $p : \tilde{X} \to X$ satisfies Wall's condition $D(2)$ if $H_n(\tilde{X}; \mathbb{Z}) = 0$
for all $n \ge 3$ and $H^3(X; M) = 0$ for every $\mathbb{Z}[\pi_1(X)]$-module $M$. Wall asked
whether every finite connected CW complex satisfying $D(2)$ is homotopy equivalent to a finite
two-dimensional CW complex. While counterexamples with *infinite* fundamental groups were
constructed in late 2026 (including a six-cell counterexample by Ivanov linked directly to
Whitehead's asphericity question), **Wall's $D(2)$ problem for finite fundamental groups** remains
open.

*References:*
- [Wikipedia: Whitehead conjecture](https://en.wikipedia.org/wiki/Whitehead_conjecture)
- [Wikipedia: Wall's finiteness
  obstruction](https://en.wikipedia.org/wiki/Wall%27s_finiteness_obstruction)
- J. H. C. Whitehead, *On adding relations to homotopy groups*, Annals of Mathematics **42**
  (1941), no. 2, 409–428.
- C. T. C. Wall, *Finiteness conditions for CW-complexes*, Annals of Mathematics **81** (1965),
  no. 1, 56–69, [doi:10.2307/1970382](https://doi.org/10.2307/1970382).
- M. Bestvina and N. Brady, *Morse theory and finiteness properties of groups*, Inventiones
  Mathematicae **129** (1997), no. 3, 445–470.
- J. Howie, *Some remarks on the Whitehead asphericity conjecture*, Illinois Journal of Mathematics
  **43** (1999), no. 4, 717–729,
  [doi:10.1215/ijm/1256060692](https://doi.org/10.1215/ijm/1256060692).
- F. E. A. Johnson, *Stable Modules and the $D(2)$-Problem*, London Mathematical Society Lecture
  Note Series **301**, Cambridge University Press, 2003.
- L. Bartholdi, M. R. Bridson, R. Mikhailov, and J. Nicholson,
  [Two-generator presentations with a relation gap](https://arxiv.org/abs/2610.23637), 2026.
- S. V. Ivanov, [A six-cell counterexample to Wall's $D(2)$ problem and its
  covers](https://arxiv.org/abs/2612.00660), 2026.
- L. Bartholdi, V. Ionin, A. Kuzminskiy, and R. Mikhailov,
  [On the Whitehead asphericity conjecture](https://arxiv.org/abs/2612.22493), 2026;
  Lean 4 formalization (`PALOMAR-2026-12-19-000080`) on
  [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1).
-/

@[expose] public section

open Topology Convexity
open scoped Topology.Homotopy unitInterval ContinuousMap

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

/- ### Wall's $D(2)$ condition and the open $D(2)$ problem for finite fundamental groups -/

/-- A CW complex `C` has dimension at most three if it has no cells of dimension strictly greater
than three. -/
def DimLEThree {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C] : Prop :=
  ∀ n : ℕ, 3 < n → IsEmpty (RelCWComplex.cell C n)

/-- Every CW complex of dimension at most two has dimension at most three. -/
@[category API, AMS 55 57]
theorem DimLETwo.dimLEThree {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (h : DimLETwo C) : DimLEThree C :=
  fun n hn => h n (by omega)

/-- The group of deck transformations of a map `p : E → X`, consisting of homeomorphisms of `E`
commuting with `p`. For a universal covering of a connected CW complex, this group is canonically
isomorphic to $\pi_1(X)$. -/
def DeckGroup {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) :
    Subgroup (E ≃ₜ E) where
  carrier := {φ | ∀ y, p (φ y) = p y}
  mul_mem' {φ ψ} hφ hψ y := by rw [Homeomorph.mul_apply, hφ, hψ]
  one_mem' _ := rfl
  inv_mem' {φ} hφ y := by
    have h := hφ (φ.symm y)
    simpa [Homeomorph.inv_apply] using h.symm

/-- A singular `n`-simplex in `Y`: a continuous map from the standard topological `n`-simplex
$\Delta^n$ to `Y`. -/
abbrev SingularSimplex (Y : Type*) [TopologicalSpace Y] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n + 1)), Y)

/-- The `i`-th face of a singular `(n + 1)`-simplex `s`, obtained by precomposing with the `i`-th
coface inclusion $\Delta^n \to \Delta^{n+1}$. -/
noncomputable def singularFace {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (i : Fin (n + 2)) (s : SingularSimplex Y (n + 1)) : SingularSimplex Y n :=
  s.comp ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ i.succAbove⟩

/-- The integral singular `n`-chain group $C_n(Y; \mathbb{Z})$, modeled as finitely supported
$\mathbb{Z}$-valued functions on singular `n`-simplices. -/
abbrev SingularChain (Y : Type*) [TopologicalSpace Y] (n : ℕ) :=
  SingularSimplex Y n →₀ ℤ

/-- The singular boundary homomorphism $\partial_{n+1} : C_{n+1}(Y; \mathbb{Z}) \to
C_n(Y; \mathbb{Z})$, given on a singular `(n + 1)`-simplex $s$ by
$\sum_{i=0}^{n+1} (-1)^i \partial_i s$. -/
noncomputable def singularBoundary (Y : Type*) [TopologicalSpace Y] (n : ℕ) :
    SingularChain Y (n + 1) →ₗ[ℤ] SingularChain Y n :=
  Finsupp.linearCombination ℤ fun s =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (singularFace i s) (1 : ℤ)

/-- Vanishing of the `n`-th integral singular homology group $H_n(Y; \mathbb{Z}) = 0$: every
`n`-cycle is the boundary of an `(n + 1)`-chain. -/
def VanishingSingularHomology (Y : Type*) [TopologicalSpace Y] : ℕ → Prop
  | 0 => ∀ c : SingularChain Y 0, ∃ d : SingularChain Y 1, singularBoundary Y 0 d = c
  | k + 1 => ∀ c : SingularChain Y (k + 1), singularBoundary Y k c = 0 →
      ∃ d : SingularChain Y (k + 2), singularBoundary Y (k + 1) d = c

/-- A twisted singular `n`-cochain on the base of `p : E → X` with coefficients in a
$\mathbb{Z}[\operatorname{Deck}(p)]$-module `M` (represented equivalently as an additive abelian
group with a `DistribMulAction` of `DeckGroup p`): a `DeckGroup p`-equivariant map from singular
`n`-simplices of `E` to `M`. -/
@[ext]
structure TwistedCochain {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (M : Type*) [AddCommGroup M] [DistribMulAction (DeckGroup p) M] (n : ℕ) where
  /-- Underlying function on singular `n`-simplices of `E`. -/
  toFun : SingularSimplex E n → M
  /-- Equivariance under deck transformations. -/
  map_smul' : ∀ (g : DeckGroup p) (s : SingularSimplex E n),
    toFun ((g.1 : C(E, E)).comp s) = g • toFun s

instance {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (M : Type*) [AddCommGroup M] [DistribMulAction (DeckGroup p) M] (n : ℕ) :
    Zero (TwistedCochain p M n) :=
  ⟨⟨fun _ => 0, fun g _ => (smul_zero g).symm⟩⟩

/-- The twisted singular coboundary map $\delta^n : C^n(X; M) \to C^{n+1}(X; M)$ on
`DeckGroup p`-equivariant cochains. -/
noncomputable def twistedCoboundary {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (M : Type*) [AddCommGroup M] [DistribMulAction (DeckGroup p) M] (n : ℕ)
    (f : TwistedCochain p M n) : TwistedCochain p M (n + 1) where
  toFun s := ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • f.toFun (singularFace i s)
  map_smul' g s := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomp : singularFace i ((g.1 : C(E, E)).comp s) =
        (g.1 : C(E, E)).comp (singularFace i s) := rfl
    let φ : M →+ M := ⟨⟨(g • ·), smul_zero g⟩, smul_add g⟩
    rw [hcomp, f.map_smul']
    exact (φ.map_zsmul ((-1 : ℤ) ^ (i : ℕ)) (f.toFun (singularFace i s))).symm

/-- Vanishing of the `n`-th twisted singular cohomology group $H^n(X; M) = 0$ with coefficients in
a $\mathbb{Z}[\operatorname{Deck}(p)]$-module `M`. -/
def VanishingTwistedCohomology {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (M : Type*) [AddCommGroup M] [DistribMulAction (DeckGroup p) M] : ℕ → Prop
  | 0 => ∀ f : TwistedCochain p M 0, twistedCoboundary p M 0 f = 0 → f = 0
  | k + 1 => ∀ f : TwistedCochain p M (k + 1), twistedCoboundary p M (k + 1) f = 0 →
      ∃ g : TwistedCochain p M k, twistedCoboundary p M k g = f

/-- **Wall's $D(2)$ condition** (Wall, 1965) for a space `X` equipped with a covering `p : E → X`:
$H_n(E; \mathbb{Z}) = 0$ for all $n \ge 3$ and $H^3(X; M) = 0$ for every
$\mathbb{Z}[\operatorname{Deck}(p)]$-module `M`. -/
def SatisfiesWallD2 {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) : Prop :=
  (∀ n : ℕ, 3 ≤ n → VanishingSingularHomology E n) ∧
    ∀ (M : Type u) [AddCommGroup M] [DistribMulAction (DeckGroup p) M],
      VanishingTwistedCohomology p M 3

/-- The deck transformation group of the identity map is trivial. -/
@[category API, AMS 20 55]
theorem deckGroup_id_subsingleton (X : Type*) [TopologicalSpace X] :
    Subsingleton (DeckGroup (id : X → X)) :=
  ⟨fun a b => Subtype.ext (Homeomorph.ext fun y => (a.2 y).trans (b.2 y).symm)⟩

/-- On a nonempty subsingleton space, all positive-degree integral singular homology groups
vanish. -/
@[category API, AMS 55]
theorem vanishingSingularHomology_of_subsingleton (Y : Type*) [TopologicalSpace Y]
    [Subsingleton Y] [Nonempty Y] (k : ℕ) : VanishingSingularHomology Y (k + 1) := by
  let pt {d} : SingularSimplex Y d := .const _ (Classical.arbitrary Y)
  have huniq {d} (s : SingularSimplex Y d) : s = pt := by ext; exact Subsingleton.elim _ _
  have hsum (m : ℕ) : ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) = if Even m then 0 else 1 := by
    induction m with | zero => simp | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]; rcases Nat.even_or_odd m with hm | hm <;>
        simp [ih, hm, Nat.not_even_iff_odd.mpr, hm.neg_one_pow]
  have hbd (m : ℕ) (c : SingularChain Y (m + 1)) :
      singularBoundary Y m c = if Even (m + 2) then 0 else .single pt (c pt) := by
    conv_lhs => rw [show c = .single pt (c pt) by ext s; rw [huniq s, Finsupp.single_eq_same]]
    simp only [singularBoundary, Finsupp.linearCombination_single, ← Finset.sum_smul, hsum,
      show ∀ i : Fin (m + 2), singularFace i pt = pt from fun _ => huniq _]; split_ifs <;> simp
  intro c hc; by_cases hk : Even (k + 2)
  · refine ⟨.single pt (c pt), ?_⟩
    simp only [hbd (k + 1), Nat.even_add_one, hk, not_true_eq_false, ↓reduceIte]
    ext s; rw [huniq s, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · simp only [hbd k, hk, ↓reduceIte] at hc
    exact ⟨0, by
      ext s; rw [map_zero, huniq s, Finsupp.zero_apply]
      simpa using (congrArg (· pt) hc).symm⟩

/-- For the identity covering of `PUnit`, the third twisted singular cohomology vanishes for every
module of coefficients. -/
@[category API, AMS 55]
theorem vanishingTwistedCohomology_three_punit (M : Type u) [AddCommGroup M]
    [DistribMulAction (DeckGroup (id : PUnit.{u + 1} → PUnit.{u + 1})) M] :
    VanishingTwistedCohomology (id : PUnit.{u + 1} → PUnit.{u + 1}) M 3 := by
  intro f hf; refine ⟨0, ?_⟩; ext s
  have hval : (twistedCoboundary (id : PUnit → PUnit) M 3 f).toFun (.const _ .unit) = 0 :=
    congrArg (fun c => c.toFun (.const _ .unit)) hf
  simp only [twistedCoboundary, ← Finset.sum_smul, show ∀ i : Fin 5,
    singularFace i (.const _ .unit) = s from fun _ => by ext] at hval
  simp [twistedCoboundary, show f.toFun s = 0 by simpa [Fin.sum_univ_five] using hval,
    show ∀ t, (0 : TwistedCochain (id : PUnit → PUnit) M 2).toFun t = 0 from fun _ => rfl]

/-- `PUnit` with its identity universal covering satisfies Wall's $D(2)$ condition. -/
@[category API, AMS 55]
theorem satisfiesWallD2_punit : SatisfiesWallD2 (id : PUnit.{u + 1} → PUnit.{u + 1}) :=
  ⟨fun n hn => (Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)).elim fun k hk => hk ▸
    vanishingSingularHomology_of_subsingleton PUnit k, vanishingTwistedCohomology_three_punit⟩

@[category test, AMS 20 55 57]
theorem wall_d2_punit :
    IsCoveringMap (id : Unit → Unit) ∧ (∀ x : Unit, Finite (FundamentalGroup Unit x)) ∧
      SatisfiesWallD2 (id : Unit → Unit) ∧ CWComplex.Finite (Set.univ : Set Unit) ∧
      DimLETwo (Set.univ : Set Unit) ∧ Nonempty (Unit ≃ₕ Unit) := by
  have := (dimLETwo_of_discrete Unit).finiteDimensional
  have : CWComplex.FiniteType (Set.univ : Set Unit) := ⟨fun
    | 0 => inferInstanceAs (Finite (Set.univ : Set Unit))
    | _ + 1 => inferInstanceAs (Finite PEmpty)⟩
  exact ⟨IsCoveringMap.of_discreteTopology id, fun _ => inferInstance, satisfiesWallD2_punit,
    RelCWComplex.finite_of_finiteDimensional_finiteType _, dimLETwo_of_discrete Unit, ⟨.refl Unit⟩⟩

/-- **Wall's $D(2)$ problem for finite fundamental groups** (Wall, 1965): is every finite
path-connected Hausdorff CW complex $X$ with finite fundamental group and satisfying Wall's $D(2)$
condition ($H_n(\tilde{X}; \mathbb{Z}) = 0$ for all $n \ge 3$ and $H^3(X; M) = 0$ for every
$\mathbb{Z}[\pi_1(X)]$-module $M$) homotopy equivalent to a finite two-dimensional Hausdorff CW
complex?

While counterexamples to the general $D(2)$ problem with *infinite* fundamental groups were
constructed in late 2026 ([arXiv:2610.23637](https://arxiv.org/abs/2610.23637),
[arXiv:2612.00660](https://arxiv.org/abs/2612.00660)), the finite fundamental group case remains
open. -/
@[category research open, question, AMS 20 55 57]
theorem wall_d2_finite_fundamental_group :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
      [CWComplex.Finite (Set.univ : Set X)] [PathConnectedSpace X]
      (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] [SimplyConnectedSpace E]
      (p : E → X),
      IsCoveringMap p →
      (∀ x : X, Finite (FundamentalGroup X x)) →
      SatisfiesWallD2 p →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (_ : CWComplex (Set.univ : Set Y)),
        CWComplex.Finite (Set.univ : Set Y) ∧
          DimLETwo (Set.univ : Set Y) ∧
          Nonempty (X ≃ₕ Y) := by
  sorry

/-- Three-dimensional formulation of **Wall's $D(2)$ problem for finite fundamental groups**: is
every finite path-connected three-dimensional Hausdorff CW complex $X$ with finite fundamental
group satisfying $H_3(\tilde{X}; \mathbb{Z}) = 0$ and $H^3(X; M) = 0$ for every
$\mathbb{Z}[\pi_1(X)]$-module $M$ homotopy equivalent to a finite two-dimensional Hausdorff CW
complex? By Wall (1965, Theorem F), this is equivalent to `wall_d2_finite_fundamental_group`. -/
@[category research open, question, AMS 20 55 57]
theorem wall_d2_finite_fundamental_group.variants.dim_le_three :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
      [CWComplex.Finite (Set.univ : Set X)] [PathConnectedSpace X]
      (E : Type u) [TopologicalSpace E] [PathConnectedSpace E] [SimplyConnectedSpace E]
      (p : E → X),
      DimLEThree (Set.univ : Set X) →
      IsCoveringMap p →
      (∀ x : X, Finite (FundamentalGroup X x)) →
      VanishingSingularHomology E 3 →
      (∀ (M : Type u) [AddCommGroup M] [DistribMulAction (DeckGroup p) M],
        VanishingTwistedCohomology p M 3) →
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (_ : CWComplex (Set.univ : Set Y)),
        CWComplex.Finite (Set.univ : Set Y) ∧
          DimLETwo (Set.univ : Set Y) ∧
          Nonempty (X ≃ₕ Y) := by
  sorry

end WhiteheadAsphericity
