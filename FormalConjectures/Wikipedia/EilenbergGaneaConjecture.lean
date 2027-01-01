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
# Eilenberg–Ganea conjecture

For a group $G$, the *integral cohomological dimension* $\operatorname{cd}(G) \in \mathbb{N} \cup
\{\infty\}$ is the least $n$ such that $H^k(G, A) = 0$ for every $k > n$ and every
$\mathbb{Z}[G]$-module $A$, and the *geometric dimension* $\operatorname{gd}(G) \in \mathbb{N} \cup
\{\infty\}$ is the least dimension of an aspherical CW complex $K(G, 1)$ with fundamental group $G$.
Cellular chains of the universal cover always give $\operatorname{cd}(G) \le \operatorname{gd}(G)$.

Eilenberg and Ganea (1957) proved that $\operatorname{cd}(G) = \operatorname{gd}(G)$ whenever
$\operatorname{cd}(G) \ge 3$ (the case $n = 0$ is trivial, and $n = 1$ follows from the
Stallings–Swan theorem), and that if $\operatorname{cd}(G) = 2$ then $\operatorname{gd}(G) \le 3$.
The **Eilenberg–Ganea conjecture** (1957) asserted that every group $G$ of cohomological dimension
$2$ admits a $2$-dimensional Eilenberg–MacLane space $K(G, 1)$, i.e., $\operatorname{gd}(G) = 2$.

In 1997, Bestvina and Brady constructed a finitely generated group $G$ of cohomological dimension
$2$ such that either $G$ is a counterexample to the Eilenberg–Ganea conjecture, or J. H. C.
Whitehead's asphericity conjecture (1941) is false. In December 2026, L. Bartholdi, V. Ionin,
A. Kuzminskiy, and R. Mikhailov proved and formally verified in Lean 4 the Whitehead asphericity
conjecture, thereby disproving the Eilenberg–Ganea conjecture and yielding a finitely generated
group $G$ with $\operatorname{cd}(G) = 2$ and $\operatorname{gd}(G) = 3$.

*References:*
- Wikipedia:
  [Eilenberg–Ganea conjecture](https://en.wikipedia.org/wiki/Eilenberg%E2%80%93Ganea_conjecture)
- Wikipedia:
  [Eilenberg–Ganea theorem](https://en.wikipedia.org/wiki/Eilenberg%E2%80%93Ganea_theorem)
- S. Eilenberg and T. Ganea, *On the Lusternik–Schnirelmann category of abstract groups*, Annals of
  Mathematics **65** (1957), no. 3, 517–518,
  [doi:10.2307/1970062](https://doi.org/10.2307/1970062).
- M. Bestvina and N. Brady, *Morse theory and finiteness properties of groups*, Inventiones
  Mathematicae **129** (1997), no. 3, 445–470,
  [doi:10.1007/s002220050168](https://doi.org/10.1007/s002220050168).
- L. Bartholdi, V. Ionin, A. Kuzminskiy, and R. Mikhailov,
  [On the Whitehead asphericity conjecture](https://arxiv.org/abs/2612.22493), 2026;
  Lean 4 formalization (`PALOMAR-2026-12-19-000080`) on
  [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000080&version=1).
-/

@[expose] public section

open CategoryTheory Topology
open scoped Topology.Homotopy

namespace EilenbergGaneaConjecture

/- ### Core definitions -/

/-- A group `G` has integral cohomological dimension at most `n` if its group cohomology
$H^k(G, A)$ vanishes for every $k > n$ and every $\mathbb{Z}[G]$-module `A : Rep ℤ G`. -/
def HasCohomologicalDimLE (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ (A : Rep ℤ G) (k : ℕ), n < k → Limits.IsZero (groupCohomology A k)

/-- The integral cohomological dimension $\operatorname{cd}(G) \in \mathbb{N} \cup \{\infty\}$
of a group `G`: the infimum of all $n \in \mathbb{N}$ such that $H^k(G, A) = 0$ for every $k > n$
and every $\mathbb{Z}[G]$-module `A : Rep ℤ G`. -/
noncomputable def cohomologicalDim (G : Type) [Group G] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasCohomologicalDimLE G n})

/-- A topological space `X` is *aspherical* if all of its higher homotopy groups $\pi_n(X, x)$
($n \ge 2$) are trivial at every base point `x : X`. -/
def IsAspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), Subsingleton (π_ (n + 2) X x)

/-- A CW complex `C` has dimension at most `d` if it has no cells of dimension strictly greater
than `d`. -/
def DimLE {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C] (d : ℕ) : Prop :=
  ∀ n : ℕ, d < n → IsEmpty (RelCWComplex.cell C n)

/-- A group `G` admits an Eilenberg–MacLane space $K(G, 1)$ of dimension at most `d` if there
exists a path-connected, aspherical Hausdorff CW complex `X` of dimension at most `d` with
fundamental group isomorphic to `G`. -/
def HasClassifyingSpaceOfDimLE (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (Set.univ : Set X))
    (_ : PathConnectedSpace X) (x : X),
    DimLE (Set.univ : Set X) d ∧ IsAspherical X ∧ Nonempty (FundamentalGroup X x ≃* G)

/-- The geometric dimension $\operatorname{gd}(G) \in \mathbb{N} \cup \{\infty\}$ of a group `G`:
the infimum of all $d \in \mathbb{N}$ such that `G` admits a $d$-dimensional aspherical Hausdorff
CW complex $K(G, 1)$. -/
noncomputable def geometricDim (G : Type) [Group G] : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | HasClassifyingSpaceOfDimLE G d})

/- ### Basic API and sanity checks -/

/-- `HasCohomologicalDimLE` is monotone in the dimension bound. -/
@[category API, AMS 18 20]
theorem HasCohomologicalDimLE.mono {G : Type} [Group G] {m n : ℕ} (hmn : m ≤ n)
    (h : HasCohomologicalDimLE G m) : HasCohomologicalDimLE G n :=
  fun A k hk => h A k (lt_of_le_of_lt hmn hk)

/-- `cohomologicalDim G ≤ n` if and only if `HasCohomologicalDimLE G n`. -/
@[category API, AMS 18 20]
theorem cohomologicalDim_le_iff (G : Type) [Group G] (n : ℕ) :
    cohomologicalDim G ≤ n ↔ HasCohomologicalDimLE G n := by
  constructor
  · intro h
    set S : Set ℕ∞ := (Nat.cast : ℕ → ℕ∞) '' {m : ℕ | HasCohomologicalDimLE G m}
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : cohomologicalDim G = ⊤ := by simp [cohomologicalDim, S, hempty]
      rw [htop] at h
      exact (WithTop.coe_lt_top n).not_ge h
    have hmem : sInf S ∈ S := csInf_mem hne
    rcases hmem with ⟨m, hm, hmeq⟩
    have hmn : m ≤ n := by
      exact_mod_cast (hmeq.le.trans h)
    exact hm.mono hmn
  · intro h
    exact sInf_le ⟨n, h, rfl⟩

/-- For any `n : ℕ`, `cohomologicalDim G = n + 1` iff `cd(G) ≤ n + 1` and `¬ cd(G) ≤ n`. -/
@[category API, AMS 18 20]
theorem cohomologicalDim_eq_succ_iff (G : Type) [Group G] (n : ℕ) :
    cohomologicalDim G = (n + 1 : ℕ) ↔
      HasCohomologicalDimLE G (n + 1) ∧ ¬ HasCohomologicalDimLE G n := by
  rw [← cohomologicalDim_le_iff, ← cohomologicalDim_le_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self n⟩
  · rintro ⟨hle, hnot⟩
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    cases hcd : cohomologicalDim G with
    | top => simp [hcd] at hle
    | coe m =>
      rw [hcd] at hlt hnot
      have hm : m ≤ n := Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      exact hnot (by exact_mod_cast hm)

/-- `HasCohomologicalDimLE` is invariant under group isomorphism. -/
@[category API, AMS 18 20]
theorem HasCohomologicalDimLE.of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {n : ℕ} (h : HasCohomologicalDimLE G n) : HasCohomologicalDimLE H n := by
  intro A k hk
  have iso := groupCohomology.mapIso e (LinearEquiv.refl ℤ A.V)
    (fun _ => rfl) k (B := Rep.res e.toMonoidHom A)
  exact (h (Rep.res e.toMonoidHom A) k hk).of_iso iso.symm

/-- Isomorphic groups have the same integral cohomological dimension. -/
@[category API, AMS 18 20]
theorem cohomologicalDim_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    cohomologicalDim G = cohomologicalDim H := by
  unfold cohomologicalDim
  congr 2
  ext n
  exact ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- Every trivial (subsingleton) group has integral cohomological dimension `0`. -/
@[category API, AMS 18 20]
theorem cohomologicalDim_eq_zero_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    cohomologicalDim G = 0 := by
  refine le_antisymm ?_ bot_le
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, cohomologicalDim_le_iff]
  intro A k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact isZero_groupCohomology_succ_of_subsingleton A m

/-- `DimLE` is monotone in the dimension bound. -/
@[category API, AMS 55 57]
theorem DimLE.mono {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C] {m n : ℕ}
    (hmn : m ≤ n) (h : DimLE C m) : DimLE C n :=
  fun k hk => h k (lt_of_le_of_lt hmn hk)

/-- Every CW complex satisfying `DimLE C d` is finite dimensional. -/
@[category API, AMS 55 57]
theorem DimLE.finiteDimensional {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    {d : ℕ} (h : DimLE C d) : CWComplex.FiniteDimensional C :=
  ⟨Filter.eventually_atTop.mpr ⟨d + 1, fun n hn => h n (by omega)⟩⟩

/-- Every discrete space carries a 0-dimensional CW structure. -/
@[category API, AMS 55 57]
theorem dimLE_zero_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    DimLE (Set.univ : Set X) 0 := by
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

/-- `HasClassifyingSpaceOfDimLE` is monotone in the dimension bound. -/
@[category API, AMS 20 55]
theorem HasClassifyingSpaceOfDimLE.mono {G : Type} [Group G] {m n : ℕ} (hmn : m ≤ n)
    (h : HasClassifyingSpaceOfDimLE G m) : HasClassifyingSpaceOfDimLE G n := by
  rcases h with ⟨X, t, hT2, hCW, hPC, x, hdim, hasph, heq⟩
  exact ⟨X, t, hT2, hCW, hPC, x, hdim.mono hmn, hasph, heq⟩

/-- `geometricDim G ≤ d` if and only if `HasClassifyingSpaceOfDimLE G d`. -/
@[category API, AMS 20 55]
theorem geometricDim_le_iff (G : Type) [Group G] (d : ℕ) :
    geometricDim G ≤ d ↔ HasClassifyingSpaceOfDimLE G d := by
  constructor
  · intro h
    set S : Set ℕ∞ := (Nat.cast : ℕ → ℕ∞) '' {m : ℕ | HasClassifyingSpaceOfDimLE G m}
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : geometricDim G = ⊤ := by simp [geometricDim, S, hempty]
      rw [htop] at h
      exact (WithTop.coe_lt_top d).not_ge h
    have hmem : sInf S ∈ S := csInf_mem hne
    rcases hmem with ⟨m, hm, hmeq⟩
    have hmd : m ≤ d := by
      exact_mod_cast (hmeq.le.trans h)
    exact hm.mono hmd
  · intro h
    exact sInf_le ⟨d, h, rfl⟩

/-- `HasClassifyingSpaceOfDimLE` is invariant under group isomorphism. -/
@[category API, AMS 20 55]
theorem HasClassifyingSpaceOfDimLE.of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {d : ℕ} (h : HasClassifyingSpaceOfDimLE G d) : HasClassifyingSpaceOfDimLE H d := by
  rcases h with ⟨X, t, hT2, hCW, hPC, x, hdim, hasph, ⟨heq⟩⟩
  exact ⟨X, t, hT2, hCW, hPC, x, hdim, hasph, ⟨heq.trans e⟩⟩

/-- Isomorphic groups have the same geometric dimension. -/
@[category API, AMS 20 55]
theorem geometricDim_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    geometricDim G = geometricDim H := by
  unfold geometricDim
  congr 2
  ext d
  exact ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- Every trivial (subsingleton) group has geometric dimension `0`, witnessed by a point. -/
@[category API, AMS 20 55]
theorem geometricDim_eq_zero_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    geometricDim G = 0 := by
  refine le_antisymm ?_ bot_le
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, geometricDim_le_iff]
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, PUnit.unit,
    dimLE_zero_of_discrete PUnit, isAspherical_of_subsingleton PUnit, ?_⟩
  have hsub : Subsingleton (FundamentalGroup PUnit PUnit.unit) := by
    refine ⟨fun a b => ?_⟩
    cases a with | of pa =>
    cases b with | of pb =>
    congr 1
    induction pa using Quotient.ind with | _ fa =>
    induction pb using Quotient.ind with | _ fb =>
    exact congrArg Quotient.mk'' (Path.ext (funext fun _ => Subsingleton.elim _ _))
  exact ⟨{ toFun := fun _ => 1
           invFun := fun _ => 1
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => Subsingleton.elim _ _
           map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩

/-- The cyclic group of order $2$ has infinite integral cohomological dimension, since
$H^{2m}(C_2, \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z} \neq 0$ for all $m \ge 1$. -/
@[category test, AMS 18 20]
theorem cohomologicalDim_zmod_two :
    cohomologicalDim (Multiplicative (ZMod 2)) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, cohomologicalDim (Multiplicative (ZMod 2)) = n :=
    WithTop.ne_top_iff_exists.mp hne |>.imp fun _ h => h.symm
  have hle : HasCohomologicalDimLE (Multiplicative (ZMod 2)) n :=
    (cohomologicalDim_le_iff _ n).mp hn.le
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg : ∀ x : Multiplicative (ZMod 2), x ∈ Subgroup.zpowers g := by
    intro x
    rcases (show x = 1 ∨ x = g by revert x; decide) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp⟩
  let A : Rep ℤ (Multiplicative (ZMod 2)) := Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ
  let k : ℕ := 2 * (n + 1)
  have hk_gt : n < k := by omega
  have hk_even : Even k := ⟨n + 1, by omega⟩
  have : NeZero k := ⟨by omega⟩
  have hzero : Limits.IsZero (groupCohomology A k) := hle A k hk_gt
  have hker : (1 : ℤ) ∈ LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap := by
    simp [A, Rep.applyAsHom, Rep.sub_hom]
  have hpi : Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg k hk_even ⟨1, hker⟩ = 0 := by
    have hmap : Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg k hk_even = 0 :=
      hzero.eq_of_tgt _ _
    simpa using congrArg (fun f => f ⟨1, hker⟩) hmap
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff] at hpi
  rcases hpi with ⟨y, hy⟩
  have hnorm : A.norm.asHom.hom.toLinearMap y = 2 * y := by
    change (Representation.norm A.ρ) y = 2 * y
    simp [A, Representation.norm, two_mul]
  let y' : ℤ := y
  have hy' : 2 * y' = 1 := hnorm.symm.trans hy
  omega

/-- Concrete check: the trivial group `PUnit` has `cohomologicalDim = 0` and `geometricDim = 0`. -/
@[category test, AMS 18 20 55]
theorem dim_punit : cohomologicalDim PUnit = 0 ∧ geometricDim PUnit = 0 :=
  ⟨cohomologicalDim_eq_zero_of_subsingleton PUnit, geometricDim_eq_zero_of_subsingleton PUnit⟩

/- ### Main conjecture, counterexamples, and Eilenberg–Ganea theorem -/

/-- **Eilenberg–Ganea conjecture** (Eilenberg–Ganea, 1957): every group $G$ of integral
cohomological dimension $2$ admits a $2$-dimensional aspherical CW complex $K(G, 1)$.

**Status: Disproved.** Bestvina and Brady (1997) constructed a finitely generated group $G$ with
$\operatorname{cd}(G) = 2$ such that either $G$ is a counterexample to the Eilenberg–Ganea
conjecture or the Whitehead asphericity conjecture fails. In December 2026, Bartholdi, Ionin,
Kuzminskiy, and Mikhailov ([arXiv:2612.22493](https://arxiv.org/abs/2612.22493)) proved and
formally verified in Lean 4 the Whitehead asphericity conjecture, disproving the Eilenberg–Ganea
conjecture. -/
@[category research solved, AMS 18 20 55]
theorem eilenberg_ganea_conjecture :
    ¬ ∀ (G : Type) [Group G], cohomologicalDim G = 2 →
      HasClassifyingSpaceOfDimLE G 2 := by
  sorry

/-- Equivalent $\operatorname{cd}(G) \le 2$ formulation of the disproved Eilenberg–Ganea
conjecture: it is false that every group with integral cohomological dimension at most $2$ admits
a $2$-dimensional aspherical CW complex $K(G, 1)$. -/
@[category research solved, AMS 18 20 55]
theorem eilenberg_ganea_conjecture.variants.le_two :
    ¬ ∀ (G : Type) [Group G], HasCohomologicalDimLE G 2 →
      HasClassifyingSpaceOfDimLE G 2 := by
  sorry

/-- **Counterexample to the Eilenberg–Ganea conjecture** (Bestvina–Brady 1997; Bartholdi, Ionin,
Kuzminskiy, and Mikhailov, [arXiv:2612.22493](https://arxiv.org/abs/2612.22493)): there exists a
finitely generated group $G$ with integral cohomological dimension $2$ and geometric dimension
$3$. -/
@[category research solved, AMS 18 20 55]
theorem eilenberg_ganea_conjecture.variants.finitely_generated :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      cohomologicalDim G = 2 ∧ geometricDim G = 3 := by
  sorry

/-- **Eilenberg–Ganea theorem** (Eilenberg–Ganea, 1957), case $n \ge 3$: every group $G$ of
integral cohomological dimension $n \ge 3$ has geometric dimension $n$. -/
@[category research solved, AMS 18 20 55]
theorem eilenberg_ganea_theorem.parts.ge_three (G : Type) [Group G] (n : ℕ) (hn : 3 ≤ n)
    (hcd : cohomologicalDim G = n) : geometricDim G = n := by
  sorry

/-- **Eilenberg–Ganea theorem** (Eilenberg–Ganea, 1957), dimension-$2$ upper bound: every group $G$
of integral cohomological dimension $2$ admits a $3$-dimensional aspherical CW complex
$K(G, 1)$. -/
@[category research solved, AMS 18 20 55]
theorem eilenberg_ganea_theorem.parts.dim_two_le_three (G : Type) [Group G]
    (hcd : cohomologicalDim G = 2) : HasClassifyingSpaceOfDimLE G 3 := by
  sorry

/-- For every group $G$, the integral cohomological dimension is bounded above by the geometric
dimension: $\operatorname{cd}(G) \le \operatorname{gd}(G)$. -/
@[category textbook, AMS 18 20 55]
theorem cohomologicalDim_le_geometricDim (G : Type) [Group G] :
    cohomologicalDim G ≤ geometricDim G := by
  sorry

/-- Consistency check: the disproof of the $\operatorname{cd}(G) = 2$ form implies the disproof
of the $\operatorname{cd}(G) \le 2$ form. -/
@[category test, AMS 18 20 55]
theorem eilenberg_ganea_le_two_of_eq_two
    (h : type_of% eilenberg_ganea_conjecture) :
    type_of% eilenberg_ganea_conjecture.variants.le_two := by
  intro hall
  exact h fun G _ hcd => hall G ((cohomologicalDim_le_iff G 2).mp hcd.le)

/-- Consistency check: a finitely generated group with $\operatorname{cd}(G) = 2$ and
$\operatorname{gd}(G) = 3$ refutes the Eilenberg–Ganea conjecture. -/
@[category test, AMS 18 20 55]
theorem eilenberg_ganea_of_finitely_generated
    (h : type_of% eilenberg_ganea_conjecture.variants.finitely_generated) :
    type_of% eilenberg_ganea_conjecture := by
  rcases h with ⟨G, _, _, hcd, hgd⟩
  intro hall
  have hle : geometricDim G ≤ 2 := (geometricDim_le_iff G 2).mpr (hall G hcd)
  rw [hgd] at hle
  exact absurd (show (3 : ℕ) ≤ 2 from by exact_mod_cast hle) (by decide)

end EilenbergGaneaConjecture
