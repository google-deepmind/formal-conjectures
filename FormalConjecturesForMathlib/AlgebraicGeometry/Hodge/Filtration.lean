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
/- Adapted from https://github.com/hodge-computer/statement (Apache-2.0). -/
module

public import FormalConjecturesForMathlib.AlgebraicGeometry.Hodge.BettiCohomology
public import FormalConjecturesForMathlib.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import FormalConjecturesForMathlib.AlgebraicGeometry.Hodge.ProjectiveVariety

/-!
# Hodge Filtration, Hodge Coniveau, and Geometric Coniveau

This module combines the smooth projective variety API, the Euler-cone holomorphic de Rham
complex $\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}$, and derived sheaf cohomology
to define:
* `holDeRhamComparison X` and the preimage Hodge filtration `hodgeFiltration X k p`,
* the $(p, q)$ Hodge components `hodgeComponent X k p q`,
* `IsHodgeSubstructure`, `HasHodgeConiveau`, and `HasGeometricConiveau`,
together with structural sanity theorems (antitonicity, $F^0 = \top$, vanishing for $p > d$,
and trivial geometric coniveau of $\bot$).
-/

@[expose] public section

namespace AlgebraicGeometry.Hodge

open CategoryTheory TopologicalSpace
open scoped Topology AlgebraicGeometry.Hodge

/- ### Hodge Filtration and Hodge Components -/

/-- Packaging the holomorphic de Rham complex $\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}$
and the constant-sheaf inclusion $\mathbb{C}_{X^{\mathrm{an}}}[0] \to \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}$
into a `ComplexComparison` on `X.topCat`. -/
noncomputable def holDeRhamComparison {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ComplexComparison X.topCat where
  complex := holDeRhamComplex X
  smul := holDeRhamSmul X
  toComplex := constToHolDeRham X
  toComplex_smul := constToHolDeRham_smul X

/-- The $p$-th step $F^p H^k(X^{\mathrm{an}}, \mathbb{C}) \subseteq H^k(X^{\mathrm{an}}, \mathbb{C})$
of the Hodge filtration, defined as the preimage under
$\iota_* : H^k(X^{\mathrm{an}}, \mathbb{C}) \to \mathbb{H}^k(X^{\mathrm{an}}, \Omega^{\bullet,\mathrm{hol}})$
of the image of hypercohomology of the stupid truncation
$\sigma_{\ge p} \Omega^{\bullet,\mathrm{hol}} \hookrightarrow \Omega^{\bullet,\mathrm{hol}}$. -/
noncomputable def hodgeFiltration {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  filtrationSubmodule (holDeRhamComparison X) k p

/-- The $(p, q)$ Hodge component
$H^{p,q}(X^{\mathrm{an}}) := F^p H^k(X^{\mathrm{an}}, \mathbb{C}) \cap \overline{F^q H^k(X^{\mathrm{an}}, \mathbb{C})}$
inside complex Betti cohomology $H^k(X^{\mathrm{an}}, \mathbb{C})$. -/
noncomputable def hodgeComponent {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  hodgeFiltration X k p ⊓ conjSubmodule (hodgeFiltration X k q)

/- ### Sub-Hodge Structures, Hodge Coniveau, and Geometric Coniveau -/

/-- A rational subspace $H \subseteq H^k(X^{\mathrm{an}}, \mathbb{Q})$ is a **rational sub-Hodge
structure** if its complexification $H_{\mathbb{C}} \subseteq H^k(X^{\mathrm{an}}, \mathbb{C})$ is
spanned by its $(p, k - p)$ pieces $H_{\mathbb{C}} \cap H^{p, k - p}(X^{\mathrm{an}})$. -/
def IsHodgeSubstructure {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  complexify H =
    ⨆ p : Fin (k + 1), complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- A rational subspace $H \subseteq H^k(X^{\mathrm{an}}, \mathbb{Q})$ is a rational sub-Hodge
structure of **Hodge coniveau $\ge c$** if its complexification $H_{\mathbb{C}}$ is spanned by
its $(p, k - p)$ pieces with both $p \ge c$ and $k - p \ge c$. -/
def HasHodgeConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  complexify H =
    ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- A rational subspace $H \subseteq H^k(X^{\mathrm{an}}, \mathbb{Q})$ has **geometric coniveau
$\ge c$** if there exists a Zariski-closed algebraic subset $Z \subseteq X$ of codimension
$\ge c$ (expressed via Zariski Krull dimension as $\dim Z + c \le d$ in `WithBot ℕ∞`) such that
$H$ lies in the kernel of the restriction map
$H^k(X^{\mathrm{an}}, \mathbb{Q}) \to H^k(X^{\mathrm{an}} \setminus Z, \mathbb{Q})$. -/
def HasGeometricConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
    Z ⊆ X.carrier ∧
    zariskiDim Z + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
    H ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)

/- ### Structural Sanity Checks -/

/-- The Hodge filtration is decreasing: $p \le q \implies F^q H^k(X^{\mathrm{an}}, \mathbb{C}) \le F^p H^k(X^{\mathrm{an}}, \mathbb{C})$. -/
theorem hodgeFiltration_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p q : ℕ} (h : p ≤ q) :
    hodgeFiltration X k q ≤ hodgeFiltration X k p :=
  filtrationSubmodule_antitone (holDeRhamComparison X) k (Int.ofNat_le.mpr h)

/-- The $0$-th step of the Hodge filtration is the entire cohomology space: $F^0 = \top$. -/
theorem hodgeFiltration_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
    hodgeFiltration X k 0 = ⊤ :=
  filtrationSubmodule_eq_top_of_isZero_lt (holDeRhamComparison X) k (holDeRhamComplex_isZero_of_lt X)

/-- Unconditionally (without formalizing the holomorphic Poincaré lemma), $F^p$ for $p > d$
equals the kernel of the comparison map
$\iota_* : H^k(X^{\mathrm{an}}, \mathbb{C}) \to \mathbb{H}^k(X^{\mathrm{an}}, \Omega^{\bullet,\mathrm{hol}})$. -/
theorem hodgeFiltration_eq_ker_of_gt {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p : ℕ} (hp : d < p) :
    letI : Module ℂ (Hypercohomology X.topCat (holDeRhamComparison X).complex k) :=
      hypercohomologyModule ⊤ (holDeRhamComparison X).smul k
    hodgeFiltration X k p = LinearMap.ker ((holDeRhamComparison X).comparisonLinearMap k) := by
  refine filtrationSubmodule_eq_ker_of_isZero_ge (holDeRhamComparison X) k p fun n hn => ?_
  exact holDeRhamComplex_isZero_of_gt X n (by omega)

/-- Under the holomorphic Poincaré lemma (`QuasiIso (constToHolDeRham X)`), $F^p = \bot$ for all
$p > d$. -/
theorem hodgeFiltration_eq_bot_of_gt_of_quasiIso {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (k : ℕ) {p : ℕ} (hp : d < p) [hqi : QuasiIso (constToHolDeRham X)] :
    hodgeFiltration X k p = ⊥ := by
  have : QuasiIso (holDeRhamComparison X).toComplex := hqi
  refine filtrationSubmodule_eq_bot_of_isZero_ge_of_quasiIso (holDeRhamComparison X) k p
    fun n hn => ?_
  exact holDeRhamComplex_isZero_of_gt X n (by omega)

/-- `HasHodgeConiveau X k c H` implies that $H$ is a sub-Hodge structure and that $H_{\mathbb{C}}$
lies in both $F^c$ and $\overline{F^c}$. -/
theorem hasHodgeConiveau_implies {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (hH : HasHodgeConiveau X k c H) :
    IsHodgeSubstructure X k H ∧
      complexify H ≤ hodgeFiltration X k c ∧
      complexify H ≤ conjSubmodule (hodgeFiltration X k c) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine le_trans hH.le ?_
      exact iSup₂_le fun p _ => le_iSup (fun q : Fin (k + 1) =>
        complexify H ⊓ hodgeComponent X k q.1 (k - q.1)) p
    · exact iSup_le fun _ => inf_le_left
  · rw [hH]
    refine iSup₂_le fun p hp => ?_
    exact le_trans inf_le_right (le_trans inf_le_left (hodgeFiltration_antitone X k hp.1))
  · rw [hH]
    refine iSup₂_le fun p hp => ?_
    refine le_trans inf_le_right (le_trans inf_le_right ?_)
    exact Submodule.map_mono (hodgeFiltration_antitone X k hp.2)

/-- Hodge coniveau $\ge 0$ is equivalent to being a rational sub-Hodge structure. -/
theorem hasHodgeConiveau_zero_iff {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) :
    HasHodgeConiveau X k 0 H ↔ IsHodgeSubstructure X k H := by
  simp [HasHodgeConiveau, IsHodgeSubstructure]

/-- The zero subspace $\bot$ trivially has geometric coniveau $\ge c$ for all $k, c$ (via $Z = \emptyset$). -/
theorem hasGeometricConiveau_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    HasGeometricConiveau X k c ⊥ := by
  have hEmpty : IsClosed[zariskiTopology N] (∅ : Set (CP N)) := by
    let _ := zariskiTopology N
    exact isClosed_empty
  refine ⟨∅, hEmpty, Set.empty_subset _, ?_, bot_le⟩
  have hdim : zariskiDim (∅ : Set (CP N)) = ⊥ := by
    unfold zariskiDim topologicalKrullDim
    let _ : TopologicalSpace (∅ : Set (CP N)) :=
      TopologicalSpace.induced Subtype.val (zariskiTopology N)
    have : IsEmpty (IrreducibleCloseds (∅ : Set (CP N))) :=
      ⟨fun s => s.isIrreducible.nonempty.elim fun x _ => x.2⟩
    exact Order.krullDim_eq_bot_iff.mpr this
  rw [hdim]
  exact bot_le

end AlgebraicGeometry.Hodge
