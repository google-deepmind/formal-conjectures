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
# The Hodge Conjecture and Grothendieck's Generalized Hodge Conjecture

Let $X \subseteq \mathbb{C}\mathbb{P}^N$ be a smooth projective complex variety of pure
dimension $d$.

* **Grothendieck's amended Generalized Hodge Conjecture** ([Gr1969]) asserts that for every
  cohomological degree $k$, every integer $c \ge 0$, and every rational sub-Hodge structure
  $H \subseteq H^k(X^{\mathrm{an}}, \mathbb{Q})$ of Hodge coniveau $\ge c$ (i.e., whose
  complexification is spanned by $(p, k - p)$ components with $p \ge c$ and $k - p \ge c$),
  $H$ has geometric coniveau $\ge c$: there exists a Zariski-closed subset $Z \subseteq X$ of
  codimension $\ge c$ (expressed via Zariski Krull dimension as $\dim Z + c \le d$) such that
  $H \subseteq \ker(H^k(X^{\mathrm{an}}, \mathbb{Q}) \to H^k(X^{\mathrm{an}} \setminus Z, \mathbb{Q}))$.
* **The Hodge Conjecture** (a Clay Millennium Prize Problem; [Del2000]) is the specialization
  $k = 2p, c = p$: every rational Hodge class $\alpha \in H^{2p}(X^{\mathrm{an}}, \mathbb{Q}) \cap H^{p,p}(X^{\mathrm{an}})$
  vanishes on the complement of a Zariski-closed subset $Z \subseteq X$ of codimension $\ge p$
  (which by purity and the Gysin sequence is equivalent to $\alpha$ being a $\mathbb{Q}$-linear
  combination of cycle classes of codimension-$p$ algebraic subvarieties of $X$).

The supporting infrastructure lives in `FormalConjecturesForMathlib.AlgebraicGeometry.Hodge`:
* Betti cohomology $H^k(X^{\mathrm{an}}, \mathbb{Q})$ and $H^k(X^{\mathrm{an}}, \mathbb{C})$,
  complex conjugation, and open-complement excision are defined via derived sheaf cohomology
  in `DerivedCategory (AbSheaf X.topCat)`;
* the holomorphic de Rham complex $\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}$ is defined
  directly via basic ($\mathbb{C}^\times$-invariant, horizontal) locally-holomorphic forms on
  the punctured affine cone $\widehat{X} \subset \mathbb{C}^{N+1} \setminus \{0\}$;
* the Hodge filtration $F^p H^k(X^{\mathrm{an}}, \mathbb{C})$ is defined as the preimage under
  $\iota_* : H^k(X^{\mathrm{an}}, \mathbb{C}) \to \mathbb{H}^k(X^{\mathrm{an}}, \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}})$
  of the image of hypercohomology of the stupid truncation
  $\sigma_{\ge p}\Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}} \hookrightarrow \Omega^{\bullet,\mathrm{hol}}_{X^{\mathrm{an}}}$.

## References

- [Del2000] Pierre Deligne, *The Hodge Conjecture*, Clay Mathematics Institute Millennium Prize
  Problem description (2000),
  [claymath.org](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf)
- [Gr1969] Alexander Grothendieck, *Hodge's general conjecture is false for trivial reasons*,
  Topology **8** (1969), 299–303,
  [doi](https://doi.org/10.1016/0040-9383(69)90016-0)
- [Voi2002] Claire Voisin, *Hodge Theory and Complex Algebraic Geometry I & II*, Cambridge Studies
  in Advanced Mathematics **76–77**, Cambridge University Press (2002–2003)
- [HodgeStatement] *Lean 4 formalization and pen-and-paper equivalence proof*,
  [github.com/hodge-computer/statement](https://github.com/hodge-computer/statement)
-/

@[expose] public section

namespace HodgeConjecture

open AlgebraicGeometry.Hodge
open scoped Topology AlgebraicGeometry.Hodge

/-- **Grothendieck's Amended Generalized Hodge Conjecture** ([Gr1969]):
for every smooth projective complex variety $X \subseteq \mathbb{C}\mathbb{P}^N$ of pure
dimension $d$, every cohomological degree $k$, every coniveau $c$, and every rational sub-Hodge
structure $H \subseteq H^k(X^{\mathrm{an}}, \mathbb{Q})$ of Hodge coniveau $\ge c$, $H$ has
geometric coniveau $\ge c$. -/
def GeneralizedHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)),
    HasHodgeConiveau X k c H → HasGeometricConiveau X k c H

/-- **The Hodge Conjecture** in Grothendieck's excision formulation ([Del2000], [Gr1969]):
for every smooth projective complex variety $X \subseteq \mathbb{C}\mathbb{P}^N$ of pure
dimension $d$, every $p : \mathbb{N}$, and every rational Hodge class
$\alpha \in H^{2p}(X^{\mathrm{an}}, \mathbb{Q})$ whose complexification lies in
$H^{p,p}(X^{\mathrm{an}})$, there exists a Zariski-closed subset $Z \subseteq X$ of codimension
$\ge p$ such that $\alpha$ restricts to $0$ in $H^{2p}(X^{\mathrm{an}} \setminus Z, \mathbb{Q})$. -/
def OrdinaryHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) (α : BettiQ X.topCat (2 * p : ℕ)),
    bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p →
    ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
      Z ⊆ X.carrier ∧
      zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
      bettiQRestrict X.topCat (X.complOpen Z hZ) (2 * p : ℕ) α = 0

/-- **The Hodge Conjecture**, one of the seven Clay Millennium Prize Problems ([Del2000]). -/
@[category research open, AMS 14 32]
theorem hodge_conjecture : OrdinaryHodgeConjecture := by
  sorry

/-- **Grothendieck's Amended Generalized Hodge Conjecture** ([Gr1969]). -/
@[category research open, AMS 14 32]
theorem generalized_hodge_conjecture : GeneralizedHodgeConjecture := by
  sorry

/-- Grothendieck's Generalized Hodge Conjecture directly implies the Ordinary Hodge Conjecture
(taking $k = 2p$, $c = p$, and $H = \mathbb{Q} \cdot \alpha$). -/
@[category API, AMS 14 32]
theorem generalized_hodge_conjecture_implies_hodge_conjecture :
    GeneralizedHodgeConjecture → OrdinaryHodgeConjecture := by
  intro hGHC N d X p α hα
  let H : Submodule ℚ (BettiQ X.topCat (2 * p : ℕ)) := Submodule.span ℚ {α}
  have hH_le : complexify H ≤ hodgeComponent X (2 * p) p p := by
    rw [complexify, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe] at hx
    change x ∈ Submodule.span ℚ {α} at hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨q, rfl⟩
    rw [map_smul]
    change (q : ℂ) • bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p
    exact Submodule.smul_mem _ _ hα
  have hconiv : HasHodgeConiveau X (2 * p) p H := by
    apply le_antisymm
    · let i : Fin (2 * p + 1) := ⟨p, by omega⟩
      have hi : p ≤ i.1 ∧ p ≤ 2 * p - i.1 := by
        dsimp [i]
        omega
      refine le_trans ?_ (le_iSup₂_of_le i hi le_rfl)
      have hsub : 2 * p - i.1 = p := by
        dsimp [i]
        omega
      rw [hsub]
      exact le_inf le_rfl hH_le
    · exact iSup₂_le fun _ _ => inf_le_left
  obtain ⟨Z, hZ, hZX, hdim, hker⟩ := hGHC X (2 * p) p H hconiv
  exact ⟨Z, hZ, hZX, hdim, hker (Submodule.subset_span (Set.mem_singleton α))⟩

end HodgeConjecture
