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
# Deligne's weight-monodromy conjecture

Let $K$ be a finite extension of $\mathbb{Q}_p$, with residue field of cardinality $q$, and let
$X$ be a smooth proper variety over $K$. For $\ell \ne p$, the cohomology
$H^i_{\mathrm{\acute{e}t}}(X_{\overline{K}}, \mathbb{Q}_\ell)$ carries a nilpotent monodromy
operator $N$ and a monodromy filtration $M_\bullet$. The operator $N$ shifts the filtration by
$-2$, and $N^r$ identifies $\mathrm{gr}^M_r$ with $\mathrm{gr}^M_{-r}$.

The weight-monodromy conjecture asserts that $\mathrm{gr}^M_r H^i$ is pure of Frobenius weight
$i + r$: every eigenvalue $\alpha$ of a geometric Frobenius lift satisfies
$|\iota(\alpha)| = q^{(i+r)/2}$ for every embedding $\iota : \overline{\mathbb{Q}}_\ell
\hookrightarrow \mathbb{C}$.

The conjecture is known in equal characteristic, in dimension at most $2$, for abelian
varieties, for complete intersections in smooth projective toric varieties, and for
hyper-Kähler varieties. It remains open in mixed characteristic for general smooth proper
varieties of dimension at least $3$.

*References:*
- [Del70] P. Deligne, *Théorie de Hodge I*, Actes du Congrès International des Mathématiciens,
  Nice, 1970, vol. 1, 425–430.
- [Del80] P. Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS **52** (1980), 137–252.
- [RZ82] M. Rapoport and T. Zink, *Über die lokale Zetafunktion von Shimuravarietäten,
  Monodromiefiltration und verschwindende Zyklen in ungleicher Charakteristik*, Invent. Math.
  **68** (1982), 21–101.
- [dJ96] A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS **83**
  (1996), 51–93.
- [Ito05] T. Ito, *Weight-monodromy conjecture over equal characteristic local fields*, Amer. J.
  Math. **127** (2005), 647–658.
- [Sch12] P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS **116** (2012), 245–313.
- [BKV25] F. Binda, H. Kato and A. Vezzani, *On the $p$-adic weight-monodromy conjecture for
  complete intersections in toric varieties*, Invent. Math. **241** (2025), 559–603.
- [IZ26] K. Ito and H. Zou, *Semisimplicity, purity and Mumford--Tate conjecture for
  hyper-Kähler varieties*, 2026. arXiv:2610.07890.
-/

@[expose] public section

namespace WeightMonodromyConjecture

/-- The monodromy filtration attached to a nilpotent operator `N`. -/
structure MonodromyFiltration {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (N : V →ₗ[F] V) where
  /-- The increasing filtration. -/
  M : ℤ → Submodule F V
  mono : Monotone M
  map_N : ∀ r : ℤ, (M r).map N ≤ M (r - 2)
  /-- `N^r` identifies `gr_r` with `gr_{-r}`. -/
  hardLefschetz : ∀ r : ℕ,
    (∀ v ∈ M r, (N ^ r) v ∈ M (-r)) ∧
    (∀ v ∈ M r, (N ^ r) v ∈ M (-(r : ℤ) - 1) → v ∈ M ((r : ℤ) - 1)) ∧
    (∀ w ∈ M (-(r : ℤ)), ∃ v ∈ M r, (N ^ r) v - w ∈ M (-(r : ℤ) - 1))

/-- An endomorphism is pure of weight `w` when every complex eigenvalue has absolute value
$q^{w/2}$. -/
def IsPureOfWeight {W : Type*} [AddCommGroup W] [Module ℂ W]
    (q : ℕ) (w : ℤ) (Φ : W →ₗ[ℂ] W) : Prop :=
  ∀ α : ℂ, Module.End.HasEigenvalue Φ α → ‖α‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- Cohomological data of a smooth proper variety over a mixed-characteristic local field. -/
structure MixedCharVarietyCohomologyData where
  /-- The residue cardinality. -/
  q : ℕ
  q_gt_one : 1 < q
  /-- The cohomological degree. -/
  deg : ℕ
  /-- The coefficient field of the monodromy operator. -/
  F : Type
  [fieldF : Field F]
  /-- The cohomology space. -/
  V : Type
  [addV : AddCommGroup V]
  [modV : Module F V]
  /-- The nilpotent monodromy operator. -/
  N : V →ₗ[F] V
  /-- The monodromy filtration. -/
  filtration : MonodromyFiltration N
  /-- The graded pieces after extending scalars to $\mathbb{C}$. -/
  gr : ℤ → Type
  [addGr : ∀ r, AddCommGroup (gr r)]
  [modGr : ∀ r, Module ℂ (gr r)]
  /-- The Frobenius action on each graded piece. -/
  frobGr : ∀ r, gr r →ₗ[ℂ] gr r

attribute [instance] MixedCharVarietyCohomologyData.fieldF MixedCharVarietyCohomologyData.addV
  MixedCharVarietyCohomologyData.modV MixedCharVarietyCohomologyData.addGr
  MixedCharVarietyCohomologyData.modGr

/-- The weight-monodromy condition: `gr_r` is pure of weight `deg + r`. -/
def SatisfiesWeightMonodromy (X : MixedCharVarietyCohomologyData) : Prop :=
  ∀ r : ℤ, IsPureOfWeight X.q (X.deg + r) (X.frobGr r)

/-- On a zero space, every endomorphism is pure of every weight. -/
@[category test, AMS 11 14]
theorem isPureOfWeight_subsingleton {W : Type*} [AddCommGroup W] [Module ℂ W] [Subsingleton W]
    (q : ℕ) (w : ℤ) (Φ : W →ₗ[ℂ] W) :
    IsPureOfWeight q w Φ := by
  intro α hα
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hα
  exact (hv.2 (Subsingleton.elim v 0)).elim

/-- Scalar multiplication by `c`, with `|c| = q^{w/2}`, is pure of weight `w`. -/
@[category test, AMS 11 14]
theorem isPureOfWeight_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {q : ℕ} {w : ℤ} {c : ℂ} (hc : ‖c‖ = (q : ℝ) ^ ((w : ℝ) / 2)) :
    IsPureOfWeight q w (c • (LinearMap.id : W →ₗ[ℂ] W)) := by
  intro α hα
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hα
  have hcv : c • v = α • v := by
    simpa using hv.apply_eq_smul
  have : (c - α) • v = 0 := by
    rw [sub_smul, hcv, sub_self]
  have hαc : α = c := by
    have hne : c - α = 0 ∨ v = 0 := smul_eq_zero.mp this
    rcases hne with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact (hv.2 h).elim
  simpa [hαc] using hc

/-- If a Frobenius operator has an eigenvalue and `q > 1`, its weight is unique. -/
@[category test, AMS 11 14]
theorem isPureOfWeight_unique {W : Type*} [AddCommGroup W] [Module ℂ W]
    {q : ℕ} (hq : 1 < q) {Φ : W →ₗ[ℂ] W} {α : ℂ} (hα : Module.End.HasEigenvalue Φ α)
    {w₁ w₂ : ℤ} (h₁ : IsPureOfWeight q w₁ Φ) (h₂ : IsPureOfWeight q w₂ Φ) :
    w₁ = w₂ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have heq : (q : ℝ) ^ ((w₁ : ℝ) / 2) = (q : ℝ) ^ ((w₂ : ℝ) / 2) := by
    rw [← h₁ α hα, h₂ α hα]
  have hbase : (0 : ℝ) < q := lt_trans (by norm_num) hq1
  have hw : (w₁ : ℝ) / 2 = (w₂ : ℝ) / 2 :=
    (Real.rpow_right_inj hbase hq1.ne').mp heq
  exact_mod_cast (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp hw

/-- Iterating `N` sends the `r`-th step of the monodromy filtration into the step of index
`r - 2k`. -/
@[category test, AMS 11 14]
theorem monodromyFiltration_map_pow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {N : V →ₗ[F] V} (M : MonodromyFiltration N) (k : ℕ) (r : ℤ) :
    (M.M r).map (N ^ k) ≤ M.M (r - 2 * k) := by
  induction k generalizing r with
  | zero =>
    intro v hv
    simpa using hv
  | succ k ih =>
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    have hNw : N w ∈ M.M (r - 2) := M.map_N r (Submodule.mem_map_of_mem hw)
    have hmem : (N ^ k) (N w) ∈ (M.M (r - 2)).map (N ^ k) :=
      Submodule.mem_map_of_mem hNw
    have hpow : (N ^ k) (N w) ∈ M.M (r - 2 - 2 * k) := ih (r - 2) hmem
    have hidx : r - 2 - 2 * (k : ℤ) = r - 2 * ((k : ℤ) + 1) := by ring
    have happ : (N ^ (k + 1)) w = (N ^ k) (N w) := by
      rw [pow_succ]
      rfl
    simpa [happ, hidx] using hpow

/-- In the good-reduction case, trivial monodromy and purity of weight `i` on `gr_0` imply the
weight-monodromy condition. -/
@[category test, AMS 11 14]
theorem good_reduction_weight_monodromy (X : MixedCharVarietyCohomologyData)
    (_hN : X.N = 0)
    (hgr : ∀ r : ℤ, r ≠ 0 → Subsingleton (X.gr r))
    (hpure : IsPureOfWeight X.q X.deg (X.frobGr 0)) :
    SatisfiesWeightMonodromy X := by
  intro r
  by_cases hr : r = 0
  · subst hr
    simpa using hpure
  · have := hgr r hr
    exact isPureOfWeight_subsingleton X.q (X.deg + r) (X.frobGr r)

/--
Deligne's weight-monodromy conjecture in mixed characteristic. For every smooth proper variety
over a finite extension of $\mathbb{Q}_p$, every cohomological degree, and every $\ell \ne p$,
the graded piece $\mathrm{gr}^M_r H^i$ is pure of Frobenius weight $i + r$.
-/
@[category research open, AMS 11 14]
theorem weight_monodromy_conjecture (X : MixedCharVarietyCohomologyData) :
    SatisfiesWeightMonodromy X := by
  sorry

end WeightMonodromyConjecture
