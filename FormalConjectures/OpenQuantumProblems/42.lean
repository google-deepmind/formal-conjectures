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
# Open Quantum Problem 42: Reversible dynamics on composite systems

Can two systems with reversible dynamics be represented in complex quantum theory whenever
their composite admits a reversible transformation outside the local product group?
The local groups must act transitively on pure states, and the composite must be locally
tomographic. Here an embedding preserves local pure states, products, and the specified
reversible dynamics, as detailed in `LocallyTomographicComposite.IsQuantumEmbeddable` below.

The source gives an algebraic condition and describes it as creating correlations. We state
the algebraic question first. The two conditions differ for individual transformations.
On two classical bits, SWAP lies outside the local product group but preserves every product
state. CNOT can correlate a fair bit with an initially fixed bit. We verify both examples and
the diagonal quantum embedding of the classical composite.

`variants.correlating` asks the question with correlation creation as the hypothesis.
`variants.connected` keeps the algebraic hypothesis and requires connected reversible groups
on both local systems and on their composite.

*References:*
- Open Quantum Problems, Problem 42 (B. Dakić and M. Müller, 2017):
  <https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems>
- Formal Conjectures issue #3459:
  <https://github.com/google-deepmind/formal-conjectures/issues/3459>
- [Ba07] J. Barrett, *Information processing in generalized probabilistic theories*,
  Phys. Rev. A 75, 032304 (2007), [arXiv:quant-ph/0508211](https://arxiv.org/abs/quant-ph/0508211).
- [Ha01] L. Hardy, *Quantum theory from five reasonable axioms*,
  [arXiv:quant-ph/0101012](https://arxiv.org/abs/quant-ph/0101012) (2001).
- [dTMSM12] G. de la Torre, L. Masanes, A. J. Short and M. P. Müller,
  *Deriving quantum theory from its local structure and reversibility*,
  Phys. Rev. Lett. 109, 090403 (2012), [arXiv:1110.5482](https://arxiv.org/abs/1110.5482).
- [HW12] L. Hardy and W. K. Wootters,
  *Limited holism and real-vector-space quantum theory*,
  Found. Phys. 42, 454–473 (2012), [arXiv:1005.4870](https://arxiv.org/abs/1005.4870).
- [BGW20] H. Barnum, M. A. Graydon and A. Wilce,
  *Composites and categories of Euclidean Jordan algebras*,
  Quantum 4, 359 (2020), [arXiv:1606.09331](https://arxiv.org/abs/1606.09331).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem42

/- ## Finite-dimensional GPT state spaces and local tomography -/

/-- A finite-dimensional generalized probabilistic theory (GPT) realized in canonical cone-base form
inside `ι → ℝ`, with compact convex state space `states`, order-unit functional `unit`, and an
explicit group `reversibleGroup` of linear automorphisms preserving `states` and `unit`. Including
`reversibleGroup` as data allows subtheories and standard complex quantum theory (whose physical
unitary conjugation group $\mathrm{Ad}(U(d))$ is a proper subgroup of all affine automorphisms,
excluding non-completely-positive transpose maps) to be modeled faithfully. -/
structure GPTSystem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  states : Set (ι → ℝ)
  states_convex : Convex ℝ states
  states_compact : IsCompact states
  states_nonempty : states.Nonempty
  states_span : Submodule.span ℝ states = ⊤
  unit : (ι → ℝ) →ₗ[ℝ] ℝ
  unit_eq_one : ∀ ω ∈ states, unit ω = 1
  reversibleGroup : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
  reversible_mem_states : ∀ g, g ∈ reversibleGroup → ∀ ω, g ω ∈ states ↔ ω ∈ states
  reversible_unit : ∀ g, g ∈ reversibleGroup → ∀ x, unit (g x) = unit x

namespace GPTSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pure states of a GPT system are the extreme points of its convex state space. -/
def pureStates (S : GPTSystem ι) : Set (ι → ℝ) :=
  S.states.extremePoints ℝ

/-- A linear functional is an effect if it evaluates into $[0, 1]$ on all normalized states. -/
def IsEffect (S : GPTSystem ι) (e : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ω ∈ S.states, 0 ≤ e ω ∧ e ω ≤ 1

/-- Reversible transformations act transitively on pure states if every pure state can be carried
to every other pure state by an element of `S.reversibleGroup`. -/
def IsPureStateTransitive (S : GPTSystem ι) : Prop :=
  ∀ α ∈ S.pureStates, ∀ β ∈ S.pureStates,
    ∃ g : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), g ∈ S.reversibleGroup ∧ g α = β

end GPTSystem

/- ## Product states, effects, and reversible transformations under local tomography -/

section Composite

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- Tensor product of two state vectors in `(ιA × ιB) → ℝ`. -/
def tensorState (α : ιA → ℝ) (β : ιB → ℝ) : (ιA × ιB) → ℝ :=
  fun p => α p.1 * β p.2

/-- Product effect $e_A \otimes e_B$ on the locally-tomographic ambient space `(ιA × ιB) → ℝ`. -/
def tensorEffect (eA : (ιA → ℝ) →ₗ[ℝ] ℝ) (eB : (ιB → ℝ) →ₗ[ℝ] ℝ) :
    ((ιA × ιB) → ℝ) →ₗ[ℝ] ℝ where
  toFun ω := ∑ p : ιA × ιB, ω p * (eA (Pi.single p.1 1) * eB (Pi.single p.2 1))
  map_add' ω₁ ω₂ := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r ω := by
    simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

@[category API, AMS 15 81]
theorem tensorEffect_tensorState (eA : (ιA → ℝ) →ₗ[ℝ] ℝ) (eB : (ιB → ℝ) →ₗ[ℝ] ℝ)
    (α : ιA → ℝ) (β : ιB → ℝ) :
    tensorEffect eA eB (tensorState α β) = eA α * eB β := by
  have hα : α = ∑ i : ιA, α i • Pi.single i (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hβ : β = ∑ j : ιB, β j • Pi.single j (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hα, hβ]
  simp only [tensorEffect, tensorState, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    smul_eq_mul]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Tensor product of linear endomorphisms $f_A \otimes f_B$ on `(ιA × ιB) → ℝ`. -/
def tensorLinearMap (fA : (ιA → ℝ) →ₗ[ℝ] (ιA → ℝ)) (fB : (ιB → ℝ) →ₗ[ℝ] (ιB → ℝ)) :
    ((ιA × ιB) → ℝ) →ₗ[ℝ] ((ιA × ιB) → ℝ) where
  toFun ω q := ∑ p : ιA × ιB, ω p * (fA (Pi.single p.1 1) q.1 * fB (Pi.single p.2 1) q.2)
  map_add' ω₁ ω₂ := by
    ext q
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r ω := by
    ext q
    simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

@[category API, AMS 15 81]
lemma tensorLinearMap_id :
    tensorLinearMap (LinearMap.id : (ιA → ℝ) →ₗ[ℝ] (ιA → ℝ))
      (LinearMap.id : (ιB → ℝ) →ₗ[ℝ] (ιB → ℝ)) = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  ext q
  simp [tensorLinearMap, Pi.single_apply, Fintype.sum_prod_type]

@[category API, AMS 15 81]
lemma tensorLinearMap_comp (fA gA : (ιA → ℝ) →ₗ[ℝ] (ιA → ℝ))
    (fB gB : (ιB → ℝ) →ₗ[ℝ] (ιB → ℝ)) :
    tensorLinearMap (fA.comp gA) (fB.comp gB) =
      (tensorLinearMap fA fB).comp (tensorLinearMap gA gB) := by
  apply LinearMap.ext
  intro ω
  ext q
  have hgA (i : ιA) : gA (Pi.single i (1 : ℝ)) =
      ∑ a : ιA, gA (Pi.single i (1 : ℝ)) a • Pi.single a (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hgB (j : ιB) : gB (Pi.single j (1 : ℝ)) =
      ∑ b : ιB, gB (Pi.single j (1 : ℝ)) b • Pi.single b (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [LinearMap.comp_apply, tensorLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  trans ∑ p : ιA × ιB, ω p *
      ∑ r : ιA × ιB, (gA (Pi.single p.1 1) r.1 * gB (Pi.single p.2 1) r.2) *
        (fA (Pi.single r.1 1) q.1 * fB (Pi.single r.2 1) q.2)
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have h1 : fA (gA (Pi.single p.1 1)) q.1 =
        ∑ a : ιA, gA (Pi.single p.1 1) a * fA (Pi.single a 1) q.1 := by
      conv_lhs => rw [hgA p.1]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    have h2 : fB (gB (Pi.single p.2 1)) q.2 =
        ∑ b : ιB, gB (Pi.single p.2 1) b * fB (Pi.single b 1) q.2 := by
      conv_lhs => rw [hgB p.2]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
    rw [h1, h2, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring

/-- Tensor product of invertible linear automorphisms $g_A \otimes g_B$ on `(ιA × ιB) → ℝ`. -/
def tensorLinearEquiv (gA : (ιA → ℝ) ≃ₗ[ℝ] (ιA → ℝ)) (gB : (ιB → ℝ) ≃ₗ[ℝ] (ιB → ℝ)) :
    ((ιA × ιB) → ℝ) ≃ₗ[ℝ] ((ιA × ιB) → ℝ) :=
  { tensorLinearMap gA.toLinearMap gB.toLinearMap with
    invFun := tensorLinearMap gA.symm.toLinearMap gB.symm.toLinearMap
    left_inv := fun ω => by
      have hc := congr_arg (fun f => f ω) (tensorLinearMap_comp gA.symm.toLinearMap gA.toLinearMap
        gB.symm.toLinearMap gB.toLinearMap)
      simpa [LinearEquiv.comp_coe, tensorLinearMap_id] using hc.symm
    right_inv := fun ω => by
      have hc := congr_arg (fun f => f ω) (tensorLinearMap_comp gA.toLinearMap gA.symm.toLinearMap
        gB.toLinearMap gB.symm.toLinearMap)
      simpa [LinearEquiv.comp_coe, tensorLinearMap_id] using hc.symm }

@[category API, AMS 15 81]
theorem tensorLinearEquiv_tensorState (gA : (ιA → ℝ) ≃ₗ[ℝ] (ιA → ℝ))
    (gB : (ιB → ℝ) ≃ₗ[ℝ] (ιB → ℝ)) (α : ιA → ℝ) (β : ιB → ℝ) :
    tensorLinearEquiv gA gB (tensorState α β) = tensorState (gA α) (gB β) := by
  ext q
  have hα : α = ∑ i : ιA, α i • Pi.single i (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hβ : β = ∑ j : ιB, β j • Pi.single j (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => simp only [tensorState]
  conv_rhs => rw [hα, hβ]
  simp only [tensorLinearEquiv, tensorLinearMap, tensorState, LinearEquiv.coe_mk,
    LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A locally-tomographic composite of GPT systems $A$ and $B$ is a GPT system whose state space
lies in $V_A \otimes V_B \cong \mathbb{R}^{\iota_A \times \iota_B}$, contains all product states
$\alpha \otimes \beta$, evaluates nonnegatively on all product effects $e_A \otimes e_B$, shares the
tensor unit $u_A \otimes u_B$, and includes all product reversible transformations $g_A \otimes g_B$.
Because normalized states span `(ιA × ιB) → ℝ`, global states are determined by product
measurements (tomographic locality). -/
structure LocallyTomographicComposite (A : GPTSystem ιA) (B : GPTSystem ιB) where
  system : GPTSystem (ιA × ιB)
  unit_eq : system.unit = tensorEffect A.unit B.unit
  product_states : ∀ α ∈ A.states, ∀ β ∈ B.states, tensorState α β ∈ system.states
  product_effects_nonneg : ∀ eA, A.IsEffect eA → ∀ eB, B.IsEffect eB →
    ∀ ω ∈ system.states, 0 ≤ tensorEffect eA eB ω
  product_reversible : ∀ gA, gA ∈ A.reversibleGroup → ∀ gB, gB ∈ B.reversibleGroup →
    tensorLinearEquiv gA gB ∈ system.reversibleGroup

/-- A composite reversible transformation is a product transformation if it equals $g_A \otimes g_B$
for local reversible transformations $g_A \in G_A$ and $g_B \in G_B$. -/
def LocallyTomographicComposite.IsProductReversible {A : GPTSystem ιA} {B : GPTSystem ιB}
    (_AB : LocallyTomographicComposite A B) (g : ((ιA × ιB) → ℝ) ≃ₗ[ℝ] ((ιA × ιB) → ℝ)) : Prop :=
  ∃ gA : (ιA → ℝ) ≃ₗ[ℝ] (ιA → ℝ), gA ∈ A.reversibleGroup ∧
    ∃ gB : (ιB → ℝ) ≃ₗ[ℝ] (ιB → ℝ), gB ∈ B.reversibleGroup ∧ g = tensorLinearEquiv gA gB

/-- The composite group contains a map outside the local product group. This allows SWAP
on two copies of a system even though SWAP sends every product state to a product state. -/
def LocallyTomographicComposite.HasNonProductReversible {A : GPTSystem ιA} {B : GPTSystem ιB}
    (AB : LocallyTomographicComposite A B) : Prop :=
  ∃ g : ((ιA × ιB) → ℝ) ≃ₗ[ℝ] ((ιA × ιB) → ℝ),
    g ∈ AB.system.reversibleGroup ∧ ¬ AB.IsProductReversible g

/-- A map creates correlations if some product of normalized states is sent to a state that
cannot be written as a product of normalized states. The inputs may be mixed. -/
def LocallyTomographicComposite.CreatesCorrelations {A : GPTSystem ιA} {B : GPTSystem ιB}
    (_AB : LocallyTomographicComposite A B)
    (g : ((ιA × ιB) → ℝ) ≃ₗ[ℝ] ((ιA × ιB) → ℝ)) : Prop :=
  ∃ α ∈ A.states, ∃ β ∈ B.states,
    ¬ ∃ α' ∈ A.states, ∃ β' ∈ B.states, g (tensorState α β) = tensorState α' β'

/-- Some allowed reversible map creates correlations from a product state. -/
def LocallyTomographicComposite.HasCorrelatingReversible {A : GPTSystem ιA} {B : GPTSystem ιB}
    (AB : LocallyTomographicComposite A B) : Prop :=
  ∃ g ∈ AB.system.reversibleGroup, AB.CreatesCorrelations g

/-- Independent local maps take product states to product states. -/
@[category API, AMS 15 20 81]
theorem LocallyTomographicComposite.HasCorrelatingReversible.hasNonProductReversible
    {A : GPTSystem ιA} {B : GPTSystem ιB} {AB : LocallyTomographicComposite A B}
    (h : AB.HasCorrelatingReversible) : AB.HasNonProductReversible := by
  obtain ⟨g, hg, α, hα, β, hβ, hcorr⟩ := h
  refine ⟨g, hg, ?_⟩
  rintro ⟨gA, hA, gB, hB, rfl⟩
  exact hcorr ⟨gA α, (A.reversible_mem_states gA hA α).2 hα,
    gB β, (B.reversible_mem_states gB hB β).2 hβ, tensorLinearEquiv_tensorState gA gB α β⟩

end Composite

/- ## Embeddings into standard finite-dimensional complex quantum theory -/

section QuantumEmbedding

/-- A quantum density matrix is a positive semidefinite complex matrix of trace `1`. -/
def IsDensityMatrix {m : Type*} [Fintype m] (ρ : Matrix m m ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A pure quantum state is a density matrix satisfying the rank-1 idempotence relation
$\rho^2 = \rho$. -/
def IsPureDensityMatrix {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) : Prop :=
  IsDensityMatrix ρ ∧ ρ * ρ = ρ

variable {ιA ιB mA mB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB]

/-- Tensor product of local $\mathbb{R}$-linear quantum state embeddings into
$\mathcal{B}(\mathbb{C}^{m_A} \otimes \mathbb{C}^{m_B})$. -/
noncomputable def tensorMatrixEmbedding
    (embA : (ιA → ℝ) →ₗ[ℝ] Matrix mA mA ℂ)
    (embB : (ιB → ℝ) →ₗ[ℝ] Matrix mB mB ℂ) :
    ((ιA × ιB) → ℝ) →ₗ[ℝ] Matrix (mA × mB) (mA × mB) ℂ where
  toFun ω := ∑ p : ιA × ιB, (ω p : ℝ) • (embA (Pi.single p.1 1) ⊗ₖ embB (Pi.single p.2 1))
  map_add' ω₁ ω₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r ω := by
    simp [mul_smul, Finset.smul_sum]

omit [Fintype mA] [Fintype mB] [DecidableEq mA] [DecidableEq mB] in
@[category API, AMS 15 81]
theorem tensorMatrixEmbedding_tensorState
    (embA : (ιA → ℝ) →ₗ[ℝ] Matrix mA mA ℂ)
    (embB : (ιB → ℝ) →ₗ[ℝ] Matrix mB mB ℂ)
    (α : ιA → ℝ) (β : ιB → ℝ) :
    tensorMatrixEmbedding embA embB (tensorState α β) = embA α ⊗ₖ embB β := by
  have hα : α = ∑ i : ιA, α i • Pi.single i (1 : ℝ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  have hβ : β = ∑ j : ιB, β j • Pi.single j (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  ext a b
  have hA : (embA α) a.1 b.1 = ∑ i : ιA, (α i : ℂ) * (embA (Pi.single i 1)) a.1 b.1 := by
    conv_lhs => rw [hα]
    simp [map_sum, map_smul, Matrix.sum_apply, Complex.real_smul]
  have hB : (embB β) a.2 b.2 = ∑ j : ιB, (β j : ℂ) * (embB (Pi.single j 1)) a.2 b.2 := by
    conv_lhs => rw [hβ]
    simp [map_sum, map_smul, Matrix.sum_apply, Complex.real_smul]
  simp only [tensorMatrixEmbedding, tensorState, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Matrix.kroneckerMap_apply, hA, hB]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- A locally-tomographic composite `AB` is embeddable into standard finite-dimensional complex
quantum theory if there exist dimensions $d_A, d_B$ and injective $\mathbb{R}$-linear state-space
embeddings $\iota_A : V_A \hookrightarrow M_{d_A}(\mathbb{C})$,
$\iota_B : V_B \hookrightarrow M_{d_B}(\mathbb{C})$ such that:
1. local states map to density matrices, and local pure states map to pure density matrices
   (excluding trivial contractions onto mixed neighborhoods of $\frac{1}{d} I$ or non-pure Jordan
   matrix embeddings);
2. composite states map to bipartite density matrices under $\iota_A \otimes \iota_B$;
3. every reversible transformation in $G_A$, $G_B$, and $G_{AB}$ acts on embedded states by
   unitary conjugation $\rho \mapsto U \rho U^\dagger$. -/
def LocallyTomographicComposite.IsQuantumEmbeddable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    {A : GPTSystem ιA} {B : GPTSystem ιB} (AB : LocallyTomographicComposite A B) : Prop :=
  ∃ dA dB : ℕ, ∃ (embA : (ιA → ℝ) →ₗ[ℝ] Matrix (Fin dA) (Fin dA) ℂ)
    (embB : (ιB → ℝ) →ₗ[ℝ] Matrix (Fin dB) (Fin dB) ℂ),
    Function.Injective embA ∧ Function.Injective embB ∧
      (∀ ω ∈ A.states, IsDensityMatrix (embA ω)) ∧
      (∀ ω ∈ B.states, IsDensityMatrix (embB ω)) ∧
      (∀ ω ∈ A.pureStates, IsPureDensityMatrix (embA ω)) ∧
      (∀ ω ∈ B.pureStates, IsPureDensityMatrix (embB ω)) ∧
      (∀ ω ∈ AB.system.states, IsDensityMatrix (tensorMatrixEmbedding embA embB ω)) ∧
      (∀ g, g ∈ A.reversibleGroup → ∃ U : Matrix (Fin dA) (Fin dA) ℂ,
        U ∈ Matrix.unitaryGroup (Fin dA) ℂ ∧
        ∀ ω ∈ A.states, embA (g ω) = U * embA ω * star U) ∧
      (∀ g, g ∈ B.reversibleGroup → ∃ U : Matrix (Fin dB) (Fin dB) ℂ,
        U ∈ Matrix.unitaryGroup (Fin dB) ℂ ∧
        ∀ ω ∈ B.states, embB (g ω) = U * embB ω * star U) ∧
      (∀ g, g ∈ AB.system.reversibleGroup →
        ∃ U : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
          U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ ∧
          ∀ ω ∈ AB.system.states,
            tensorMatrixEmbedding embA embB (g ω) =
              U * tensorMatrixEmbedding embA embB ω * star U)

end QuantumEmbedding

/- ## Non-vacuity and sanity check: classical probability bits with classical CNOT -/

section ClassicalSanityCheck

/-- Linear automorphism induced by right-composition with a permutation `σ : Equiv.Perm ι`. -/
def permLinearEquiv {ι : Type*} (σ : Equiv.Perm ι) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun ω := ω ∘ σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ω := ω ∘ σ.symm
  left_inv ω := by ext i; simp
  right_inv ω := by ext i; simp

@[category API, AMS 15 20]
lemma permLinearEquiv_apply {ι : Type*} (σ : Equiv.Perm ι) (ω : ι → ℝ) (i : ι) :
    permLinearEquiv σ ω i = ω (σ i) :=
  rfl

/-- Subgroup of `(ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)` consisting of all coordinate permutations. -/
def permSubgroup (ι : Type*) : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) where
  carrier := { g | ∃ σ : Equiv.Perm ι, g = permLinearEquiv σ }
  one_mem' := ⟨1, by ext ω i; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    refine ⟨τ * σ, by ext ω i; rfl⟩
  inv_mem' := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ⁻¹, by ext ω i; simp [permLinearEquiv]⟩

/-- The probability simplex as a subset of the ambient vector space of a GPT. -/
def probabilityVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {ω | 0 ≤ ω ∧ ∑ i, ω i = 1}

@[category API, AMS 15 52]
lemma single_mem_probabilityVectors {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilityVectors ι :=
  ⟨Pi.single_nonneg.mpr zero_le_one, by simp⟩

@[category API, AMS 15 20 52]
lemma permSubgroup_probabilityVectors {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {ω : ι → ℝ} :
    permLinearEquiv σ ω ∈ probabilityVectors ι ↔ ω ∈ probabilityVectors ι := by
  constructor <;> rintro ⟨h0, h1⟩
  · refine ⟨fun i => ?_, ?_⟩
    · simpa [permLinearEquiv_apply] using h0 (σ.symm i)
    · rw [← h1]
      exact (Equiv.sum_comp σ ω).symm
  · refine ⟨fun i => h0 (σ i), ?_⟩
    simpa [permLinearEquiv_apply] using (Equiv.sum_comp σ fun i => ω i).trans h1

/-- Classical $N$-outcome probability simplex as a GPT system with full symmetric group $S_N$. -/
noncomputable def classicalSimplexGPT (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    GPTSystem ι where
  states := probabilityVectors ι
  states_convex := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one,
      mul_one, hab]
  states_compact := by
    refine IsCompact.of_isClosed_subset (s := Set.Icc (0 : ι → ℝ) 1) isCompact_Icc ?_ ?_
    · change IsClosed (Set.Ici (0 : ι → ℝ) ∩ {p | ∑ i, p i = 1})
      exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
    · intro p hp
      refine ⟨hp.1, fun i => ?_⟩
      change p i ≤ 1
      rw [← hp.2]
      exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  states_nonempty := ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_probabilityVectors _⟩
  states_span := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (single_mem_probabilityVectors i))
  unit :=
    { toFun := fun ω => ∑ i : ι, ω i
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun r _ => by simp [smul_eq_mul, Finset.mul_sum] }
  unit_eq_one := fun _ hω => hω.2
  reversibleGroup := permSubgroup ι
  reversible_mem_states := by
    rintro _ ⟨σ, rfl⟩ ω
    exact permSubgroup_probabilityVectors
  reversible_unit := by
    rintro _ ⟨σ, rfl⟩ x
    simpa [permLinearEquiv_apply] using Equiv.sum_comp σ x

@[category API, AMS 15 52]
lemma extremePoints_probabilityVectors_fin2
    {ω : Fin 2 → ℝ} (hω : ω ∈ (probabilityVectors (Fin 2)).extremePoints ℝ) :
    ∃ i : Fin 2, ω = Pi.single i 1 := by
  have hmem := hω.1
  have h0 : 0 ≤ ω 0 := hmem.1 0
  have h1 : 0 ≤ ω 1 := hmem.1 1
  have hsum : ω 0 + ω 1 = 1 := by simpa [Fin.sum_univ_two] using hmem.2
  rcases eq_or_lt_of_le h0 with h0z | h0p
  · refine ⟨1, ?_⟩
    ext j
    fin_cases j <;> (simp; linarith)
  rcases eq_or_lt_of_le h1 with h1z | h1p
  · refine ⟨0, ?_⟩
    ext j
    fin_cases j <;> (simp; linarith)
  have hcomb :
      ω 0 • (Pi.single (0 : Fin 2) (1 : ℝ)) + ω 1 • (Pi.single (1 : Fin 2) (1 : ℝ)) = ω := by
    ext j
    fin_cases j <;> simp
  have hseg : ω ∈ openSegment ℝ (Pi.single (0 : Fin 2) (1 : ℝ)) (Pi.single (1 : Fin 2) (1 : ℝ)) :=
    ⟨ω 0, ω 1, h0p, h1p, hsum, hcomb⟩
  have heq := congr_fun
    (hω.2 (single_mem_probabilityVectors (0 : Fin 2)) (single_mem_probabilityVectors (1 : Fin 2)) hseg) 1
  simp at heq
  linarith

/-- Locally-tomographic two-bit classical composite (`Fin 2 × Fin 2` simplex with $S_4$). -/
noncomputable def classicalTwoBitComposite :
    LocallyTomographicComposite (classicalSimplexGPT (Fin 2)) (classicalSimplexGPT (Fin 2)) where
  system := classicalSimplexGPT (Fin 2 × Fin 2)
  unit_eq := by
    apply LinearMap.ext
    intro ω
    simp only [classicalSimplexGPT, tensorEffect, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : (∑ j : Fin 2, (Pi.single p.1 (1 : ℝ) : Fin 2 → ℝ) j) = 1 := by
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have h2 : (∑ j : Fin 2, (Pi.single p.2 (1 : ℝ) : Fin 2 → ℝ) j) = 1 := by
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [h1, h2, mul_one, mul_one]
  product_states := by
    intro α hα β hβ
    refine ⟨fun p => mul_nonneg (hα.1 p.1) (hβ.1 p.2), ?_⟩
    simp only [tensorState, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum, hα.2, hβ.2, one_mul]
  product_effects_nonneg := by
    intro eA heA eB heB ω hω
    dsimp only [tensorEffect, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_nonneg fun p _ => mul_nonneg (hω.1 p) (mul_nonneg ?_ ?_)
    · exact (heA (Pi.single p.1 1) (single_mem_probabilityVectors p.1)).1
    · exact (heB (Pi.single p.2 1) (single_mem_probabilityVectors p.2)).1
  product_reversible := by
    rintro _ ⟨σA, rfl⟩ _ ⟨σB, rfl⟩
    refine ⟨σA.prodCongr σB, ?_⟩
    apply LinearEquiv.ext
    intro ω
    ext q
    have hpt (a : Fin 2) (b : Fin 2) :
        tensorLinearEquiv (permLinearEquiv σA) (permLinearEquiv σB)
          (tensorState (Pi.single a 1) (Pi.single b 1)) q =
          permLinearEquiv (σA.prodCongr σB) (tensorState (Pi.single a 1) (Pi.single b 1)) q := by
      rw [tensorLinearEquiv_tensorState]
      rfl
    have hsingle (a : Fin 2) (b : Fin 2) :
        tensorState (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) = Pi.single (a, b) (1 : ℝ) := by
      ext x
      by_cases h1 : x.1 = a <;> by_cases h2 : x.2 = b <;>
        simp [tensorState, Pi.single_apply, Prod.ext_iff, h1, h2]
    have hω_sum : ω = ∑ p : Fin 2 × Fin 2, ω p • Pi.single p (1 : ℝ) := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hω_sum]
    conv_rhs => rw [hω_sum]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    simpa [hsingle p.1 p.2] using hpt p.1 p.2

@[category test, AMS 15 20 52 81]
theorem classicalBitGPT_isPureStateTransitive :
    (classicalSimplexGPT (Fin 2)).IsPureStateTransitive := by
  intro α hα β hβ
  obtain ⟨i, rfl⟩ := extremePoints_probabilityVectors_fin2 hα
  obtain ⟨j, rfl⟩ := extremePoints_probabilityVectors_fin2 hβ
  refine ⟨permLinearEquiv (Equiv.swap i j), ⟨Equiv.swap i j, rfl⟩, ?_⟩
  ext k
  simp [permLinearEquiv_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- Swapping two bits is reversible and outside the local product group, yet it preserves
all product states. -/
@[category test, AMS 15 20 52 81]
theorem classicalTwoBitComposite_swap :
    let swap := permLinearEquiv (Equiv.prodComm (Fin 2) (Fin 2))
    swap ∈ classicalTwoBitComposite.system.reversibleGroup ∧
      ¬ classicalTwoBitComposite.IsProductReversible swap ∧
      ¬ classicalTwoBitComposite.CreatesCorrelations swap := by
  intro swap
  refine ⟨⟨Equiv.prodComm _ _, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨σ, rfl⟩, _, ⟨τ, rfl⟩, heq⟩
    let x : Fin 2 → ℝ := Pi.single 0 1
    have h := DFunLike.congr_fun heq (tensorState x (fun _ => 1))
    rw [tensorLinearEquiv_tensorState] at h
    have h₀ : x 0 * 1 = x (σ 0) * 1 := congrFun h (0, 0)
    have h₁ : x 1 * 1 = x (σ 0) * 1 := congrFun h (0, 1)
    have hfalse := h₀.trans h₁.symm
    norm_num [x, Pi.single_apply] at hfalse
  · rintro ⟨α, hα, β, hβ, hcorr⟩
    refine hcorr ⟨β, hβ, α, hα, ?_⟩
    funext p
    exact mul_comm (α p.2) (β p.1)

/-- CNOT sends the product of a fair bit and a fixed zero to equal weights on $00$ and $11$.
The resulting probability table has a nonzero determinant, unlike every product distribution. -/
@[category test, AMS 15 20 52 81]
theorem classicalTwoBitComposite_hasCorrelatingReversible :
    classicalTwoBitComposite.HasCorrelatingReversible := by
  let cnot : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (1, 0) (1, 1)
  let fair : Fin 2 → ℝ := fun _ => 1 / 2
  let zero : Fin 2 → ℝ := Pi.single 0 1
  have hfair : fair ∈ probabilityVectors (Fin 2) := by
    exact ⟨fun _ => by norm_num [fair], by norm_num [Fin.sum_univ_two, fair]⟩
  refine ⟨permLinearEquiv cnot, ⟨cnot, rfl⟩, fair, hfair, zero, single_mem_probabilityVectors 0, ?_⟩
  rintro ⟨α, _, β, _, hprod⟩
  let p := permLinearEquiv cnot (tensorState fair zero)
  have hdet : p (0, 0) * p (1, 1) = p (0, 1) * p (1, 0) := by
    dsimp only [p]
    rw [hprod]
    simp only [tensorState]
    ring
  norm_num [p, permLinearEquiv_apply, cnot, Equiv.swap_apply_def, tensorState, fair, zero,
    Pi.single_apply, Prod.ext_iff] at hdet

@[category test, AMS 15 20 52 81]
theorem classicalTwoBitComposite_hasNonProductReversible :
    classicalTwoBitComposite.HasNonProductReversible :=
  classicalTwoBitComposite_hasCorrelatingReversible.hasNonProductReversible

private noncomputable def diagMatrixEmb (ι : Type*) [DecidableEq ι] :
    (ι → ℝ) →ₗ[ℝ] Matrix ι ι ℂ where
  toFun ω := Matrix.diagonal fun i => (ω i : ℂ)
  map_add' ω₁ ω₂ := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' r ω := by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul]

@[category API, AMS 15 81]
private lemma diagMatrixEmb_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (diagMatrixEmb ι) := by
  intro x y hxy
  ext i
  exact Complex.ofReal_injective (by simpa [diagMatrixEmb] using congr_fun (congr_fun hxy i) i)

@[category API, AMS 15 81]
private lemma diagMatrixEmb_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → ℝ} (hω : ω ∈ probabilityVectors ι) :
    IsDensityMatrix (diagMatrixEmb ι ω) := by
  refine ⟨Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
  · exact Complex.zero_le_real.mpr (hω.1 i)
  · simp [diagMatrixEmb, Matrix.trace_diagonal, ← Complex.ofReal_sum, hω.2]

@[category API, AMS 15 20 81]
private lemma diagMatrixEmb_conj_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ω : ι → ℝ) :
    diagMatrixEmb ι (permLinearEquiv σ ω) =
      σ.permMatrix ℂ * diagMatrixEmb ι ω * star (σ.permMatrix ℂ) := by
  ext i j
  simp only [diagMatrixEmb, LinearMap.coe_mk, AddHom.coe_mk, permLinearEquiv_apply,
    Matrix.diagonal_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
  have hterm (k : ι) :
      (∑ x : ι, (σ.permMatrix ℂ) i x * (if x = k then (ω x : ℂ) else 0)) =
        if k = σ i then (ω (σ i) : ℂ) else 0 := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hm : (σ.permMatrix ℂ) i k = if k = σ i then 1 else 0 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
      rw [hm]
      split_ifs with hki
      · subst hki; simp
      · simp
    · intro x _ hxk
      simp [hxk]
    · simp
  have hsum :
      (∑ k : ι, (∑ x : ι, (σ.permMatrix ℂ) i x * (if x = k then (ω x : ℂ) else 0)) *
          (starRingEnd ℂ) ((σ.permMatrix ℂ) j k)) =
        ∑ k : ι, (if k = σ i then (ω (σ i) : ℂ) else 0) *
          (starRingEnd ℂ) ((σ.permMatrix ℂ) j k) :=
    Finset.sum_congr rfl fun k _ => by rw [hterm k]
  rw [hsum, Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte]
    have hm : (σ.permMatrix ℂ) j (σ i) = if i = j then 1 else 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm,
        σ.injective.eq_iff]
    rw [hm]
    by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    simp [hk]
  · simp

@[category API, AMS 15 20 81]
private lemma permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star (σ.permMatrix ℂ) = (σ⁻¹).permMatrix ℂ := Matrix.conjTranspose_permMatrix σ
  rw [hstar, ← Matrix.permMatrix_mul]
  simp

@[category API, AMS 15 81]
private lemma tensorMatrixEmb_diag (ω : (Fin 2 × Fin 2) → ℝ) :
    tensorMatrixEmbedding (diagMatrixEmb (Fin 2)) (diagMatrixEmb (Fin 2)) ω =
      diagMatrixEmb (Fin 2 × Fin 2) ω := by
  ext a b
  simp only [tensorMatrixEmbedding, diagMatrixEmb, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Pi.single_apply, Prod.ext_iff]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro p _ hp
      by_cases h1 : a.1 = p.1 <;> by_cases h2 : a.2 = p.2
      · exact False.elim (hp (Prod.ext h1.symm h2.symm))
      all_goals simp_all
    · simp
  · have hab' : ¬ (a.1 = b.1 ∧ a.2 = b.2) := fun ⟨h1, h2⟩ => hab (Prod.ext h1 h2)
    simp only [hab', ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      simp_all
    · simp_all

@[category test, AMS 15 20 52 81]
theorem classicalTwoBitComposite_isQuantumEmbeddable :
    classicalTwoBitComposite.IsQuantumEmbeddable := by
  refine ⟨2, 2, diagMatrixEmb (Fin 2), diagMatrixEmb (Fin 2),
    diagMatrixEmb_injective, diagMatrixEmb_injective,
    fun _ hω => diagMatrixEmb_density hω,
    fun _ hω => diagMatrixEmb_density hω,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    refine ⟨diagMatrixEmb_density hω.1, ?_⟩
    obtain ⟨i, rfl⟩ := extremePoints_probabilityVectors_fin2 hω
    simp only [diagMatrixEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    by_cases hai : a = i <;> simp [hai]
  · intro ω hω
    refine ⟨diagMatrixEmb_density hω.1, ?_⟩
    obtain ⟨i, rfl⟩ := extremePoints_probabilityVectors_fin2 hω
    simp only [diagMatrixEmb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    by_cases hai : a = i <;> simp [hai]
  · intro ω hω
    rw [tensorMatrixEmb_diag]
    exact diagMatrixEmb_density hω
  · rintro _ ⟨σ, rfl⟩
    exact ⟨σ.permMatrix ℂ, permMatrix_mem_unitaryGroup σ, fun ω _ => diagMatrixEmb_conj_perm σ ω⟩
  · rintro _ ⟨σ, rfl⟩
    exact ⟨σ.permMatrix ℂ, permMatrix_mem_unitaryGroup σ, fun ω _ => diagMatrixEmb_conj_perm σ ω⟩
  · rintro _ ⟨σ, rfl⟩
    refine ⟨σ.permMatrix ℂ, permMatrix_mem_unitaryGroup σ, fun ω _ => ?_⟩
    rw [tensorMatrixEmb_diag, tensorMatrixEmb_diag]
    exact diagMatrixEmb_conj_perm σ ω

end ClassicalSanityCheck

/- ## Main open problem and variants -/

/-- The reversible group is connected in the Euclidean topology on its matrices in the
standard basis. The index type can also be the pair of local index types. -/
def GPTSystem.HasConnectedReversibleGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : GPTSystem ι) : Prop :=
  IsConnected ((fun g : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) => LinearMap.toMatrix' g.toLinearMap) ''
    (S.reversibleGroup : Set ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))))

/-- Open Quantum Problem 42 (Dakić and Müller), algebraic reading.
Suppose the local reversible groups act transitively on pure states. If a locally tomographic
composite admits a reversible transformation outside the local product group, must it embed
into finite-dimensional complex quantum theory? This condition allows SWAP. -/
@[category research open, question, AMS 15 20 52 81]
theorem open_quantum_problem_42 :
    ∀ (nA nB : ℕ) (A : GPTSystem (Fin nA)) (B : GPTSystem (Fin nB))
      (AB : LocallyTomographicComposite A B),
      A.IsPureStateTransitive → B.IsPureStateTransitive →
      AB.HasNonProductReversible → AB.IsQuantumEmbeddable := by
  sorry

/-- Open Quantum Problem 42, correlation-creation reading.
Under the same local transitivity and tomography assumptions, does a quantum embedding exist
if some reversible transformation takes a product state to a correlated state? -/
@[category research open, question, AMS 15 20 52 81]
theorem open_quantum_problem_42.variants.correlating :
    ∀ (nA nB : ℕ) (A : GPTSystem (Fin nA)) (B : GPTSystem (Fin nB))
      (AB : LocallyTomographicComposite A B),
      A.IsPureStateTransitive → B.IsPureStateTransitive →
      AB.HasCorrelatingReversible → AB.IsQuantumEmbeddable := by
  sorry

/-- Open Quantum Problem 42, connected-group variant.
Does the algebraic statement hold if all three reversible groups $G_A$, $G_B$ and $G_{AB}$
are connected in their matrix topologies? -/
@[category research open, question, AMS 15 20 52 54 81]
theorem open_quantum_problem_42.variants.connected :
    ∀ (nA nB : ℕ) (A : GPTSystem (Fin nA)) (B : GPTSystem (Fin nB))
      (AB : LocallyTomographicComposite A B),
      A.HasConnectedReversibleGroup → B.HasConnectedReversibleGroup →
      AB.system.HasConnectedReversibleGroup →
      A.IsPureStateTransitive → B.IsPureStateTransitive →
      AB.HasNonProductReversible → AB.IsQuantumEmbeddable := by
  sorry

end OpenQuantumProblem42
