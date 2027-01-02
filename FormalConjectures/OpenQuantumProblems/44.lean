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
# Open Quantum Problem 44: Complexity of the separability problem

Let $\operatorname{Sep}(d, d)$ denote the convex set of separable density matrices acting on the
bipartite Hilbert space $\mathbb{C}^d \otimes \mathbb{C}^d$:
$$\operatorname{Sep}(d, d) = \operatorname{conv}\{\alpha \otimes \beta :
\alpha, \beta \in \mathcal{D}(\mathbb{C}^d)\}.$$
The *$\varepsilon$-weak membership problem* for $\operatorname{Sep}(d, d)$ in trace distance is the
promise problem of deciding, given a bipartite density matrix $\rho$ on
$\mathbb{C}^d \otimes \mathbb{C}^d$ (specified classically by its matrix entries) and an accuracy
parameter $\varepsilon > 0$, whether $\rho \in \operatorname{Sep}(d, d)$ or
$D(\rho, \operatorname{Sep}(d, d)) \ge \varepsilon$, where
$D(\rho, \sigma) = \frac{1}{2} \|\rho - \sigma\|_1$ is the trace distance.

**Problem:** Determine the computational complexity of the $\varepsilon$-weak membership problem for
$\operatorname{Sep}(d, d)$ in trace distance as a function of $d$ and $\varepsilon$.

## Background and connection to $\mathrm{QMA}(2)$

The complexity of the separability problem is closely linked to quantum proof systems with
unentangled witnesses, notably $\mathrm{QMA}(2)$ [BT09, ABDFS09, CD10, HM13]. The best known
unconditional bounds are $\mathrm{QMA} \subseteq \mathrm{QMA}(2) \subseteq \mathrm{NEXP}$. As noted
on the Open Quantum Problems page, a quasipolynomial-time ($d^{O(\log d)}$) algorithm for
constant-$\varepsilon$ weak membership in trace distance would imply
$\mathrm{QMA}(2) \subseteq \mathrm{EXP}$ (and a parallel quasipolynomial-time algorithm would imply
$\mathrm{QMA}(2) \subseteq \mathrm{PSPACE}$).

## Known partial results

- **Strong NP-hardness for inverse-polynomial $\varepsilon$:** Gurvits [Gu03] proved NP-hardness
  under polynomial-time Turing reductions for inverse-exponential $\varepsilon$, and Gharibian
  [Gh10] strengthened this to strong NP-hardness (again under polynomial-time Turing reductions,
  via Liu's `WOPT ≤_T WMEM` reduction; many-one NP-hardness remains open [Io07, Gh10]) for
  $\varepsilon = 1 / \operatorname{poly}(d)$ (in Euclidean norm, hence also in trace distance). We
  state this as `separability_poly_time.variants.strong_np_hard`.
- **Quasipolynomial-time algorithm in Frobenius and LOCC norms:** Brandão, Christandl and Yard
  [BCY11] gave a quasipolynomial-time ($\exp(O(\varepsilon^{-2} \log^2 d))$) algorithm for the
  $\varepsilon$-weak membership problem when distance is measured in the Frobenius (Euclidean) norm
  or the one-way LOCC norm. We state the Frobenius-norm result as
  `separability_quasipoly_time.variants.frobenius_norm`.
- **Optimization over separable states:** Shi and Wu [SW15] gave an $\varepsilon$-net algorithm for
  estimating $\max_{\sigma \in \operatorname{Sep}(d, d)} \operatorname{Tr}(Q \sigma)$ in time
  exponential in the Frobenius norm $\|Q\|_F$.

*References:*
- Open Quantum Problems, Problem 44:
  <https://oqp.iqoqi.oeaw.ac.at/complexity-of-the-separability-problem>
- Open Quantum Problems master list:
  <https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems>
- Formal Conjectures issue #3461:
  <https://github.com/google-deepmind/formal-conjectures/issues/3461>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [Gu03] L. Gurvits, *Classical deterministic complexity of Edmonds' problem and quantum
  entanglement*, STOC 2003,
  [arXiv:quant-ph/0303055](https://arxiv.org/abs/quant-ph/0303055).
- [Io07] L. M. Ioannou, *Computational complexity of the quantum separability problem*,
  Quantum Inf. Comput. 7(4), 335–370 (2007),
  [arXiv:quant-ph/0603199](https://arxiv.org/abs/quant-ph/0603199).
- [BT09] H. Blier and A. Tapp, *All languages in NP have very short quantum proofs*,
  ICQNM 2009, [arXiv:0709.0738](https://arxiv.org/abs/0709.0738).
- [ABDFS09] S. Aaronson, S. Beigi, A. Drucker, B. Fefferman and P. Shor, *The power of
  unentanglement*, Theory Comput. 5, 1–42 (2009),
  [arXiv:0804.0802](https://arxiv.org/abs/0804.0802).
- [Gh10] S. Gharibian, *Strong NP-hardness of the quantum separability problem*,
  Quantum Inf. Comput. 10, 343–360 (2010),
  [arXiv:0810.4507](https://arxiv.org/abs/0810.4507).
- [CD10] J. Chen and A. Drucker, *Short multi-prover quantum proofs for SAT without entangled
  measurements*, [arXiv:1011.0716](https://arxiv.org/abs/1011.0716) (2010).
- [BCY11] F. G. S. L. Brandão, M. Christandl and J. Yard, *A quasipolynomial-time algorithm for
  the quantum separability problem*, STOC 2011,
  [arXiv:1011.2751](https://arxiv.org/abs/1011.2751).
- [HM13] A. W. Harrow and A. Montanaro, *Testing product states, quantum Merlin-Arthur games and
  tensor optimisation*, J. ACM 60(1), 1–43 (2013),
  [arXiv:1001.0017](https://arxiv.org/abs/1001.0017).
- [SW15] Y. Shi and X. Wu, *Epsilon-net method for optimizations over separable states*,
  Theor. Comput. Sci. 598, 51–63 (2015),
  [arXiv:1112.0808](https://arxiv.org/abs/1112.0808).
-/

@[expose] public section

open Matrix ComplexityTheory BitstringEncoding Turing
open scoped Matrix Kronecker ComplexOrder MatrixOrder

namespace OpenQuantumProblem44

/-! ### Separable states and matrix distances -/

/-- The set of bipartite product density matrices $\alpha \otimes \beta$ on
$\mathbb{C}^d \otimes \mathbb{C}^d$. -/
def productStates (d : ℕ) : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  { ρ | ∃ (α β : Matrix (Fin d) (Fin d) ℂ),
      α.IsDensityMatrix ∧ β.IsDensityMatrix ∧ ρ = α ⊗ₖ β }

/-- The convex set $\operatorname{Sep}(d, d)$ of separable density matrices on
$\mathbb{C}^d \otimes \mathbb{C}^d$, defined as the real convex hull of product states. -/
noncomputable def separableStates (d : ℕ) : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  convexHull ℝ (productStates d)

/-- The trace norm (Schatten $1$-norm) $\|X\|_1 = \operatorname{Tr}(\sqrt{X^\dagger X})$. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

/-- The trace distance $D(\rho, \sigma) = \frac{1}{2} \|\rho - \sigma\|_1$. -/
noncomputable def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (1 / 2 : ℝ) * traceNorm (ρ - σ)

/-- The trace distance from a bipartite matrix $\rho$ to $\operatorname{Sep}(d, d)$, defined as
$\inf_{\sigma \in \operatorname{Sep}(d, d)} \frac{1}{2} \|\rho - \sigma\|_1$. -/
noncomputable def traceDistToSep {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  sInf (traceDist ρ '' separableStates d)

/-- The Frobenius (Euclidean / Hilbert–Schmidt) norm $\|X\|_F = \sqrt{\sum_{i,j} |X_{ij}|^2}$. -/
noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

/-- The Frobenius (Euclidean) distance from a bipartite matrix $\rho$ to $\operatorname{Sep}(d, d)$.
-/
noncomputable def frobeniusDistToSep {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  sInf ((fun σ => frobeniusNorm (ρ - σ)) '' separableStates d)

/-- The partial transpose $X^{T_2}$ on the second tensor factor. -/
def partialTranspose {n m : Type*} (X : Matrix (n × m) (n × m) ℂ) :
    Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- A bipartite matrix has positive partial transpose (is PPT) if $X^{T_2} \succeq 0$. -/
def IsPPT {n m : Type*} (X : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose X).PosSemidef

/-! ### Classical input encoding and promise problems -/

/-- A rational complex number $a + bi \in \mathbb{Q}[i]$, represented as `(a, b)`. -/
abbrev RatComplex := ℚ × ℚ

/-- Embed a rational complex number into $\mathbb{C}$. -/
def RatComplex.toComplex (z : RatComplex) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

/-- A classically encoded $d^2 \times d^2$ rational-complex matrix representing an operator on
$\mathbb{C}^d \otimes \mathbb{C}^d$, stored as its local dimension $d$ together with a flat
row-major list of $d^4$ entries in $\mathbb{Q}[i]$. -/
structure SepMatrix where
  /-- The local dimension $d$ of $\mathbb{C}^d \otimes \mathbb{C}^d$. -/
  dim : ℕ
  /-- Flattened $d^2 \times d^2$ matrix entries over $\mathbb{Q}[i]$ in row-major order. -/
  entries : List RatComplex

instance : BitstringEncoding SepMatrix :=
  BitstringEncoding.ofLeftInverse
    (fun x : SepMatrix => (x.dim, x.entries))
    (fun p => some ⟨p.1, p.2⟩)
    (fun _ => rfl)

/-- Interpret a `SepMatrix` as a complex matrix on $\mathbb{C}^d \otimes \mathbb{C}^d$, reading
its flat row-major entry list (and padding out-of-range positions with `0`). -/
def SepMatrix.toMatrix (x : SepMatrix) :
    Matrix (Fin x.dim × Fin x.dim) (Fin x.dim × Fin x.dim) ℂ :=
  fun i j =>
    let idx := ((i.1.val * x.dim + i.2.val) * x.dim + j.1.val) * x.dim + j.2.val
    (x.entries.getD idx (0, 0)).toComplex

/-- A `SepMatrix` is a valid bipartite density-matrix input if $d > 0$, it carries exactly $d^4$
entries, and the resulting matrix is a density matrix on $\mathbb{C}^d \otimes \mathbb{C}^d$. -/
def SepMatrix.IsValidState (x : SepMatrix) : Prop :=
  0 < x.dim ∧ x.entries.length = x.dim ^ 4 ∧ x.toMatrix.IsDensityMatrix

/-- A promise problem over an input type `α` consists of disjoint sets of YES and NO instances. -/
structure PromiseProblem (α : Type*) where
  /-- The set of YES instances. -/
  yes : Set α
  /-- The set of NO instances. -/
  no : Set α
  /-- The YES and NO sets are disjoint. -/
  disjoint : Disjoint yes no

/-- A total Boolean function `f : α → Bool` solves a promise problem `P` if it outputs `true` on
every YES instance and `false` on every NO instance. -/
def PromiseProblem.Solves {α : Type*} (P : PromiseProblem α) (f : α → Bool) : Prop :=
  (∀ x ∈ P.yes, f x = true) ∧ (∀ x ∈ P.no, f x = false)

/-- One step of a deterministic adaptive oracle machine querying a Boolean oracle over `α`:
either submit a query `q : α` or halt with Boolean output `b : Bool`. -/
inductive OracleStep (α : Type) where
  | query (q : α)
  | halt (b : Bool)

instance {α : Type} [BitstringEncoding α] : BitstringEncoding (OracleStep α) :=
  BitstringEncoding.ofLeftInverse
    (fun s => match s with | .query q => ([q], false) | .halt b => ([], b))
    (fun p => match p with
      | ([q], false) => some (.query q)
      | ([], b) => some (.halt b)
      | _ => none)
    (fun s => by cases s <;> rfl)

/-- A deterministic adaptive oracle machine querying a Boolean oracle over `α`. Given the original
input `x : List Bool` and the list `answers : List Bool` of oracle responses received so far,
`step (x, answers)` computes either the next query `OracleStep.query q` or the final Boolean
decision `OracleStep.halt b`. Execution performs at most `queryBound.eval x.length` adaptive
queries, halting with `false` if the bound is exceeded. -/
structure PolyTimeOracleMachine (α : Type) where
  /-- Polynomial upper bound on the number of adaptive oracle queries. -/
  queryBound : Polynomial ℕ
  /-- Step function mapping `(input, oracleAnswersSoFar)` to the next query or halting output. -/
  step : (List Bool × List Bool) → OracleStep α

/-- Execute `M` with oracle `O : α → Bool` on input `x` for at most `rem` remaining queries,
given oracle answers `answers` received so far. -/
def PolyTimeOracleMachine.runAux {α : Type} (M : PolyTimeOracleMachine α) (O : α → Bool)
    (x : List Bool) : ℕ → List Bool → Bool
  | 0, answers =>
    match M.step (x, answers) with
    | .halt b => b
    | .query _ => false
  | rem + 1, answers =>
    match M.step (x, answers) with
    | .halt b => b
    | .query q => M.runAux O x rem (answers ++ [O q])

/-- Output of oracle machine `M` on input `x` with oracle `O : α → Bool`. -/
def PolyTimeOracleMachine.eval {α : Type} (M : PolyTimeOracleMachine α) (O : α → Bool)
    (x : List Bool) : Bool :=
  M.runAux O x (M.queryBound.eval x.length) []

/-- A decision problem `L` is polynomial-time Turing (Cook) reducible to a promise problem `P` if
there is a deterministic polynomial-time adaptive oracle machine `M` that decides `L` whenever
given access to any total solver `O` for `P` (whose outputs outside `P.yes ∪ P.no` are arbitrary).
-/
def PolyTimeTuringReducible {α : Type} [BitstringEncoding α]
    (L : DecisionProblem) (P : PromiseProblem α) : Prop :=
  ∃ M : PolyTimeOracleMachine α, IsPolyTime M.step ∧
    ∀ O : α → Bool, P.Solves O → ∀ x : List Bool, M.eval O x = L x

/-- A promise problem `P` is NP-hard under polynomial-time Turing (Cook) reductions if every
language in `NP` is polynomial-time Turing reducible to `P`. -/
def PromiseProblem.IsTuringNPHard {α : Type} [BitstringEncoding α]
    (P : PromiseProblem α) : Prop :=
  ∀ L ∈ NP, PolyTimeTuringReducible L P

/-- A function is computable in *quasipolynomial time* if there is a deterministic Turing machine
computing it in time at most $c (n + 2)^{c (\lfloor \log_2 (n + 2) \rfloor + 1)^k}$ on inputs of
bit-length $n$, for some constants $c, k \in \mathbb{N}$. -/
def IsQuasiPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) : Prop :=
  ∃ (M : TM2ComputableInTime (bitEncode (α := α)) (bitEncode (α := β)) f) (c k : ℕ),
    ∀ n, M.time n ≤ c * (n + 2) ^ (c * (Nat.log 2 (n + 2) + 1) ^ k)

/-! ### Basic API and sanity tests -/

/-- $\operatorname{Sep}(d, d)$ is convex. -/
@[category API, AMS 52 81]
theorem convex_separableStates (d : ℕ) : Convex ℝ (separableStates d) :=
  convex_convexHull ℝ (productStates d)

/-- Every product of density matrices is separable. -/
@[category API, AMS 15 81]
theorem kronecker_mem_separableStates {d : ℕ} {α β : Matrix (Fin d) (Fin d) ℂ}
    (hα : α.IsDensityMatrix) (hβ : β.IsDensityMatrix) :
    α ⊗ₖ β ∈ separableStates d :=
  subset_convexHull ℝ (productStates d) ⟨α, β, hα, hβ, rfl⟩

/-- Every separable state is a density matrix. -/
@[category API, AMS 15 52 81]
theorem isDensityMatrix_of_mem_separableStates {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ ∈ separableStates d) :
    ρ.IsDensityMatrix := by
  have hconv : Convex ℝ { M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | M.IsDensityMatrix } := by
    intro A hA B hB a b ha hb hab
    refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
    simp only [Matrix.trace_add, Matrix.trace_smul, hA.2, hB.2, Complex.real_smul, mul_one]
    exact_mod_cast hab
  have hsub : productStates d ⊆ { M | M.IsDensityMatrix } := by
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    exact ⟨hα.1.kronecker hβ.1, by simp [Matrix.trace_kronecker, hα.2, hβ.2]⟩
  exact convexHull_min hsub hconv hρ

/-- For $d > 0$, $\operatorname{Sep}(d, d)$ is nonempty. -/
@[category API, AMS 52 81]
theorem separableStates_nonempty {d : ℕ} (hd : 0 < d) : (separableStates d).Nonempty := by
  let i0 : Fin d := ⟨0, hd⟩
  have h0 : (Matrix.single i0 i0 (1 : ℂ)).IsDensityMatrix :=
    Matrix.isDensityMatrix_single_diag_one i0
  exact ⟨_, kronecker_mem_separableStates h0 h0⟩

/-- Explicit convex-combination characterization of $\operatorname{Sep}(d, d)$: a matrix lies in
$\operatorname{Sep}(d, d)$ if and only if it is a finite convex combination of product states. -/
@[category API, AMS 15 52 81]
theorem mem_separableStates_iff {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} :
    ρ ∈ separableStates d ↔
      ∃ (r : ℕ) (p : Fin r → ℝ) (α β : Fin r → Matrix (Fin d) (Fin d) ℂ),
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, (α i).IsDensityMatrix) ∧
          (∀ i, (β i).IsDensityMatrix) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i) := by
  constructor
  · intro hρ
    let S : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
      { M | ∃ (r : ℕ) (p : Fin r → ℝ) (α β : Fin r → Matrix (Fin d) (Fin d) ℂ),
          (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, (α i).IsDensityMatrix) ∧
            (∀ i, (β i).IsDensityMatrix) ∧ M = ∑ i, p i • (α i ⊗ₖ β i) }
    have hsub : productStates d ⊆ S := by
      rintro _ ⟨α, β, hα, hβ, rfl⟩
      exact ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, by simp,
        fun _ => hα, fun _ => hβ, by simp⟩
    have hconv : Convex ℝ S := by
      rintro _ ⟨r₁, p₁, α₁, β₁, hp₁, hs₁, hα₁, hβ₁, rfl⟩
        _ ⟨r₂, p₂, α₂, β₂, hp₂, hs₂, hα₂, hβ₂, rfl⟩ a b ha hb hab
      refine ⟨r₁ + r₂, Fin.append (fun i => a * p₁ i) (fun j => b * p₂ j),
        Fin.append α₁ α₂, Fin.append β₁ β₂, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa using mul_nonneg ha (hp₁ i₁)
        · simpa using mul_nonneg hb (hp₂ i₂)
      · rw [Fin.sum_univ_add]
        simp [← Finset.mul_sum, hs₁, hs₂, hab]
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp [hα₁, hα₂]
      · intro i
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp [hβ₁, hβ₂]
      · rw [Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [mul_smul]
    exact convexHull_min hsub hconv hρ
  · rintro ⟨r, p, α, β, hp, hsum, hα, hβ, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (s := productStates d)
      (t := Finset.univ) (w := p) (z := fun i => α i ⊗ₖ β i)
      (fun i _ => hp i) (by linarith) (fun i _ => ⟨α i, β i, hα i, hβ i, rfl⟩)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hcm

/-- Every separable state has positive partial transpose. -/
@[category API, AMS 15 81]
theorem isPPT_of_mem_separableStates {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ ∈ separableStates d) :
    IsPPT ρ := by
  have hconv : Convex ℝ { M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ | IsPPT M } := by
    intro A hA B hB a b ha hb _
    have hpt : partialTranspose (a • A + b • B) =
        a • partialTranspose A + b • partialTranspose B := by
      ext i j; simp [partialTranspose]
    show (partialTranspose (a • A + b • B)).PosSemidef
    rw [hpt]
    exact (hA.smul ha).add (hB.smul hb)
  have hsub : productStates d ⊆ { M | IsPPT M } := by
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    have hpt : partialTranspose (α ⊗ₖ β) = α ⊗ₖ βᵀ := by
      ext i j; simp [partialTranspose]
    show (partialTranspose (α ⊗ₖ β)).PosSemidef
    rw [hpt]
    exact hα.1.kronecker hβ.1.transpose
  exact convexHull_min hsub hconv hρ

/-- The trace norm is nonnegative. -/
@[category API, AMS 15 47]
theorem traceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.trace_nonneg).1

/-- The trace norm of the zero matrix is `0`. -/
@[category test, AMS 15 47]
theorem traceNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [traceNorm]

/-- The trace distance is nonnegative. -/
@[category API, AMS 15 81]
theorem traceDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    0 ≤ traceDist ρ σ :=
  mul_nonneg (by norm_num) (traceNorm_nonneg (ρ - σ))

/-- The trace distance from a state to itself is `0`. -/
@[category test, AMS 15 81]
theorem traceDist_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    traceDist ρ ρ = 0 := by
  simp [traceDist, traceNorm_zero]

/-- Any separable state has trace distance `0` to $\operatorname{Sep}(d, d)$. -/
@[category API, AMS 52 81]
theorem traceDistToSep_eq_zero_of_mem {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ ∈ separableStates d) :
    traceDistToSep ρ = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, traceDist_self ρ⟩
    rintro _ ⟨σ, -, rfl⟩
    exact traceDist_nonneg ρ σ
  · refine le_csInf ⟨0, ρ, hρ, traceDist_self ρ⟩ ?_
    rintro _ ⟨σ, -, rfl⟩
    exact traceDist_nonneg ρ σ

/-- The Frobenius norm is nonnegative. -/
@[category API, AMS 15]
theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    0 ≤ frobeniusNorm X :=
  Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix is `0`. -/
@[category test, AMS 15]
theorem frobeniusNorm_zero {ι : Type*} [Fintype ι] :
    frobeniusNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [frobeniusNorm]

/-- Any separable state has Frobenius distance `0` to $\operatorname{Sep}(d, d)$. -/
@[category API, AMS 52 81]
theorem frobeniusDistToSep_eq_zero_of_mem {d : ℕ}
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ ∈ separableStates d) :
    frobeniusDistToSep ρ = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, by simp [frobeniusNorm_zero]⟩
    rintro _ ⟨σ, -, rfl⟩
    exact frobeniusNorm_nonneg _
  · refine le_csInf ⟨0, ρ, hρ, by simp [frobeniusNorm_zero]⟩ ?_
    rintro _ ⟨σ, -, rfl⟩
    exact frobeniusNorm_nonneg _

/-- The two-qubit maximally entangled Bell state $|\Phi^+\rangle\langle\Phi^+|$, where
$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$. -/
noncomputable def bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let v : Fin 2 × Fin 2 → ℂ := fun i => if i.1 = i.2 then 1 else 0
  (2 : ℂ)⁻¹ • vecMulVec v (star v)

/-- The Bell state is a valid two-qubit density matrix. -/
@[category test, AMS 15 81]
theorem isDensityMatrix_bellState : bellState.IsDensityMatrix := by
  constructor
  · exact (posSemidef_vecMulVec_self_star _).smul
      (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (2 : ℂ)⁻¹)
  · norm_num [bellState, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.vecMulVec]

/-- The Bell state is entangled (not in $\operatorname{Sep}(2, 2)$), detected by the negative
partial transpose on $|01\rangle - |10\rangle$. -/
@[category test, AMS 15 81]
theorem bellState_notMem_separableStates : bellState ∉ separableStates 2 := by
  intro hsep
  have hppt := isPPT_of_mem_separableStates hsep
  let v : Fin 2 × Fin 2 → ℂ := fun i =>
    if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0
  have hv := hppt.re_dotProduct_nonneg v
  norm_num [bellState, partialTranspose, dotProduct, mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.vecMulVec, v] at hv

/-- A $1 \times 1$ identity `SepMatrix` is a valid separable state. -/
@[category test, AMS 15 81]
theorem trivial_sepMatrix_valid_and_separable :
    let x : SepMatrix := ⟨1, [(1, 0)]⟩
    x.IsValidState ∧ x.toMatrix ∈ separableStates 1 := by
  dsimp only
  have hmat : (⟨1, [(1, 0)]⟩ : SepMatrix).toMatrix =
      Matrix.single (0 : Fin 1) 0 (1 : ℂ) ⊗ₖ Matrix.single (0 : Fin 1) 0 (1 : ℂ) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1; fin_cases i2; fin_cases j1; fin_cases j2
    simp [SepMatrix.toMatrix, RatComplex.toComplex]
  have h0 : (Matrix.single (0 : Fin 1) 0 (1 : ℂ)).IsDensityMatrix :=
    Matrix.isDensityMatrix_single_diag_one 0
  have hsep : (⟨1, [(1, 0)]⟩ : SepMatrix).toMatrix ∈ separableStates 1 := by
    rw [hmat]
    exact kronecker_mem_separableStates h0 h0
  exact ⟨⟨by decide, by decide, isDensityMatrix_of_mem_separableStates hsep⟩, hsep⟩

/-- Every polynomial-time computable function is computable in quasipolynomial time. -/
@[category API, AMS 68]
theorem IsPolyTime.toIsQuasiPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsQuasiPolyTime f := by
  obtain ⟨M⟩ := hf
  let S := ∑ i ∈ M.time.support, M.time.coeff i
  let c := max S M.time.natDegree
  refine ⟨M.toTM2ComputableInTime, c, 0, fun n => ?_⟩
  simp only [pow_zero, mul_one]
  change M.time.eval n ≤ c * (n + 2) ^ c
  rw [Polynomial.eval_eq_sum]
  calc
    ∑ i ∈ M.time.support, M.time.coeff i * n ^ i
      ≤ ∑ i ∈ M.time.support, M.time.coeff i * (n + 2) ^ M.time.natDegree := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        calc
          n ^ i ≤ (n + 2) ^ i := Nat.pow_le_pow_left (Nat.le_add_right n 2) i
          _ ≤ (n + 2) ^ M.time.natDegree :=
            Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp i hi)
    _ = S * (n + 2) ^ M.time.natDegree := by rw [← Finset.sum_mul]
    _ ≤ c * (n + 2) ^ c :=
      Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-! ### Weak membership promise problems for $\operatorname{Sep}(d, d)$ -/

/-- The constant-$\varepsilon$ weak membership promise problem for $\operatorname{Sep}(d, d)$ in
trace distance:
- YES: valid density matrices $\rho \in \operatorname{Sep}(d, d)$;
- NO: valid density matrices $\rho$ with $D(\rho, \operatorname{Sep}(d, d)) \ge \varepsilon$. -/
noncomputable def traceWeakSepProblem (ε : ℝ) (hε : 0 < ε) : PromiseProblem SepMatrix where
  yes := { x | x.IsValidState ∧ x.toMatrix ∈ separableStates x.dim }
  no := { x | x.IsValidState ∧ ε ≤ traceDistToSep x.toMatrix }
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    have h0 : traceDistToSep x.toMatrix = 0 := traceDistToSep_eq_zero_of_mem hyes.2
    linarith [hno.2]

/-- The inverse-polynomial weak membership promise problem for $\operatorname{Sep}(d, d)$ in trace
distance, with accuracy threshold $\varepsilon(d) = 1 / p(d)$ for a strictly positive polynomial
$p \in \mathbb{N}[X]$. -/
noncomputable def invPolyTraceWeakSepProblem (p : Polynomial ℕ) (hp : ∀ d, 0 < p.eval d) :
    PromiseProblem SepMatrix where
  yes := { x | x.IsValidState ∧ x.toMatrix ∈ separableStates x.dim }
  no := { x | x.IsValidState ∧ (1 : ℝ) / ((p.eval x.dim : ℕ) : ℝ) ≤ traceDistToSep x.toMatrix }
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    have h0 : traceDistToSep x.toMatrix = 0 := traceDistToSep_eq_zero_of_mem hyes.2
    have hpos : (0 : ℝ) < 1 / ((p.eval x.dim : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((p.eval x.dim : ℕ) : ℝ) := Nat.cast_pos.mpr (hp x.dim)
      positivity
    linarith [hno.2]

/-- The general $(d, \varepsilon)$ weak membership promise problem for $\operatorname{Sep}(d, d)$
in trace distance, where both the density matrix and the rational accuracy $\varepsilon > 0$ are
given as input. -/
noncomputable def generalTraceWeakSepProblem : PromiseProblem (SepMatrix × ℚ) where
  yes := { p | p.1.IsValidState ∧ 0 < p.2 ∧ p.1.toMatrix ∈ separableStates p.1.dim }
  no := { p | p.1.IsValidState ∧ 0 < p.2 ∧ (p.2 : ℝ) ≤ traceDistToSep p.1.toMatrix }
  disjoint := Set.disjoint_left.mpr fun p hyes hno => by
    have h0 : traceDistToSep p.1.toMatrix = 0 := traceDistToSep_eq_zero_of_mem hyes.2.2
    have hpos : (0 : ℝ) < (p.2 : ℝ) := Rat.cast_pos.mpr hyes.2.1
    linarith [hno.2.2]

/-- The constant-$\varepsilon$ weak membership promise problem for $\operatorname{Sep}(d, d)$ in
Frobenius (Euclidean) norm. -/
noncomputable def frobeniusWeakSepProblem (ε : ℝ) (hε : 0 < ε) : PromiseProblem SepMatrix where
  yes := { x | x.IsValidState ∧ x.toMatrix ∈ separableStates x.dim }
  no := { x | x.IsValidState ∧ ε ≤ frobeniusDistToSep x.toMatrix }
  disjoint := Set.disjoint_left.mpr fun x hyes hno => by
    have h0 : frobeniusDistToSep x.toMatrix = 0 := frobeniusDistToSep_eq_zero_of_mem hyes.2
    linarith [hno.2]

/-- Monotonicity in $\varepsilon$: any solver for the $\varepsilon_1$-weak membership problem also
solves the $\varepsilon_2$-weak membership problem whenever $\varepsilon_1 \le \varepsilon_2$. -/
@[category API, AMS 68 81]
theorem traceWeakSepProblem_mono {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (hle : ε₁ ≤ ε₂)
    {f : SepMatrix → Bool} (hf : (traceWeakSepProblem ε₁ h₁).Solves f) :
    (traceWeakSepProblem ε₂ h₂).Solves f :=
  ⟨hf.1, fun x hx => hf.2 x ⟨hx.1, le_trans hle hx.2⟩⟩

/-- Monotonicity of Turing NP-hardness in $\varepsilon$: if the $\varepsilon_2$-weak membership
problem is Turing NP-hard and $\varepsilon_1 \le \varepsilon_2$, then so is the
$\varepsilon_1$-weak membership problem. -/
@[category API, AMS 68 81]
theorem traceWeakSepProblem_isTuringNPHard_mono {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂)
    (hle : ε₁ ≤ ε₂) (h : (traceWeakSepProblem ε₂ h₂).IsTuringNPHard) :
    (traceWeakSepProblem ε₁ h₁).IsTuringNPHard := by
  intro L hL
  obtain ⟨M, hM, hrun⟩ := h L hL
  exact ⟨M, hM, fun O hO => hrun O (traceWeakSepProblem_mono h₁ h₂ hle hO)⟩

/-- Sanity test: a 1-query oracle machine querying `r x` and returning the oracle's answer
evaluates to `O (r x)` (capturing Karp reductions as a special case). -/
@[category test, AMS 68]
theorem oracleMachine_single_query {α : Type} (r : List Bool → α) (O : α → Bool)
    (x : List Bool) :
    (PolyTimeOracleMachine.mk 1 fun p =>
      match p.2 with
      | [] => .query (r p.1)
      | b :: _ => .halt b).eval O x = O (r x) := by
  simp [PolyTimeOracleMachine.eval, PolyTimeOracleMachine.runAux]

/-- Sanity test: a 2-query adaptive oracle machine whose second query depends on the first
oracle answer evaluates to `if O (q₁ x) then O (q₂ x) else false`. -/
@[category test, AMS 68]
theorem oracleMachine_adaptive_two_queries {α : Type} (q₁ q₂ : List Bool → α) (O : α → Bool)
    (x : List Bool) :
    (PolyTimeOracleMachine.mk 2 fun p =>
      match p.2 with
      | [] => .query (q₁ p.1)
      | [true] => .query (q₂ p.1)
      | [false] => .halt false
      | _ :: b :: _ => .halt b).eval O x =
      if O (q₁ x) then O (q₂ x) else false := by
  cases h : O (q₁ x) <;> simp [PolyTimeOracleMachine.eval, PolyTimeOracleMachine.runAux, h]

/-- Sanity test: the trivial $1 \times 1$ state with $\varepsilon = 1/2$ is a YES instance of
`generalTraceWeakSepProblem`. -/
@[category test, AMS 15 81]
theorem trivial_sepMatrix_mem_generalTraceWeakSepProblem_yes :
    ((⟨1, [(1, 0)]⟩ : SepMatrix), (1 / 2 : ℚ)) ∈ generalTraceWeakSepProblem.yes :=
  ⟨trivial_sepMatrix_valid_and_separable.1, by norm_num, trivial_sepMatrix_valid_and_separable.2⟩

/-! ### Open Quantum Problem 44 and benchmark partial results -/

/--
**Open Quantum Problem 44 (polynomial-time decidability, constant accuracy).**
For every constant $\varepsilon > 0$, can the $\varepsilon$-weak membership problem for
$\operatorname{Sep}(d, d)$ in trace distance be solved in deterministic polynomial time?
-/
@[category research open, question, AMS 52 68 81 94]
theorem separability_poly_time :
    ∀ (ε : ℝ) (hε : 0 < ε),
      ∃ f : SepMatrix → Bool, IsPolyTime f ∧ (traceWeakSepProblem ε hε).Solves f := by
  sorry

/--
**Open Quantum Problem 44 (quasipolynomial-time decidability, constant accuracy).**
For every constant $\varepsilon > 0$, can the $\varepsilon$-weak membership problem for
$\operatorname{Sep}(d, d)$ in trace distance be solved in deterministic quasipolynomial time?
As highlighted on the Open Quantum Problems page, a quasipolynomial-time algorithm for constant
$\varepsilon$ would imply $\mathrm{QMA}(2) \subseteq \mathrm{EXP}$.
-/
@[category research open, question, AMS 52 68 81 94]
theorem separability_quasipoly_time :
    ∀ (ε : ℝ) (hε : 0 < ε),
      ∃ f : SepMatrix → Bool, IsQuasiPolyTime f ∧ (traceWeakSepProblem ε hε).Solves f := by
  sorry

/--
**Open Quantum Problem 44 (NP-hardness for constant accuracy).**
Does there exist a constant $\varepsilon > 0$ for which the $\varepsilon$-weak membership problem
for $\operatorname{Sep}(d, d)$ in trace distance is NP-hard under polynomial-time Turing (Cook)
reductions?
-/
@[category research open, question, AMS 52 68 81 94]
theorem separability_np_hard_const :
    ∃ (ε : ℝ) (hε : 0 < ε), (traceWeakSepProblem ε hε).IsTuringNPHard := by
  sorry

/--
**NP-hardness of general weak separability (Gurvits [Gu03], Gharibian [Gh10]).**
When the accuracy parameter $\varepsilon > 0$ is given as part of the input, the $\varepsilon$-weak
membership problem for $\operatorname{Sep}(d, d)$ in trace distance is NP-hard under
polynomial-time Turing (Cook) reductions. (Many-one / Karp NP-hardness remains open [Io07, Gh10].)
-/
@[category research solved, AMS 52 68 81 94]
theorem separability_poly_time.variants.general_np_hard :
    generalTraceWeakSepProblem.IsTuringNPHard := by
  sorry

/--
**Strong NP-hardness of weak separability (Gurvits [Gu03], Gharibian [Gh10]).**
There exists a strictly positive polynomial $p \in \mathbb{N}[X]$ such that the
$1 / p(d)$-weak membership problem for $\operatorname{Sep}(d, d)$ in trace distance is NP-hard
under polynomial-time Turing (Cook) reductions (established in [Gh10] via Liu's reduction
`WOPT ≤_T WMEM`).
-/
@[category research solved, AMS 52 68 81 94]
theorem separability_poly_time.variants.strong_np_hard :
    ∃ (p : Polynomial ℕ) (hp : ∀ d, 0 < p.eval d),
      (invPolyTraceWeakSepProblem p hp).IsTuringNPHard := by
  sorry

/--
**Quasipolynomial-time algorithm in Frobenius norm (Brandão–Christandl–Yard [BCY11]).**
For every constant $\varepsilon > 0$, the $\varepsilon$-weak membership problem for
$\operatorname{Sep}(d, d)$ with respect to the Frobenius (Euclidean) norm can be solved in
quasipolynomial time.
-/
@[category research solved, AMS 52 68 81 94]
theorem separability_quasipoly_time.variants.frobenius_norm :
    ∀ (ε : ℝ) (hε : 0 < ε),
      ∃ f : SepMatrix → Bool, IsQuasiPolyTime f ∧ (frobeniusWeakSepProblem ε hε).Solves f := by
  sorry

end OpenQuantumProblem44
