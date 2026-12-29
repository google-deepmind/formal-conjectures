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
# Open Quantum Problem 43: Are all extensibly causal processes purifiable?

**Problem:** In the process-matrix formalism [OCB12, ABCFGB15], a bipartite process is represented
by a positive semidefinite operator $W$ on $A_I \otimes A_O \otimes B_I \otimes B_O$ that yields
normalized probabilities $\operatorname{Tr}[W (M \otimes N)] = 1$ for all local completely positive
trace-preserving (CPTP) channels $M, N$. A bipartite probability distribution $p(a, b \mid x, y)$
is *causal* if it is a convex combination
$p = \lambda\, p^{A \prec B} + (1 - \lambda)\, p^{B \prec A}$ of a distribution that is
no-signaling from Bob to Alice and one that is no-signaling from Alice to Bob. A process $W$ is
*causal* if every pair of local quantum instruments produces a causal distribution, and
*extensibly causal* [OG16] if $W \otimes \sigma$ remains causal for every finite-dimensional
ancillary joint quantum state $\sigma$ supplied to the parties' input spaces.

Extending a process with a global past space $P$ and a global future space $F$, a process
$S$ on $P \otimes A_I \otimes A_O \otimes B_I \otimes B_O \otimes F$ is *pure* [AFNB17] if it maps
local channels to channels and maps arbitrary local unitary channels (allowing arbitrary finite
local auxiliary systems) to unitary channels from $P$ to $F$. A process $W$ is *purifiable* if it
can be recovered from some pure process $S$ by feeding $|0\rangle\langle 0|$ into the global past
$P$ and tracing out the global future $F$. (By `isPurifiable_iff_transpose`, using $S$ or
$S^\intercal$ as written on the problem page defines the same class of purifiable processes.)

Open Quantum Problem 43, posed by M. Araújo and Č. Brukner, asks whether every extensibly causal
process is purifiable.

**Answer: no.** In October 2026, D. Turturean and N. Bao (Physical Superintelligence) resolved the
problem in the negative already in the bipartite four-qubit setting, constructing the explicit
full-rank process matrix
$$W_q = \frac{1}{80}\bigl(20\,\mathbb{I}\mathbb{I}\mathbb{I}\mathbb{I}
  + 10\,Z\mathbb{I}\mathbb{I}\mathbb{I}
  + 10\,\mathbb{I}\mathbb{I}Z\mathbb{I}
  + 5\,Z\mathbb{I}Z\mathbb{I}
  + 4\,\mathbb{I}ZZ\mathbb{I}
  + 4\,Z\mathbb{I}XZ\bigr)$$
on $A_I \otimes A_O \otimes B_I \otimes B_O$, which is extensibly causal and causally nonseparable
(hence not purifiable, since every purifiable bipartite process is causally separable
[YQSM21, BLO21]). They further established the bipartite dimension dichotomy: for positive finite
port dimensions $(d_{A_I}, d_{A_O}, d_{B_I}, d_{B_O})$, every extensibly causal process is
purifiable if and only if $\min(d_{A_I}, d_{A_O}, d_{B_I}, d_{B_O}) = 1$.

Note that in the converse direction, every purifiable bipartite process is causally separable
[YQSM21, BLO21] and hence extensibly causal, whereas for three or more parties Araújo, Feix,
Navascués and Brukner [AFNB17] showed that there exist pure (hence purifiable) tripartite
processes—arising from the Baumeler–Feix–Wolf / Lugano classical process—that violate causal
inequalities and are therefore not even causal.

*References:*
- Open Quantum Problems, Problem 43:
  [Are all extensibly causal processes purifiable?](https://oqp.iqoqi.oeaw.ac.at/are-all-extensibly-causal-processes-purifiable)
- Formal Conjectures issue #3460:
  [Issue #3460](https://github.com/google-deepmind/formal-conjectures/issues/3460)
- [OCB12] O. Oreshkov, F. Costa and Č. Brukner, *Quantum correlations with no causal order*,
  Nat. Commun. 3, 1092 (2012), [arXiv:1105.4464](https://arxiv.org/abs/1105.4464).
- [ABCFGB15] M. Araújo, C. Branciard, F. Costa, A. Feix, C. Giarmatzi and Č. Brukner,
  *Witnessing causal nonseparability*, New J. Phys. 17, 102001 (2015),
  [arXiv:1506.03776](https://arxiv.org/abs/1506.03776).
- [OG16] O. Oreshkov and C. Giarmatzi, *Causal and causally separable processes*,
  New J. Phys. 18, 093020 (2016), [arXiv:1506.05449](https://arxiv.org/abs/1506.05449).
- [AFNB17] M. Araújo, A. Feix, M. Navascués and Č. Brukner,
  *A purification postulate for quantum mechanics with indefinite causal order*,
  Quantum 1, 10 (2017), [arXiv:1611.08535](https://arxiv.org/abs/1611.08535).
- [BLO21] J. Barrett, R. Lorenz and O. Oreshkov, *Cyclic quantum causal models*,
  [arXiv:2002.12157](https://arxiv.org/abs/2002.12157) (2021).
- [YQSM21] W. Yokojima, M. T. Quintino, A. Soeda and M. Murao,
  *Consequences of preserving reversibility in quantum superchannels*,
  Quantum 5, 441 (2021), [arXiv:2003.05682](https://arxiv.org/abs/2003.05682).
- [TB26] D. Turturean and N. Bao (Physical Superintelligence),
  *An extensibly causal quantum process with no purification* (2026),
  [paper and Lean 4 formalization](https://github.com/physical-superintelligence/oqp-batch-2026/tree/main/oqp43-extensible-causality).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem43

noncomputable section

/-! ### Operators, channels, and instruments -/

/-- A linear operator on a finite-dimensional Hilbert space indexed by `ι`. -/
abbrev Operator (ι : Type*) := Matrix ι ι ℂ

/-- A bipartite process operator on $(A_I \otimes A_O) \otimes (B_I \otimes B_O)$. -/
abbrev ProcessOperator (AI AO BI BO : Type*) := Operator ((AI × AO) × (BI × BO))

/-- A density matrix is a positive semidefinite complex matrix with trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Operator ι) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the second tensor factor:
$(\operatorname{Tr}_O X)_{i,j} = \sum_{o \in O} X_{(i,o),(j,o)}$. -/
def partialTraceRight {I O : Type*} [Fintype O] (X : Operator (I × O)) : Operator I :=
  fun i j ↦ ∑ o : O, X (i, o) (j, o)

/-- Choi matrix of a completely positive trace-preserving (CPTP) channel from $I$ to $O$:
positive semidefinite with $\operatorname{Tr}_O J = \mathbb{I}_I$. Because transposition preserves
both conditions (`isChannelChoi_transpose`), the same predicate characterizes the transposed
Choi–Jamiołkowski representations used in the process-matrix Born rule. -/
def IsChannelChoi {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    (J : Operator (I × O)) : Prop :=
  J.PosSemidef ∧ partialTraceRight J = 1

/-- Choi matrix of a unitary channel $\rho \mapsto U \rho U^\dagger$:
$J_{(i,o),(j,o')} = U_{o,i} \overline{U_{o',j}}$ for a unitary matrix $U : \mathbb{C}^I \to
\mathbb{C}^O$ ($U^\dagger U = \mathbb{I}_I$ and $U U^\dagger = \mathbb{I}_O$). -/
def IsUnitaryChoi {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (J : Operator (I × O)) : Prop :=
  ∃ U : Matrix O I ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    ∀ i o j o', J (i, o) (j, o') = U o i * star (U o' j)

/-- A quantum instrument from $I$ to $O$ with setting alphabet $X$ and outcome alphabet $A$:
each element $M_{a|x}$ is a positive semidefinite operator on $I \otimes O$ (the transposed
Choi matrix of a CP map $\mathcal{M}_{a|x}$) such that $\sum_a M_{a|x}$ is trace-preserving. -/
structure Instrument (I O X A : Type*) [Fintype I] [Fintype O] [Fintype A] [DecidableEq I] where
  /-- The Choi representation $M_{a|x}$ for setting $x$ and outcome $a$. -/
  elem : X → A → Operator (I × O)
  /-- Complete positivity of every instrument element. -/
  posSemidef : ∀ x a, (elem x a).PosSemidef
  /-- Trace preservation of the sum over outcomes for every setting. -/
  normalized : ∀ x, partialTraceRight (∑ a, elem x a) = 1

/-- The partial trace of a Kronecker product $X \otimes Y$ over the second factor is
$(\operatorname{Tr} Y)\, X$. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker {I O : Type*} [Fintype O]
    (X : Operator I) (Y : Operator O) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]

/-- Partial trace commutes with transposition. -/
@[category API, AMS 15 81]
theorem partialTraceRight_transpose {I O : Type*} [Fintype O] (X : Operator (I × O)) :
    partialTraceRight Xᵀ = (partialTraceRight X)ᵀ := by
  ext i j
  rfl

/-- Transposition preserves the set of CPTP channel Choi matrices. -/
@[category API, AMS 15 81]
theorem isChannelChoi_transpose {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    {J : Operator (I × O)} : IsChannelChoi Jᵀ ↔ IsChannelChoi J := by
  constructor <;> rintro ⟨hpos, htr⟩
  · refine ⟨by simpa using hpos.transpose, ?_⟩
    have h := congrArg Matrix.transpose htr
    simpa [partialTraceRight_transpose] using h
  · refine ⟨hpos.transpose, ?_⟩
    rw [partialTraceRight_transpose, htr, Matrix.transpose_one]

/-- Every unitary channel Choi matrix is a CPTP channel Choi matrix. -/
@[category API, AMS 15 81]
theorem IsUnitaryChoi.isChannelChoi {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {J : Operator (I × O)} (h : IsUnitaryChoi J) :
    IsChannelChoi J := by
  obtain ⟨U, hU1, -, hJ⟩ := h
  constructor
  · let v : I × O → ℂ := fun p ↦ U p.2 p.1
    have hJv : J = Matrix.vecMulVec v (star v) := by
      ext ⟨i, o⟩ ⟨j, o'⟩
      simpa [v, Matrix.vecMulVec] using hJ i o j o'
    rw [hJv]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · ext i j
    have hji := congrFun (congrFun hU1 j) i
    simp only [partialTraceRight, hJ, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hji
    simpa [mul_comm, eq_comm] using hji

/-- Transposition preserves the set of unitary channel Choi matrices (replacing $U$ with its
entrywise complex conjugate $\overline{U}$). -/
@[category API, AMS 15 81]
theorem isUnitaryChoi_transpose {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {J : Operator (I × O)} :
    IsUnitaryChoi Jᵀ ↔ IsUnitaryChoi J := by
  suffices h : ∀ K : Operator (I × O), IsUnitaryChoi K → IsUnitaryChoi Kᵀ from
    ⟨fun hJ ↦ by simpa using h Jᵀ hJ, h J⟩
  rintro K ⟨U, hU1, hU2, hK⟩
  refine ⟨U.map star, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrArg star (congrFun (congrFun hU1 i) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply] at hij ⊢
    simpa [map_sum, star_mul, mul_comm, eq_comm, apply_ite] using hij
  · ext o o'
    have hoo := congrArg star (congrFun (congrFun hU2 o) o')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply] at hoo ⊢
    simpa [map_sum, star_mul, mul_comm, eq_comm, apply_ite] using hoo
  · intro i o j o'
    simp [Matrix.transpose_apply, hK, mul_comm]

/-- For every setting $x$, the sum of the elements of an instrument is a CPTP channel Choi
matrix. -/
@[category API, AMS 15 81]
theorem Instrument.sum_isChannelChoi {I O X A : Type*} [Fintype I] [Fintype O] [Fintype A]
    [DecidableEq I] (M : Instrument I O X A) (x : X) :
    IsChannelChoi (∑ a, M.elem x a) :=
  ⟨Matrix.posSemidef_sum _ fun a _ ↦ M.posSemidef x a, M.normalized x⟩

/-- The trace of a product of two positive semidefinite matrices has nonnegative real part. -/
@[category API, AMS 15 81]
theorem trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hK, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same K).trace_nonneg).1

@[category API, AMS 15 81]
theorem sum_kronecker_left {ι κ α : Type*} (s : Finset α)
    (f : α → Operator ι) (B : Operator κ) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, (f a ⊗ₖ B) := by
  ext i j
  simp [Matrix.sum_apply, Finset.sum_mul]

@[category API, AMS 15 81]
theorem kronecker_sum_right {ι κ α : Type*} (s : Finset α)
    (A : Operator ι) (f : α → Operator κ) :
    A ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, (A ⊗ₖ f a) := by
  ext i j
  simp [Matrix.sum_apply, Finset.mul_sum]

/-! ### Bipartite process matrices, causal order, and causal separability -/

section ProcessMatrices

variable {AI AO BI BO : Type*} [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO]
  [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]

/-- A bipartite *process matrix* is a positive semidefinite operator $W$ on
$(A_I \otimes A_O) \otimes (B_I \otimes B_O)$ that gives total probability
$\operatorname{Tr}[W (M \otimes N)] = 1$ for every pair of local CPTP channels $M, N$. -/
def IsProcessMatrix (W : ProcessOperator AI AO BI BO) : Prop :=
  W.PosSemidef ∧
    ∀ (M : Operator (AI × AO)) (N : Operator (BI × BO)),
      IsChannelChoi M → IsChannelChoi N → (W * (M ⊗ₖ N)).trace = 1

/-- A bipartite process matrix is *causally ordered with Alice before Bob* ($A \prec B$) if
$W \succeq 0$ has the quantum 2-comb structure $W = W'^{A_I A_O B_I} \otimes \mathbb{I}^{B_O}$
with $\operatorname{Tr}_{B_I}(W') = \rho^{A_I} \otimes \mathbb{I}^{A_O}$ for a density matrix
$\rho$ on $A_I$. -/
def IsOrderedAB (W : ProcessOperator AI AO BI BO) : Prop :=
  W.PosSemidef ∧
    ∃ (W' : Operator ((AI × AO) × BI)) (ρ : Operator AI),
      IsDensityMatrix ρ ∧
      (∀ x y, W x y = W' (x.1, x.2.1) (y.1, y.2.1) * (if x.2.2 = y.2.2 then 1 else 0)) ∧
      (∀ a a', partialTraceRight W' a a' = ρ a.1 a'.1 * (if a.2 = a'.2 then 1 else 0))

/-- A bipartite process matrix is *causally ordered with Bob before Alice* ($B \prec A$) if
$W \succeq 0$ has the quantum 2-comb structure $W = W'^{A_I B_I B_O} \otimes \mathbb{I}^{A_O}$
with $\operatorname{Tr}_{A_I}(W') = \sigma^{B_I} \otimes \mathbb{I}^{B_O}$ for a density matrix
$\sigma$ on $B_I$. -/
def IsOrderedBA (W : ProcessOperator AI AO BI BO) : Prop :=
  W.PosSemidef ∧
    ∃ (W' : Operator (AI × (BI × BO))) (σ : Operator BI),
      IsDensityMatrix σ ∧
      (∀ x y, W x y = W' (x.1.1, x.2) (y.1.1, y.2) * (if x.1.2 = y.1.2 then 1 else 0)) ∧
      (∀ b b', (∑ aI : AI, W' (aI, b) (aI, b')) = σ b.1 b'.1 * (if b.2 = b'.2 then 1 else 0))

/-- A bipartite process matrix is *causally separable* if it is a convex combination
$\lambda\, W^{A \prec B} + (1 - \lambda)\, W^{B \prec A}$ of a process ordered $A \prec B$ and
one ordered $B \prec A$. -/
def IsCausallySeparable (W : ProcessOperator AI AO BI BO) : Prop :=
  ∃ (lam : ℝ) (WAB WBA : ProcessOperator AI AO BI BO),
    0 ≤ lam ∧ lam ≤ 1 ∧ IsOrderedAB WAB ∧ IsOrderedBA WBA ∧
    W = (lam : ℂ) • WAB + ((1 - lam : ℝ) : ℂ) • WBA

omit [DecidableEq AI] [DecidableEq AO] in
@[category API, AMS 15 81]
theorem trace_orderedAB_contract {W : ProcessOperator AI AO BI BO}
    {W' : Operator ((AI × AO) × BI)}
    (hW' : ∀ x y, W x y = W' (x.1, x.2.1) (y.1, y.2.1) * (if x.2.2 = y.2.2 then 1 else 0))
    (M : Operator (AI × AO)) {N : Operator (BI × BO)} (hN : partialTraceRight N = 1) :
    (W * (M ⊗ₖ N)).trace =
      ∑ a : AI × AO, ∑ a' : AI × AO, partialTraceRight W' a a' * M a' a := by
  have hNtr : ∀ b b' : BI, ∑ t : BO, N (b', t) (b, t) = if b' = b then 1 else 0 := fun b b' ↦ by
    simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hN b') b
  calc
    (W * (M ⊗ₖ N)).trace
      = ∑ a : AI × AO, ∑ bI : BI, ∑ t : BO, ∑ a' : AI × AO, ∑ bI' : BI,
          W' (a, bI) (a', bI') * M a' a * N (bI', t) (bI, t) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
            kronecker_apply, hW', mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
    _ = ∑ a : AI × AO, ∑ bI : BI, ∑ a' : AI × AO, ∑ bI' : BI,
          W' (a, bI) (a', bI') * M a' a * ∑ t : BO, N (bI', t) (bI, t) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun bI _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bI' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ a : AI × AO, ∑ bI : BI, ∑ a' : AI × AO, W' (a, bI) (a', bI) * M a' a := by
          simp [hNtr]
    _ = ∑ a : AI × AO, ∑ a' : AI × AO, partialTraceRight W' a a' * M a' a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          simp [partialTraceRight, Finset.sum_mul]

omit [DecidableEq BI] [DecidableEq BO] in
@[category API, AMS 15 81]
theorem trace_orderedBA_contract {W : ProcessOperator AI AO BI BO}
    {W' : Operator (AI × (BI × BO))}
    (hW' : ∀ x y, W x y = W' (x.1.1, x.2) (y.1.1, y.2) * (if x.1.2 = y.1.2 then 1 else 0))
    {M : Operator (AI × AO)} (hM : partialTraceRight M = 1) (N : Operator (BI × BO)) :
    (W * (M ⊗ₖ N)).trace =
      ∑ b : BI × BO, ∑ b' : BI × BO, (∑ aI : AI, W' (aI, b) (aI, b')) * N b' b := by
  have hMtr : ∀ a a' : AI, ∑ o : AO, M (a', o) (a, o) = if a' = a then 1 else 0 := fun a a' ↦ by
    simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hM a') a
  calc
    (W * (M ⊗ₖ N)).trace
      = ∑ aI : AI, ∑ aO : AO, ∑ b : BI × BO, ∑ aI' : AI, ∑ b' : BI × BO,
          W' (aI, b) (aI', b') * N b' b * M (aI', aO) (aI, aO) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
            kronecker_apply, hW', mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun aI _ ↦ Finset.sum_congr rfl fun aO _ ↦
            Finset.sum_congr rfl fun bI _ ↦ Finset.sum_congr rfl fun bO _ ↦
              Finset.sum_congr rfl fun aI' _ ↦ Finset.sum_congr rfl fun bI' _ ↦
                Finset.sum_congr rfl fun bO' _ ↦ by ring
    _ = ∑ aI : AI, ∑ b : BI × BO, ∑ aI' : AI, ∑ b' : BI × BO,
          W' (aI, b) (aI', b') * N b' b * ∑ aO : AO, M (aI', aO) (aI, aO) := by
          refine Finset.sum_congr rfl fun aI _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aI' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ aI : AI, ∑ b : BI × BO, ∑ b' : BI × BO, W' (aI, b) (aI, b') * N b' b := by
          simp [hMtr]
    _ = ∑ b : BI × BO, ∑ b' : BI × BO, (∑ aI : AI, W' (aI, b) (aI, b')) * N b' b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          rw [Finset.sum_mul]

/-- Every process ordered $A \prec B$ is a valid process matrix. -/
@[category API, AMS 15 81]
theorem IsOrderedAB.isProcessMatrix {W : ProcessOperator AI AO BI BO} (hW : IsOrderedAB W) :
    IsProcessMatrix W := by
  obtain ⟨hpos, W', ρ, hρ, hW', htrW'⟩ := hW
  refine ⟨hpos, fun M N hM hN ↦ ?_⟩
  have hMtr : ∀ a a' : AI, ∑ o : AO, M (a', o) (a, o) = if a' = a then 1 else 0 := fun a a' ↦ by
    simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hM.2 a') a
  rw [trace_orderedAB_contract hW' M hN.2]
  calc
    ∑ a : AI × AO, ∑ a' : AI × AO, partialTraceRight W' a a' * M a' a
      = ∑ aI : AI, ∑ aO : AO, ∑ aI' : AI, ρ aI aI' * M (aI', aO) (aI, aO) := by
          simp only [Fintype.sum_prod_type, htrW', mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ aI : AI, ∑ aI' : AI, ρ aI aI' * ∑ aO : AO, M (aI', aO) (aI, aO) := by
          refine Finset.sum_congr rfl fun aI _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun aI' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ρ.trace := by
          simp [hMtr, Matrix.trace, Matrix.diag]
    _ = 1 := hρ.2

/-- Every process ordered $B \prec A$ is a valid process matrix. -/
@[category API, AMS 15 81]
theorem IsOrderedBA.isProcessMatrix {W : ProcessOperator AI AO BI BO} (hW : IsOrderedBA W) :
    IsProcessMatrix W := by
  obtain ⟨hpos, W', σ, hσ, hW', htrW'⟩ := hW
  refine ⟨hpos, fun M N hM hN ↦ ?_⟩
  have hNtr : ∀ b b' : BI, ∑ t : BO, N (b', t) (b, t) = if b' = b then 1 else 0 := fun b b' ↦ by
    simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hN.2 b') b
  rw [trace_orderedBA_contract hW' hM.2 N]
  calc
    ∑ b : BI × BO, ∑ b' : BI × BO, (∑ aI : AI, W' (aI, b) (aI, b')) * N b' b
      = ∑ bI : BI, ∑ bO : BO, ∑ bI' : BI, σ bI bI' * N (bI', bO) (bI, bO) := by
          simp only [Fintype.sum_prod_type, htrW', mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ bI : BI, ∑ bI' : BI, σ bI bI' * ∑ bO : BO, N (bI', bO) (bI, bO) := by
          refine Finset.sum_congr rfl fun bI _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bI' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = σ.trace := by
          simp [hNtr, Matrix.trace, Matrix.diag]
    _ = 1 := hσ.2

/-- Every causally separable process is a valid process matrix. -/
@[category API, AMS 15 81]
theorem IsCausallySeparable.isProcessMatrix {W : ProcessOperator AI AO BI BO}
    (h : IsCausallySeparable W) : IsProcessMatrix W := by
  obtain ⟨lam, WAB, WBA, h0, h1, hAB, hBA, rfl⟩ := h
  have h1' : (0 : ℝ) ≤ 1 - lam := sub_nonneg.mpr h1
  refine ⟨(hAB.1.smul (Complex.zero_le_real.mpr h0)).add
    (hBA.1.smul (Complex.zero_le_real.mpr h1')), fun M N hM hN ↦ ?_⟩
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_smul, hAB.isProcessMatrix.2 M N hM hN, hBA.isProcessMatrix.2 M N hM hN]
  simp

end ProcessMatrices

/-! ### Causal distributions and extensible causality -/

/-- A bipartite conditional probability table $p(a, b \mid x, y)$. -/
abbrev ProbTable (X Y A B : Type*) := X → Y → A → B → ℝ

/-- A table of real numbers is a valid conditional probability distribution if every entry is
nonnegative and the outcomes sum to $1$ for every pair of settings. -/
def IsConditionalProb {X Y A B : Type*} [Fintype A] [Fintype B] (p : ProbTable X Y A B) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-- No signaling from Bob to Alice ($A \prec B$): Alice's marginal does not depend on Bob's
setting $y$. -/
def NoSignalingBA {X Y A B : Type*} [Fintype B] (p : ProbTable X Y A B) : Prop :=
  ∀ x y y' a, ∑ b, p x y a b = ∑ b, p x y' a b

/-- No signaling from Alice to Bob ($B \prec A$): Bob's marginal does not depend on Alice's
setting $x$. -/
def NoSignalingAB {X Y A B : Type*} [Fintype A] (p : ProbTable X Y A B) : Prop :=
  ∀ x x' y b, ∑ a, p x y a b = ∑ a, p x' y a b

/-- A bipartite conditional probability distribution is *causal* (violates no causal inequality)
if it decomposes as $p = \lambda\, p^{A \prec B} + (1 - \lambda)\, p^{B \prec A}$ with
$\lambda \in [0, 1]$, $p^{A \prec B}$ no-signaling from Bob to Alice, and $p^{B \prec A}$
no-signaling from Alice to Bob. -/
def IsCausal {X Y A B : Type*} [Fintype A] [Fintype B] (p : ProbTable X Y A B) : Prop :=
  ∃ (lam : ℝ) (pAB pBA : ProbTable X Y A B),
    0 ≤ lam ∧ lam ≤ 1 ∧
    IsConditionalProb pAB ∧ IsConditionalProb pBA ∧
    NoSignalingBA pAB ∧ NoSignalingAB pBA ∧
    ∀ x y a b, p x y a b = lam * pAB x y a b + (1 - lam) * pBA x y a b

/-- The two-way signaling swap distribution $p(a, b \mid x, y) = \delta_{a, y} \delta_{b, x}$ on
bits is not causal (it violates the causal inequality $\sum_{x, y} p(y, x \mid x, y) \le 2$). -/
@[category test, AMS 15 81 94]
theorem not_isCausal_swap :
    ¬ IsCausal (fun (x y a b : Fin 2) ↦ if a = y ∧ b = x then (1 : ℝ) else 0) := by
  rintro ⟨lam, pAB, pBA, h0, h1, hpAB, hpBA, hNSAB, hNSBA, hp⟩
  have hAB_bound : ∀ x : Fin 2, pAB x 0 0 x + pAB x 1 1 x ≤ 1 := fun x ↦ by
    have hns := hNSAB x 1 0 1
    have hsum := hpAB.2 x 0
    simp only [Fin.sum_univ_two] at hns hsum
    have h1' : pAB x 0 0 x ≤ pAB x 0 0 0 + pAB x 0 0 1 := by
      fin_cases x <;> dsimp <;> linarith [hpAB.1 0 0 0 1, hpAB.1 1 0 0 0]
    have h2' : pAB x 1 1 x ≤ pAB x 1 1 0 + pAB x 1 1 1 := by
      fin_cases x <;> dsimp <;> linarith [hpAB.1 0 1 1 1, hpAB.1 1 1 1 0]
    linarith
  have hBA_bound : ∀ y : Fin 2, pBA 0 y y 0 + pBA 1 y y 1 ≤ 1 := fun y ↦ by
    have hns := hNSBA 1 0 y 1
    have hsum := hpBA.2 0 y
    simp only [Fin.sum_univ_two] at hns hsum
    have h1' : pBA 0 y y 0 ≤ pBA 0 y 0 0 + pBA 0 y 1 0 := by
      fin_cases y <;> dsimp <;> linarith [hpBA.1 0 0 1 0, hpBA.1 0 1 0 0]
    have h2' : pBA 1 y y 1 ≤ pBA 1 y 0 1 + pBA 1 y 1 1 := by
      fin_cases y <;> dsimp <;> linarith [hpBA.1 1 0 1 1, hpBA.1 1 1 0 1]
    linarith
  have h00 := hp 0 0 0 0
  have h01 := hp 0 1 1 0
  have h10 := hp 1 0 0 1
  have h11 := hp 1 1 1 1
  simp only [and_self, ↓reduceIte] at h00 h01 h10 h11
  nlinarith [hAB_bound 0, hAB_bound 1, hBA_bound 0, hBA_bound 1]

/-- Extend a bipartite process matrix $W$ by supplying an ancillary joint state $\sigma$ on
$R_A \otimes R_B$ to the input spaces of Alice and Bob. -/
def extendWithAncilla {AI AO BI BO RA RB : Type*}
    (W : ProcessOperator AI AO BI BO) (σ : Operator (RA × RB)) :
    ProcessOperator (AI × RA) AO (BI × RB) BO :=
  fun x y ↦
    W ((x.1.1.1, x.1.2), (x.2.1.1, x.2.2)) ((y.1.1.1, y.1.2), (y.2.1.1, y.2.2)) *
      σ (x.1.1.2, x.2.1.2) (y.1.1.2, y.2.1.2)

/-- The Born-rule probability distribution generated by a process matrix $W$ and local instruments
$M, N$: $p(a, b \mid x, y) = \operatorname{Re}\operatorname{Tr}[W (M_{a|x} \otimes N_{b|y})]$. -/
def bornProb {AI AO BI BO X Y A B : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [Fintype A] [Fintype B]
    [DecidableEq AI] [DecidableEq BI]
    (W : ProcessOperator AI AO BI BO) (M : Instrument AI AO X A) (N : Instrument BI BO Y B) :
    ProbTable X Y A B :=
  fun x y a b ↦ (W * (M.elem x a ⊗ₖ N.elem y b)).trace.re

/-- A bipartite process matrix is *causal* if every pair of finite local quantum instruments
yields a causal probability distribution. -/
def IsCausalProcess {AI AO BI BO : Type*} [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO]
    [DecidableEq AI] [DecidableEq BI] (W : ProcessOperator AI AO BI BO) : Prop :=
  IsProcessMatrix W ∧
    ∀ (xA xB aA aB : ℕ)
      (M : Instrument AI AO (Fin (xA + 1)) (Fin (aA + 1)))
      (N : Instrument BI BO (Fin (xB + 1)) (Fin (aB + 1))),
      IsCausal (bornProb W M N)

/-- A bipartite process matrix is *extensibly causal* [OG16] if $W \otimes \sigma$ remains causal
for every finite-dimensional ancillary joint density matrix $\sigma$ on $R_A \otimes R_B$. -/
def IsExtensiblyCausal {AI AO BI BO : Type*} [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO]
    [DecidableEq AI] [DecidableEq BI] (W : ProcessOperator AI AO BI BO) : Prop :=
  IsProcessMatrix W ∧
    ∀ (rA rB : ℕ) (σ : Operator (Fin (rA + 1) × Fin (rB + 1))), IsDensityMatrix σ →
      ∀ (xA xB aA aB : ℕ)
        (M : Instrument (AI × Fin (rA + 1)) AO (Fin (xA + 1)) (Fin (aA + 1)))
        (N : Instrument (BI × Fin (rB + 1)) BO (Fin (xB + 1)) (Fin (aB + 1))),
        IsCausal (bornProb (extendWithAncilla W σ) M N)

/-- Extending a positive semidefinite process operator by a positive semidefinite ancillary state
preserves positive semidefiniteness. -/
@[category API, AMS 15 81]
theorem extendWithAncilla_posSemidef {AI AO BI BO RA RB : Type*}
    {W : ProcessOperator AI AO BI BO} {σ : Operator (RA × RB)}
    (hW : W.PosSemidef) (hσ : σ.PosSemidef) :
    (extendWithAncilla W σ).PosSemidef := by
  let f : ((AI × RA) × AO) × ((BI × RB) × BO) →
      (((AI × AO) × (BI × BO)) × (RA × RB)) :=
    fun x ↦ (((x.1.1.1, x.1.2), (x.2.1.1, x.2.2)), (x.1.1.2, x.2.1.2))
  have h : extendWithAncilla W σ = (W ⊗ₖ σ).submatrix f f := rfl
  rw [h]
  exact (hW.kronecker hσ).submatrix f

/-- Every extensibly causal process is causal (specializing to a one-dimensional ancilla). -/
@[category API, AMS 15 81]
theorem IsExtensiblyCausal.isCausalProcess {AI AO BI BO : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [DecidableEq AI] [DecidableEq BI]
    {W : ProcessOperator AI AO BI BO} (hW : IsExtensiblyCausal W) : IsCausalProcess W := by
  refine ⟨hW.1, fun xA xB aA aB M N ↦ ?_⟩
  let σ : Operator (Fin 1 × Fin 1) := 1
  have hσ : IsDensityMatrix σ :=
    ⟨Matrix.PosSemidef.one, by simp [σ, Matrix.trace, Matrix.diag]⟩
  let M' : Instrument (AI × Fin 1) AO (Fin (xA + 1)) (Fin (aA + 1)) :=
    { elem := fun x a ↦
        (M.elem x a).submatrix (fun p : (AI × Fin 1) × AO ↦ (p.1.1, p.2))
          (fun p : (AI × Fin 1) × AO ↦ (p.1.1, p.2))
      posSemidef := fun x a ↦
        (M.posSemidef x a).submatrix (fun p : (AI × Fin 1) × AO ↦ (p.1.1, p.2))
      normalized := fun x ↦ by
        ext ⟨i, r⟩ ⟨j, s⟩
        have hr : r = 0 := Fin.eq_zero r
        have hs : s = 0 := Fin.eq_zero s
        subst hr; subst hs
        have h := congrFun (congrFun (M.normalized x) i) j
        simpa [partialTraceRight, Matrix.sum_apply, Matrix.one_apply] using h }
  let N' : Instrument (BI × Fin 1) BO (Fin (xB + 1)) (Fin (aB + 1)) :=
    { elem := fun y b ↦
        (N.elem y b).submatrix (fun p : (BI × Fin 1) × BO ↦ (p.1.1, p.2))
          (fun p : (BI × Fin 1) × BO ↦ (p.1.1, p.2))
      posSemidef := fun y b ↦
        (N.posSemidef y b).submatrix (fun p : (BI × Fin 1) × BO ↦ (p.1.1, p.2))
      normalized := fun y ↦ by
        ext ⟨i, r⟩ ⟨j, s⟩
        have hr : r = 0 := Fin.eq_zero r
        have hs : s = 0 := Fin.eq_zero s
        subst hr; subst hs
        have h := congrFun (congrFun (N.normalized y) i) j
        simpa [partialTraceRight, Matrix.sum_apply, Matrix.one_apply] using h }
  have hEq : bornProb (extendWithAncilla W σ) M' N' = bornProb W M N := by
    ext x y a b
    simp only [bornProb, extendWithAncilla, σ, M', N', Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
      Matrix.one_apply_eq, mul_one, Fin.sum_univ_one]
  rw [← hEq]
  exact hW.2 0 0 σ hσ xA xB aA aB M' N'

/-- Extending an $A \prec B$ ordered process by an ancillary density matrix preserves the
$A \prec B$ ordered comb structure. -/
@[category API, AMS 15 81]
theorem IsOrderedAB.extendWithAncilla {AI AO BI BO RA RB : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [Fintype RA] [Fintype RB]
    [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]
    [DecidableEq RA] [DecidableEq RB]
    {W : ProcessOperator AI AO BI BO} {σ : Operator (RA × RB)}
    (hW : IsOrderedAB W) (hσ : IsDensityMatrix σ) :
    IsOrderedAB (extendWithAncilla W σ) := by
  obtain ⟨hWpos, W', ρ, hρ, hW', htrW'⟩ := hW
  refine ⟨extendWithAncilla_posSemidef hWpos hσ.1,
    fun x y ↦ W' ((x.1.1.1, x.1.2), x.2.1) ((y.1.1.1, y.1.2), y.2.1) *
      σ (x.1.1.2, x.2.2) (y.1.1.2, y.2.2),
    fun a a' ↦ ρ a.1 a'.1 * partialTraceRight σ a.2 a'.2, ?_, ?_, ?_⟩
  · constructor
    · have hσA : (partialTraceRight σ).PosSemidef := by
        have h : partialTraceRight σ =
            ∑ rB : RB, σ.submatrix (fun rA ↦ (rA, rB)) (fun rA ↦ (rA, rB)) := by
          ext i j; simp [partialTraceRight, Matrix.sum_apply]
        rw [h]
        exact Matrix.posSemidef_sum _ fun rB _ ↦ hσ.1.submatrix _
      exact hρ.1.kronecker hσA
    · rw [show (fun a a' : AI × RA ↦ ρ a.1 a'.1 * partialTraceRight σ a.2 a'.2) =
          ρ ⊗ₖ partialTraceRight σ from rfl, Matrix.trace_kronecker, hρ.2, one_mul]
      simpa [Matrix.trace, Matrix.diag, partialTraceRight, Fintype.sum_prod_type] using hσ.2
  · intro x y
    dsimp [OpenQuantumProblem43.extendWithAncilla]
    rw [hW']
    ring
  · intro ⟨⟨aI, rA⟩, aO⟩ ⟨⟨aI', rA'⟩, aO'⟩
    simp only [partialTraceRight, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := htrW' (aI, aO) (aI', aO')
    simp only [partialTraceRight] at h1
    rw [h1]
    ring

/-- Extending a $B \prec A$ ordered process by an ancillary density matrix preserves the
$B \prec A$ ordered comb structure. -/
@[category API, AMS 15 81]
theorem IsOrderedBA.extendWithAncilla {AI AO BI BO RA RB : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [Fintype RA] [Fintype RB]
    [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]
    [DecidableEq RA] [DecidableEq RB]
    {W : ProcessOperator AI AO BI BO} {σ : Operator (RA × RB)}
    (hW : IsOrderedBA W) (hσ : IsDensityMatrix σ) :
    IsOrderedBA (extendWithAncilla W σ) := by
  obtain ⟨hWpos, W', τ, hτ, hW', htrW'⟩ := hW
  let σB : Operator RB := fun i j ↦ ∑ rA : RA, σ (rA, i) (rA, j)
  refine ⟨extendWithAncilla_posSemidef hWpos hσ.1,
    fun x y ↦ W' (x.1.1, (x.2.1.1, x.2.2)) (y.1.1, (y.2.1.1, y.2.2)) *
      σ (x.1.2, x.2.1.2) (y.1.2, y.2.1.2),
    τ ⊗ₖ σB, ?_, ?_, ?_⟩
  · constructor
    · have hσB : σB.PosSemidef := by
        have h : σB = ∑ rA : RA, σ.submatrix (fun rB ↦ (rA, rB)) (fun rB ↦ (rA, rB)) := by
          ext i j; simp [σB, Matrix.sum_apply]
        rw [h]
        exact Matrix.posSemidef_sum _ fun rA _ ↦ hσ.1.submatrix _
      exact hτ.1.kronecker hσB
    · rw [Matrix.trace_kronecker, hτ.2, one_mul]
      have htr : σB.trace = σ.trace := by
        simp only [σB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
        exact Finset.sum_comm
      rw [htr, hσ.2]
  · intro x y
    dsimp [OpenQuantumProblem43.extendWithAncilla]
    rw [hW']
    ring
  · intro ⟨⟨bI, rB⟩, bO⟩ ⟨⟨bI', rB'⟩, bO'⟩
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [htrW' (bI, bO) (bI', bO')]
    change (τ bI bI' * if bO = bO' then 1 else 0) * ∑ i, σ (i, rB) (i, rB') =
      (τ bI bI' * ∑ rA, σ (rA, rB) (rA, rB')) * (if bO = bO' then 1 else 0)
    ring

/-- The Born distribution of an $A \prec B$ ordered process is a valid conditional probability
distribution and is no-signaling from Bob to Alice. -/
@[category API, AMS 15 81]
theorem IsOrderedAB.bornProb_props {AI AO BI BO X Y A B : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [Fintype A] [Fintype B]
    [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]
    {W : ProcessOperator AI AO BI BO} (hW : IsOrderedAB W)
    (M : Instrument AI AO X A) (N : Instrument BI BO Y B) :
    IsConditionalProb (bornProb W M N) ∧ NoSignalingBA (bornProb W M N) := by
  have hPM := hW.isProcessMatrix
  obtain ⟨hpos, W', -, -, hW', -⟩ := hW
  refine ⟨⟨fun x y a b ↦ trace_mul_posSemidef_re_nonneg hpos
      ((M.posSemidef x a).kronecker (N.posSemidef y b)), fun x y ↦ ?_⟩, fun x y y' a ↦ ?_⟩
  · have hsum : ∑ a, ∑ b, (W * (M.elem x a ⊗ₖ N.elem y b)).trace =
        (W * ((∑ a, M.elem x a) ⊗ₖ (∑ b, N.elem y b))).trace := by
      simp_rw [← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right, ← sum_kronecker_left]
    simp only [bornProb, ← Complex.re_sum]
    rw [hsum, hPM.2 _ _ (M.sum_isChannelChoi x) (N.sum_isChannelChoi y)]
    rfl
  · have hmarg : ∀ z : Y, ∑ b, (W * (M.elem x a ⊗ₖ N.elem z b)).trace =
        ∑ p : AI × AO, ∑ q : AI × AO, partialTraceRight W' p q * M.elem x a q p := by
      intro z
      rw [← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right]
      exact trace_orderedAB_contract hW' (M.elem x a) (N.normalized z)
    simp only [bornProb, ← Complex.re_sum, hmarg]

/-- The Born distribution of a $B \prec A$ ordered process is a valid conditional probability
distribution and is no-signaling from Alice to Bob. -/
@[category API, AMS 15 81]
theorem IsOrderedBA.bornProb_props {AI AO BI BO X Y A B : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO] [Fintype A] [Fintype B]
    [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]
    {W : ProcessOperator AI AO BI BO} (hW : IsOrderedBA W)
    (M : Instrument AI AO X A) (N : Instrument BI BO Y B) :
    IsConditionalProb (bornProb W M N) ∧ NoSignalingAB (bornProb W M N) := by
  have hPM := hW.isProcessMatrix
  obtain ⟨hpos, W', -, -, hW', -⟩ := hW
  refine ⟨⟨fun x y a b ↦ trace_mul_posSemidef_re_nonneg hpos
      ((M.posSemidef x a).kronecker (N.posSemidef y b)), fun x y ↦ ?_⟩, fun x x' y b ↦ ?_⟩
  · have hsum : ∑ a, ∑ b, (W * (M.elem x a ⊗ₖ N.elem y b)).trace =
        (W * ((∑ a, M.elem x a) ⊗ₖ (∑ b, N.elem y b))).trace := by
      simp_rw [← Matrix.trace_sum, ← Finset.mul_sum, ← kronecker_sum_right, ← sum_kronecker_left]
    simp only [bornProb, ← Complex.re_sum]
    rw [hsum, hPM.2 _ _ (M.sum_isChannelChoi x) (N.sum_isChannelChoi y)]
    rfl
  · have hmarg : ∀ z : X, ∑ a, (W * (M.elem z a ⊗ₖ N.elem y b)).trace =
        ∑ p : BI × BO, ∑ q : BI × BO, (∑ aI : AI, W' (aI, p) (aI, q)) * N.elem y b q p := by
      intro z
      rw [← Matrix.trace_sum, ← Finset.mul_sum, ← sum_kronecker_left]
      exact trace_orderedBA_contract hW' (M.normalized z) (N.elem y b)
    simp only [bornProb, ← Complex.re_sum, hmarg]

/-- Every causally separable bipartite process matrix is extensibly causal. -/
@[category API, AMS 15 81]
theorem IsCausallySeparable.isExtensiblyCausal {AI AO BI BO : Type*}
    [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO]
    [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]
    {W : ProcessOperator AI AO BI BO} (hW : IsCausallySeparable W) :
    IsExtensiblyCausal W := by
  refine ⟨hW.isProcessMatrix, fun rA rB σ hσ xA xB aA aB M N ↦ ?_⟩
  obtain ⟨lam, WAB, WBA, h0, h1, hAB, hBA, rfl⟩ := hW
  have hABe := (hAB.extendWithAncilla hσ).bornProb_props M N
  have hBAe := (hBA.extendWithAncilla hσ).bornProb_props M N
  refine ⟨lam, bornProb (extendWithAncilla WAB σ) M N, bornProb (extendWithAncilla WBA σ) M N,
    h0, h1, hABe.1, hBAe.1, hABe.2, hBAe.2, fun x y a b ↦ ?_⟩
  have hlin : extendWithAncilla ((lam : ℂ) • WAB + ((1 - lam : ℝ) : ℂ) • WBA) σ =
      (lam : ℂ) • extendWithAncilla WAB σ + ((1 - lam : ℝ) : ℂ) • extendWithAncilla WBA σ := by
    ext p q
    simp [extendWithAncilla, add_mul, mul_assoc]
  rw [bornProb, hlin]
  simp [bornProb, add_mul, Matrix.trace_add, Matrix.trace_smul]

/-! ### Pure processes and purifiability (Araújo–Feix–Navascués–Brukner 2017) -/

section Purification

variable {AI AO BI BO : Type*} [Fintype AI] [Fintype AO] [Fintype BI] [Fintype BO]
  [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO]

/-- An extended process operator on $P \otimes (A_I \otimes A_O \otimes B_I \otimes B_O) \otimes F$
with global past $P = \mathbb{C}^{p+1}$ and global future $F = \mathbb{C}^{f+1}$. -/
abbrev HigherProcessOperator (AI AO BI BO : Type*) (p f : ℕ) :=
  Operator ((Fin (p + 1) × ((AI × AO) × (BI × BO))) × Fin (f + 1))

/-- The link product inserting local channels $J_A : A_I \otimes E_A \to A_O \otimes E'_A$ and
$J_B : B_I \otimes E_B \to B_O \otimes E'_B$ into an extended process $S$, producing an operator
from $P \otimes E_A \otimes E_B$ to $F \otimes E'_A \otimes E'_B$. -/
def linkProcess {p f a a' b b' : ℕ}
    (S : HigherProcessOperator AI AO BI BO p f)
    (JA : Operator ((AI × Fin (a + 1)) × (AO × Fin (a' + 1))))
    (JB : Operator ((BI × Fin (b + 1)) × (BO × Fin (b' + 1)))) :
    Operator ((Fin (p + 1) × (Fin (a + 1) × Fin (b + 1))) ×
      (Fin (f + 1) × (Fin (a' + 1) × Fin (b' + 1)))) :=
  fun u v ↦
    ∑ l : (AI × AO) × (BI × BO), ∑ l' : (AI × AO) × (BI × BO),
      S ((u.1.1, l), u.2.1) ((v.1.1, l'), v.2.1) *
        JA ((l.1.1, u.1.2.1), (l.1.2, u.2.2.1)) ((l'.1.1, v.1.2.1), (l'.1.2, v.2.2.1)) *
        JB ((l.2.1, u.1.2.2), (l.2.2, u.2.2.2)) ((l'.2.1, v.1.2.2), (l'.2.2, v.2.2.2))

/-- An extended process $S$ is *deterministic* if $S \succeq 0$ and inserting any pair of local
CPTP channels (on arbitrary finite auxiliary systems) yields a CPTP channel from past to future. -/
def IsDeterministicHigherProcess {p f : ℕ} (S : HigherProcessOperator AI AO BI BO p f) : Prop :=
  S.PosSemidef ∧
    ∀ (a a' b b' : ℕ)
      (JA : Operator ((AI × Fin (a + 1)) × (AO × Fin (a' + 1))))
      (JB : Operator ((BI × Fin (b + 1)) × (BO × Fin (b' + 1)))),
      IsChannelChoi JA → IsChannelChoi JB → IsChannelChoi (linkProcess S JA JB)

/-- An extended process $S$ is *pure* [AFNB17] if it is deterministic and maps every pair of local
unitary channels (on arbitrary finite auxiliary systems) to a unitary channel from past to future. -/
def IsPureProcess {p f : ℕ} (S : HigherProcessOperator AI AO BI BO p f) : Prop :=
  IsDeterministicHigherProcess S ∧
    ∀ (a a' b b' : ℕ)
      (JA : Operator ((AI × Fin (a + 1)) × (AO × Fin (a' + 1))))
      (JB : Operator ((BI × Fin (b + 1)) × (BO × Fin (b' + 1)))),
      IsUnitaryChoi JA → IsUnitaryChoi JB → IsUnitaryChoi (linkProcess S JA JB)

/-- Recover a bipartite process matrix from an extended process $S$ by feeding $|0\rangle\langle 0|$
into the global past $P$ and tracing out the global future $F$:
$(\operatorname{Tr}_F [\langle 0|_P S |0\rangle_P])_{l, l'} = \sum_z S_{((0, l), z), ((0, l'), z)}$. -/
def reducePastFuture {p f : ℕ} (S : HigherProcessOperator AI AO BI BO p f) :
    ProcessOperator AI AO BI BO :=
  fun l l' ↦ ∑ z : Fin (f + 1), S ((0, l), z) ((0, l'), z)

/-- A bipartite process matrix $W$ is *purifiable* [AFNB17] if it arises by inputting $|0\rangle$
into the global past and tracing out the global future of some finite-dimensional pure process. -/
def IsPurifiable (W : ProcessOperator AI AO BI BO) : Prop :=
  ∃ (p f : ℕ) (S : HigherProcessOperator AI AO BI BO p f),
    IsPureProcess S ∧ reducePastFuture S = W

omit [DecidableEq AI] [DecidableEq AO] [DecidableEq BI] [DecidableEq BO] in
/-- Transposing $S$ in the link product transposes the local channels and the output channel. -/
@[category API, AMS 15 81]
theorem linkProcess_transpose {p f a a' b b' : ℕ}
    (S : HigherProcessOperator AI AO BI BO p f)
    (JA : Operator ((AI × Fin (a + 1)) × (AO × Fin (a' + 1))))
    (JB : Operator ((BI × Fin (b + 1)) × (BO × Fin (b' + 1)))) :
    linkProcess Sᵀ JA JB = (linkProcess S JAᵀ JBᵀ)ᵀ := by
  ext u v
  simp only [linkProcess, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Transposition preserves purity of an extended process. -/
@[category API, AMS 15 81]
theorem isPureProcess_transpose {p f : ℕ} {S : HigherProcessOperator AI AO BI BO p f} :
    IsPureProcess Sᵀ ↔ IsPureProcess S := by
  suffices h : ∀ T : HigherProcessOperator AI AO BI BO p f, IsPureProcess T → IsPureProcess Tᵀ from
    ⟨fun hS ↦ by simpa using h Sᵀ hS, h S⟩
  rintro T ⟨⟨hpos, hdet⟩, hunit⟩
  refine ⟨⟨hpos.transpose, fun a a' b b' JA JB hJA hJB ↦ ?_⟩, fun a a' b b' JA JB hJA hJB ↦ ?_⟩
  · rw [linkProcess_transpose, isChannelChoi_transpose]
    exact hdet a a' b b' JAᵀ JBᵀ (isChannelChoi_transpose.mpr hJA) (isChannelChoi_transpose.mpr hJB)
  · rw [linkProcess_transpose, isUnitaryChoi_transpose]
    exact hunit a a' b b' JAᵀ JBᵀ (isUnitaryChoi_transpose.mpr hJA) (isUnitaryChoi_transpose.mpr hJB)

/-- Purifiability is unchanged if the recovery formula uses the transposed process $S^\intercal$,
matching $W = \operatorname{Tr}_{P'F'}[S^\intercal(|0\rangle\langle 0|^{P'} \otimes \mathbb{I}^{F'})]$
as written on the Open Quantum Problem 43 page. -/
@[category API, AMS 15 81]
theorem isPurifiable_iff_transpose (W : ProcessOperator AI AO BI BO) :
    IsPurifiable W ↔
      ∃ (p f : ℕ) (S : HigherProcessOperator AI AO BI BO p f),
        IsPureProcess S ∧ (reducePastFuture S)ᵀ = W := by
  constructor <;> rintro ⟨p, f, S, hS, rfl⟩
  · refine ⟨p, f, Sᵀ, isPureProcess_transpose.mpr hS, ?_⟩
    ext l l'; rfl
  · refine ⟨p, f, Sᵀ, isPureProcess_transpose.mpr hS, ?_⟩
    ext l l'; rfl

/-- Every purifiable operator is a valid process matrix. -/
@[category API, AMS 15 81]
theorem IsPurifiable.isProcessMatrix {W : ProcessOperator AI AO BI BO} (hW : IsPurifiable W) :
    IsProcessMatrix W := by
  obtain ⟨p, f, S, ⟨⟨hSpos, hSdet⟩, -⟩, rfl⟩ := hW
  constructor
  · have hsum : reducePastFuture S =
        ∑ z : Fin (f + 1), S.submatrix (fun l ↦ ((0, l), z)) (fun l ↦ ((0, l), z)) := by
      ext l l'; simp [reducePastFuture, Matrix.sum_apply]
    rw [hsum]
    exact Matrix.posSemidef_sum _ fun z _ ↦ hSpos.submatrix _
  · intro M N hM hN
    let JA : Operator ((AI × Fin 1) × (AO × Fin 1)) :=
      fun p q ↦ Mᵀ (p.1.1, p.2.1) (q.1.1, q.2.1)
    let JB : Operator ((BI × Fin 1) × (BO × Fin 1)) :=
      fun p q ↦ Nᵀ (p.1.1, p.2.1) (q.1.1, q.2.1)
    have hJA : IsChannelChoi JA := by
      refine ⟨(isChannelChoi_transpose.mpr hM).1.submatrix _, ?_⟩
      ext ⟨i, r⟩ ⟨j, s⟩
      have hr : r = 0 := Fin.eq_zero r
      have hs : s = 0 := Fin.eq_zero s
      subst hr; subst hs
      simpa [JA, partialTraceRight, Fintype.sum_prod_type, Matrix.one_apply] using
        congrFun (congrFun (isChannelChoi_transpose.mpr hM).2 i) j
    have hJB : IsChannelChoi JB := by
      refine ⟨(isChannelChoi_transpose.mpr hN).1.submatrix _, ?_⟩
      ext ⟨i, r⟩ ⟨j, s⟩
      have hr : r = 0 := Fin.eq_zero r
      have hs : s = 0 := Fin.eq_zero s
      subst hr; subst hs
      simpa [JB, partialTraceRight, Fintype.sum_prod_type, Matrix.one_apply] using
        congrFun (congrFun (isChannelChoi_transpose.mpr hN).2 i) j
    have hlink := congrFun (congrFun (hSdet 0 0 0 0 JA JB hJA hJB).2 (0, (0, 0))) (0, (0, 0))
    have hlink' : (∑ z : Fin (f + 1),
        linkProcess S JA JB ((0, (0, 0)), (z, (0, 0))) ((0, (0, 0)), (z, (0, 0)))) = 1 := by
      simpa [partialTraceRight, Matrix.one_apply_eq, Fintype.sum_prod_type] using hlink
    simp only [linkProcess, JA, JB, Matrix.transpose_apply] at hlink'
    rw [← hlink']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, reducePastFuture,
      Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Finset.sum_comm.symm

/-- A fixed-order unitary channel process $|0\rangle\langle 0|^{A_I} \otimes J(U)^{A_O B_I} \otimes
\mathbb{I}^{B_O}$, where $U : \mathbb{C}^{A_O} \to \mathbb{C}^{B_I}$ is a unitary matrix, is
purifiable. -/
@[category API, AMS 15 81]
theorem isPurifiable_fixedOrderUnitary {m d e : ℕ}
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    IsPurifiable (fun (x y : (Fin (m + 1) × Fin (d + 1)) × (Fin (d + 1) × Fin (e + 1))) ↦
      (if x.1.1 = 0 ∧ y.1.1 = 0 then (1 : ℂ) else 0) *
      (U x.2.1 x.1.2 * star (U y.2.1 y.1.2)) *
      (if x.2.2 = y.2.2 then 1 else 0)) := by
  let s : (Fin (m + 1) × ((Fin (m + 1) × Fin (d + 1)) × (Fin (d + 1) × Fin (e + 1)))) ×
      Fin (e + 1) → ℂ :=
    fun q ↦ (if q.1.2.1.1 = q.1.1 then 1 else 0) * U q.1.2.2.1 q.1.2.1.2 *
      (if q.2 = q.1.2.2.2 then 1 else 0)
  have hlink_s : ∀ (a a' b b' : ℕ)
      (JA : Operator ((Fin (m + 1) × Fin (a + 1)) × (Fin (d + 1) × Fin (a' + 1))))
      (JB : Operator ((Fin (d + 1) × Fin (b + 1)) × (Fin (e + 1) × Fin (b' + 1)))) u v,
      linkProcess (Matrix.vecMulVec s (star s)) JA JB u v =
        ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1), ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
          U bI aO * star (U bI' aO') *
            JA ((u.1.1, u.1.2.1), (aO, u.2.2.1)) ((v.1.1, v.1.2.1), (aO', v.2.2.1)) *
            JB ((bI, u.1.2.2), (u.2.1, u.2.2.2)) ((bI', v.1.2.2), (v.2.1, v.2.2.2)) := by
    intro a a' b b' JA JB u v
    simp only [linkProcess, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, s,
      Fintype.sum_prod_type, apply_ite star, star_zero,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨m, e, Matrix.vecMulVec s (star s), ⟨⟨Matrix.posSemidef_vecMulVec_self_star s,
    fun a a' b b' JA JB hJA hJB ↦ ?_⟩, fun a a' b b' JA JB hJA hJB ↦ ?_⟩, ?_⟩
  · constructor
    · let K : Matrix ((Fin (m + 1) × (Fin (a + 1) × Fin (b + 1))) ×
          (Fin (e + 1) × (Fin (a' + 1) × Fin (b' + 1))))
          (((Fin (m + 1) × Fin (a + 1)) × (Fin (d + 1) × Fin (a' + 1))) ×
          ((Fin (d + 1) × Fin (b + 1)) × (Fin (e + 1) × Fin (b' + 1)))) ℂ :=
        fun u c ↦
          if c.1.1.1 = u.1.1 ∧ c.1.1.2 = u.1.2.1 ∧ c.1.2.2 = u.2.2.1 ∧
              c.2.1.2 = u.1.2.2 ∧ c.2.2.1 = u.2.1 ∧ c.2.2.2 = u.2.2.2 then
            U c.2.1.1 c.1.2.1
          else 0
      have hsumK : ∀ (u : (Fin (m + 1) × (Fin (a + 1) × Fin (b + 1))) ×
            (Fin (e + 1) × (Fin (a' + 1) × Fin (b' + 1))))
            (f : (((Fin (m + 1) × Fin (a + 1)) × (Fin (d + 1) × Fin (a' + 1))) ×
              ((Fin (d + 1) × Fin (b + 1)) × (Fin (e + 1) × Fin (b' + 1)))) → ℂ),
          ∑ c, K u c * f c = ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
            U bI aO * f (((u.1.1, u.1.2.1), (aO, u.2.2.1)), ((bI, u.1.2.2), (u.2.1, u.2.2.2))) := by
        intro u f
        simp only [K, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsumK' : ∀ (v : (Fin (m + 1) × (Fin (a + 1) × Fin (b + 1))) ×
            (Fin (e + 1) × (Fin (a' + 1) × Fin (b' + 1))))
            (f : (((Fin (m + 1) × Fin (a + 1)) × (Fin (d + 1) × Fin (a' + 1))) ×
              ((Fin (d + 1) × Fin (b + 1)) × (Fin (e + 1) × Fin (b' + 1)))) → ℂ),
          ∑ c', f c' * star (K v c') = ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
            f (((v.1.1, v.1.2.1), (aO', v.2.2.1)), ((bI', v.1.2.2), (v.2.1, v.2.2.2))) *
              star (U bI' aO') := by
        intro v f
        simp only [K, Fintype.sum_prod_type, apply_ite star, star_zero, ite_and, mul_ite, mul_zero,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hK : linkProcess (Matrix.vecMulVec s (star s)) JA JB = K * (JA ⊗ₖ JB) * Kᴴ := by
        ext u v
        rw [hlink_s, Matrix.mul_assoc, Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        change _ = ∑ c, K u c * ∑ c', (JA c.1 c'.1 * JB c.2 c'.2) * star (K v c')
        rw [hsumK]
        simp_rw [hsumK', Finset.mul_sum]
        refine Finset.sum_congr rfl fun aO _ ↦ Finset.sum_congr rfl fun bI _ ↦
          Finset.sum_congr rfl fun aO' _ ↦ Finset.sum_congr rfl fun bI' _ ↦ by ring
      rw [hK]
      exact (hJA.1.kronecker hJB.1).mul_mul_conjTranspose_same K
    · ext ⟨p0, eA, eB⟩ ⟨p1, fA, fB⟩
      have hJAtr : ∀ i j, ∑ o : Fin (d + 1) × Fin (a' + 1), JA (i, o) (j, o) =
          if i = j then 1 else 0 := fun i j ↦ by
        simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hJA.2 i) j
      have hJBtr : ∀ i j, ∑ o : Fin (e + 1) × Fin (b' + 1), JB (i, o) (j, o) =
          if i = j then 1 else 0 := fun i j ↦ by
        simpa [partialTraceRight, Matrix.one_apply] using congrFun (congrFun hJB.2 i) j
      have hUtr : ∀ x y : Fin (d + 1), ∑ k : Fin (d + 1), U k x * star (U k y) =
          if x = y then 1 else 0 := fun x y ↦ by
        have h := congrFun (congrFun hU1 y) x
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
        simpa [mul_comm, eq_comm] using h
      simp only [partialTraceRight, Fintype.sum_prod_type, hlink_s, Matrix.one_apply]
      calc
        ∑ z : Fin (e + 1), ∑ eA' : Fin (a' + 1), ∑ eB' : Fin (b' + 1),
            ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1), ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
              U bI aO * star (U bI' aO') *
                JA ((p0, eA), (aO, eA')) ((p1, fA), (aO', eA')) *
                JB ((bI, eB), (z, eB')) ((bI', fB), (z, eB'))
          = ∑ eA' : Fin (a' + 1), ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
              ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
                U bI aO * star (U bI' aO') *
                  JA ((p0, eA), (aO, eA')) ((p1, fA), (aO', eA')) *
                  (∑ o : Fin (e + 1) × Fin (b' + 1), JB ((bI, eB), o) ((bI', fB), o)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun eA' _ ↦ ?_
              rw [Finset.sum_comm]
              conv_lhs =>
                enter [2, z]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO _ ↦ ?_
              conv_lhs =>
                enter [2, z]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI _ ↦ ?_
              conv_lhs =>
                enter [2, z]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO' _ ↦ ?_
              conv_lhs =>
                enter [2, z]
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI' _ ↦ ?_
              simp only [Fintype.sum_prod_type, Finset.mul_sum]
              exact Finset.sum_comm
        _ = (if eB = fB then 1 else 0) *
              ∑ eA' : Fin (a' + 1), ∑ aO : Fin (d + 1), ∑ aO' : Fin (d + 1),
                JA ((p0, eA), (aO, eA')) ((p1, fA), (aO', eA')) *
                  (∑ bI : Fin (d + 1), U bI aO * star (U bI aO')) := by
              simp only [hJBtr, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              by_cases hB : eB = fB
              · simp only [hB, ↓reduceIte, one_mul]
                refine Finset.sum_congr rfl fun eA' _ ↦ Finset.sum_congr rfl fun aO _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun aO' _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun bI _ ↦ by ring
              · simp [hB]
        _ = (if eB = fB then 1 else 0) *
              ∑ o : Fin (d + 1) × Fin (a' + 1), JA ((p0, eA), o) ((p1, fA), o) := by
              simp only [hUtr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte, Fintype.sum_prod_type]
              congr 1
              exact Finset.sum_comm
        _ = if (p0, (eA, eB)) = (p1, (fA, fB)) then 1 else 0 := by
              rw [hJAtr]
              by_cases hp : p0 = p1 <;> by_cases hA : eA = fA <;> by_cases hB : eB = fB <;>
                simp [hp, hA, hB]
  · obtain ⟨UA, hUA1, hUA2, hJAU⟩ := hJA
    obtain ⟨UB, hUB1, hUB2, hJBU⟩ := hJB
    let V : Matrix (Fin (e + 1) × (Fin (a' + 1) × Fin (b' + 1)))
        (Fin (m + 1) × (Fin (a + 1) × Fin (b + 1))) ℂ :=
      fun out inp ↦ ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
        UB (out.1, out.2.2) (bI, inp.2.2) * U bI aO * UA (aO, out.2.1) (inp.1, inp.2.1)
    have hU1' : ∀ x y : Fin (d + 1), ∑ k : Fin (d + 1), star (U k x) * U k y =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hU1 x) y
    have hU2' : ∀ x y : Fin (d + 1), ∑ k : Fin (d + 1), U x k * star (U y k) =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hU2 x) y
    have hUA1' : ∀ x y, ∑ k : Fin (d + 1) × Fin (a' + 1), star (UA k x) * UA k y =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUA1 x) y
    have hUA2' : ∀ x y, ∑ k : Fin (m + 1) × Fin (a + 1), UA x k * star (UA y k) =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUA2 x) y
    have hUB1' : ∀ x y, ∑ k : Fin (e + 1) × Fin (b' + 1), star (UB k x) * UB k y =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUB1 x) y
    have hUB2' : ∀ x y, ∑ k : Fin (d + 1) × Fin (b + 1), UB x k * star (UB y k) =
        if x = y then 1 else 0 := fun x y ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUB2 x) y
    refine ⟨V, ?_, ?_, ?_⟩
    · ext ⟨p1, fA, fB⟩ ⟨p0, eA, eB⟩
      calc
        (Vᴴ * V) (p1, (fA, fB)) (p0, (eA, eB))
          = ∑ z : Fin (e + 1), ∑ eA' : Fin (a' + 1), ∑ eB' : Fin (b' + 1),
              ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1), ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
                star (UA (aO', eA') (p1, fA)) * UA (aO, eA') (p0, eA) *
                  (star (U bI' aO') * U bI aO) *
                  (star (UB (z, eB') (bI', fB)) * UB (z, eB') (bI, eB)) := by
              rw [Matrix.mul_apply]
              simp_rw [Matrix.conjTranspose_apply]
              dsimp only [V]
              simp only [Fintype.sum_prod_type, star_sum, star_mul']
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun eA' _ ↦
                Finset.sum_congr rfl fun eB' _ ↦ Finset.sum_congr rfl fun aO' _ ↦
                  Finset.sum_congr rfl fun bI' _ ↦ Finset.sum_congr rfl fun aO _ ↦
                    Finset.sum_congr rfl fun bI _ ↦ by ring
        _ = ∑ eA' : Fin (a' + 1), ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
              ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
                star (UA (aO', eA') (p1, fA)) * UA (aO, eA') (p0, eA) *
                  (star (U bI' aO') * U bI aO) *
                  (∑ k : Fin (e + 1) × Fin (b' + 1), star (UB k (bI', fB)) * UB k (bI, eB)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun eA' _ ↦ ?_
              rw [Finset.sum_comm]
              conv_lhs => enter [2, z]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO' _ ↦ ?_
              conv_lhs => enter [2, z]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI' _ ↦ ?_
              conv_lhs => enter [2, z]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO _ ↦ ?_
              conv_lhs => enter [2, z]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI _ ↦ ?_
              simp only [Fintype.sum_prod_type, Finset.mul_sum]
              exact Finset.sum_comm
        _ = (if fB = eB then 1 else 0) *
              ∑ eA' : Fin (a' + 1), ∑ aO' : Fin (d + 1), ∑ aO : Fin (d + 1),
                star (UA (aO', eA') (p1, fA)) * UA (aO, eA') (p0, eA) *
                  (∑ bI : Fin (d + 1), star (U bI aO') * U bI aO) := by
              simp only [hUB1', Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              by_cases hB : fB = eB
              · simp only [hB, ↓reduceIte, one_mul]
                refine Finset.sum_congr rfl fun eA' _ ↦ Finset.sum_congr rfl fun aO' _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun aO _ ↦ ?_
                rw [Finset.mul_sum]
              · simp [hB]
        _ = (if fB = eB then 1 else 0) *
              ∑ k : Fin (d + 1) × Fin (a' + 1), star (UA k (p1, fA)) * UA k (p0, eA) := by
              simp only [hU1', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte, Fintype.sum_prod_type]
              congr 1
              exact Finset.sum_comm
        _ = (1 : Matrix _ _ ℂ) (p1, (fA, fB)) (p0, (eA, eB)) := by
              rw [hUA1', Matrix.one_apply]
              by_cases hp : p1 = p0 <;> by_cases hA : fA = eA <;> by_cases hB : fB = eB <;>
                simp [hp, hA, hB]
    · ext ⟨z1, fA', fB'⟩ ⟨z0, eA', eB'⟩
      calc
        (V * Vᴴ) (z1, (fA', fB')) (z0, (eA', eB'))
          = ∑ p : Fin (m + 1), ∑ eA : Fin (a + 1), ∑ eB : Fin (b + 1),
              ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1), ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
                UB (z1, fB') (bI, eB) * star (UB (z0, eB') (bI', eB)) *
                  (U bI aO * star (U bI' aO')) *
                  (UA (aO, fA') (p, eA) * star (UA (aO', eA') (p, eA))) := by
              rw [Matrix.mul_apply]
              simp_rw [Matrix.conjTranspose_apply]
              dsimp only [V]
              simp only [Fintype.sum_prod_type, star_sum, star_mul']
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun eA _ ↦
                Finset.sum_congr rfl fun eB _ ↦ Finset.sum_congr rfl fun aO _ ↦
                  Finset.sum_congr rfl fun bI _ ↦ Finset.sum_congr rfl fun aO' _ ↦
                    Finset.sum_congr rfl fun bI' _ ↦ by ring
        _ = ∑ eB : Fin (b + 1), ∑ aO : Fin (d + 1), ∑ bI : Fin (d + 1),
              ∑ aO' : Fin (d + 1), ∑ bI' : Fin (d + 1),
                UB (z1, fB') (bI, eB) * star (UB (z0, eB') (bI', eB)) *
                  (U bI aO * star (U bI' aO')) *
                  (∑ k : Fin (m + 1) × Fin (a + 1), UA (aO, fA') k * star (UA (aO', eA') k)) := by
              conv_lhs => enter [2, p]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun eB _ ↦ ?_
              conv_lhs => enter [2, p]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO _ ↦ ?_
              conv_lhs => enter [2, p]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI _ ↦ ?_
              conv_lhs => enter [2, p]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun aO' _ ↦ ?_
              conv_lhs => enter [2, p]; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bI' _ ↦ ?_
              simp only [Fintype.sum_prod_type, Finset.mul_sum]
        _ = (if fA' = eA' then 1 else 0) *
              ∑ eB : Fin (b + 1), ∑ bI : Fin (d + 1), ∑ bI' : Fin (d + 1),
                UB (z1, fB') (bI, eB) * star (UB (z0, eB') (bI', eB)) *
                  (∑ aO : Fin (d + 1), U bI aO * star (U bI' aO)) := by
              simp only [hUA2', Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
              by_cases hA' : fA' = eA'
              · simp only [hA', ↓reduceIte, one_mul]
                refine Finset.sum_congr rfl fun eB _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun bI _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun bI' _ ↦ ?_
                rw [Finset.mul_sum]
              · simp [hA']
        _ = (if fA' = eA' then 1 else 0) *
              ∑ k : Fin (d + 1) × Fin (b + 1), UB (z1, fB') k * star (UB (z0, eB') k) := by
              simp only [hU2', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte, Fintype.sum_prod_type]
              congr 1
              exact Finset.sum_comm
        _ = (1 : Matrix _ _ ℂ) (z1, (fA', fB')) (z0, (eA', eB')) := by
              rw [hUB2', Matrix.one_apply]
              by_cases hz : z1 = z0 <;> by_cases hA' : fA' = eA' <;> by_cases hB' : fB' = eB' <;>
                simp [hz, hA', hB']
    · intro u1 u2 v1 v2
      rw [hlink_s]
      dsimp only [V]
      simp only [hJAU, hJBU, star_sum, star_mul']
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun aO _ ↦ Finset.sum_congr rfl fun bI _ ↦
        Finset.sum_congr rfl fun aO' _ ↦ Finset.sum_congr rfl fun bI' _ ↦ by ring
  · ext ⟨⟨aI, aO⟩, ⟨bI, bO⟩⟩ ⟨⟨aI', aO'⟩, ⟨bI', bO'⟩⟩
    simp only [reducePastFuture, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, s, star_mul',
      apply_ite star, star_one, star_zero]
    by_cases h1 : aI = 0 <;> by_cases h2 : aI' = 0 <;> by_cases h3 : bO = bO' <;>
      simp [h1, h2, h3]
    intro h
    exact absurd h.symm h3

end Purification

/-! ### Open Quantum Problem 43 and related theorems -/

/-- The Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Operator (Fin 2) := !![1, 0; 0, -1]

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Operator (Fin 2) := !![0, 1; 1, 0]

/-- The explicit four-qubit bipartite process matrix of Turturean and Bao [TB26]:
$$W_q = \frac{1}{80}\bigl(20\,\mathbb{I}\mathbb{I}\mathbb{I}\mathbb{I}
  + 10\,Z\mathbb{I}\mathbb{I}\mathbb{I}
  + 10\,\mathbb{I}\mathbb{I}Z\mathbb{I}
  + 5\,Z\mathbb{I}Z\mathbb{I}
  + 4\,\mathbb{I}ZZ\mathbb{I}
  + 4\,Z\mathbb{I}XZ\bigr)$$
on $(A_I \otimes A_O) \otimes (B_I \otimes B_O)$. -/
def turtureanBaoWitness : ProcessOperator (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  (80 : ℂ)⁻¹ • (
    (20 : ℂ) • ((1 ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ 1)) +
    (10 : ℂ) • ((pauliZ ⊗ₖ 1) ⊗ₖ (1 ⊗ₖ 1)) +
    (10 : ℂ) • ((1 ⊗ₖ 1) ⊗ₖ (pauliZ ⊗ₖ 1)) +
    (5 : ℂ) • ((pauliZ ⊗ₖ 1) ⊗ₖ (pauliZ ⊗ₖ 1)) +
    (4 : ℂ) • ((1 ⊗ₖ pauliZ) ⊗ₖ (pauliZ ⊗ₖ 1)) +
    (4 : ℂ) • ((pauliZ ⊗ₖ 1) ⊗ₖ (pauliX ⊗ₖ pauliZ)))

/-- The trace of `turtureanBaoWitness` is $4 = d_{A_O} d_{B_O}$. -/
@[category test, AMS 15 81]
theorem trace_turtureanBaoWitness : turtureanBaoWitness.trace = 4 := by
  have hZ : pauliZ.trace = 0 := by simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hX : pauliX.trace = 0 := by simp [pauliX, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hI : (1 : Operator (Fin 2)).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  simp [turtureanBaoWitness, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
    hZ, hX, hI]
  norm_num

/--
**Open Quantum Problem 43:** Are all extensibly causal processes purifiable?

**Answer: no.** Already in the bipartite four-qubit setting, the process matrix
`turtureanBaoWitness` of Turturean and Bao [TB26] is extensibly causal yet not purifiable.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem extensibly_causal_purifiable :
    ¬ ∀ (m d n e : ℕ)
      (W : ProcessOperator (Fin (m + 1)) (Fin (d + 1)) (Fin (n + 1)) (Fin (e + 1))),
      IsExtensiblyCausal W → IsPurifiable W := by
  sorry

/--
Turturean and Bao [TB26]: the explicit four-qubit process matrix `turtureanBaoWitness` is positive
definite, extensibly causal, not causally separable, and not purifiable.
-/
@[category research solved, AMS 15 47 81 94]
theorem extensibly_causal_purifiable.variants.four_qubit_counterexample :
    turtureanBaoWitness.PosDef ∧
      IsExtensiblyCausal turtureanBaoWitness ∧
      ¬ IsCausallySeparable turtureanBaoWitness ∧
      ¬ IsPurifiable turtureanBaoWitness := by
  sorry

/--
Bipartite dimension dichotomy of Turturean and Bao [TB26]: for positive finite port dimensions
$(m + 1, d + 1, n + 1, e + 1)$, every extensibly causal bipartite process is purifiable if and
only if at least one port dimension equals $1$.
-/
@[category research solved, AMS 15 47 81 94]
theorem extensibly_causal_purifiable.variants.dimension_dichotomy (m d n e : ℕ) :
    (∀ W : ProcessOperator (Fin (m + 1)) (Fin (d + 1)) (Fin (n + 1)) (Fin (e + 1)),
      IsExtensiblyCausal W → IsPurifiable W) ↔
    min (m + 1) (min (d + 1) (min (n + 1) (e + 1))) = 1 := by
  sorry

/--
Converse direction in the bipartite setting (Yokojima, Quintino, Soeda and Murao [YQSM21,
Corollary 1]; Barrett, Lorenz and Oreshkov [BLO21, Theorem 3]): every purifiable bipartite process
is causally separable.
-/
@[category research solved, AMS 15 47 81 94]
theorem extensibly_causal_purifiable.variants.purifiable_isCausallySeparable
    {m d n e : ℕ}
    {W : ProcessOperator (Fin (m + 1)) (Fin (d + 1)) (Fin (n + 1)) (Fin (e + 1))}
    (h : IsPurifiable W) : IsCausallySeparable W := by
  sorry

/--
Corollary of [YQSM21, BLO21]: every purifiable bipartite process is extensibly causal.
-/
@[category research solved, AMS 15 47 81 94]
theorem extensibly_causal_purifiable.variants.purifiable_isExtensiblyCausal
    {m d n e : ℕ}
    {W : ProcessOperator (Fin (m + 1)) (Fin (d + 1)) (Fin (n + 1)) (Fin (e + 1))}
    (h : IsPurifiable W) : IsExtensiblyCausal W :=
  (extensibly_causal_purifiable.variants.purifiable_isCausallySeparable h).isExtensiblyCausal

/--
Araújo, Feix, Navascués and Brukner [AFNB17, Section 3]: every bipartite process with a definite
causal order ($A \prec B$ or $B \prec A$) is purifiable.
-/
@[category research solved, AMS 15 47 81 94]
theorem extensibly_causal_purifiable.variants.ordered_isPurifiable
    {m d n e : ℕ}
    {W : ProcessOperator (Fin (m + 1)) (Fin (d + 1)) (Fin (n + 1)) (Fin (e + 1))}
    (h : IsOrderedAB W ∨ IsOrderedBA W) : IsPurifiable W := by
  sorry

end

end OpenQuantumProblem43
