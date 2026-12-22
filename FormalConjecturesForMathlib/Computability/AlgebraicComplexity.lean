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

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Algebraic Complexity Classes

This file defines division-free arithmetic circuits, $p$-families of multivariate polynomials,
Valiant's algebraic complexity classes $\mathsf{VP}_K$ and $\mathsf{VNP}_K$, and the canonical
determinant and permanent polynomial families.

*References:*
- Leslie G. Valiant. *Completeness classes in algebra*. STOC 1979, pp. 249–261.
- Peter Bürgisser. *Completeness and Reduction in Algebraic Complexity Theory*.
  Springer, 2000, Chapter 2.
- Amir Shpilka and Amir Yehudayoff. *Arithmetic circuits: A survey of recent results and open
  questions*. Foundations and Trends in Theoretical Computer Science 5(3–4), 2010, pp. 207–388.
- Meena Mahajan. *Algebraic Complexity Classes*.
  [arXiv:1307.3863](https://arxiv.org/abs/1307.3863).
-/

@[expose] public section

namespace ComplexityTheory

/- ## Division-free arithmetic circuits -/

namespace ArithmeticCircuit

/-- A single gate at topological index `k` of a division-free arithmetic circuit over `R` with
input variables indexed by `σ`. Binary addition and multiplication gates refer only to strictly
earlier gates in `Fin k`, ensuring acyclicity by construction. -/
inductive Gate (σ R : Type*) (k : ℕ) where
  /-- An input indeterminate `X v`. -/
  | input (v : σ)
  /-- A constant leaf `r ∈ R`. -/
  | const (r : R)
  /-- Addition of two strictly earlier gates. -/
  | add (i j : Fin k)
  /-- Multiplication of two strictly earlier gates. -/
  | mul (i j : Fin k)

end ArithmeticCircuit

/-- A division-free arithmetic circuit (straight-line program) over `R` with input variables
indexed by `σ`. Gates are listed in topological order in `Fin numGates`, with unrestricted fan-out
and designated output gate `output`. -/
structure ArithmeticCircuit (σ R : Type*) where
  /-- Total number of gates (including input and constant leaves). -/
  numGates : ℕ
  /-- The gate specification at each topological index `k`. -/
  gates : (k : Fin numGates) → ArithmeticCircuit.Gate σ R k.val
  /-- The designated output gate. -/
  output : Fin numGates

namespace ArithmeticCircuit

/-- Evaluate gate `k` of an arithmetic circuit `C` in a semiring `A`, given a variable assignment
`v : σ → A` and a constant interpretation `c : R → A`. -/
def evalGate {σ R A : Type*} [Semiring A] (v : σ → A) (c : R → A)
    (C : ArithmeticCircuit σ R) (k : ℕ) (hk : k < C.numGates) : A :=
  match C.gates ⟨k, hk⟩ with
  | .input x => v x
  | .const r => c r
  | .add i j =>
    evalGate v c C i.val (lt_trans i.isLt hk) + evalGate v c C j.val (lt_trans j.isLt hk)
  | .mul i j =>
    evalGate v c C i.val (lt_trans i.isLt hk) * evalGate v c C j.val (lt_trans j.isLt hk)
termination_by k

/-- Unfolding equation for `ArithmeticCircuit.evalGate`. -/
theorem evalGate_eq {σ R A : Type*} [Semiring A] (v : σ → A) (c : R → A)
    (C : ArithmeticCircuit σ R) (k : ℕ) (hk : k < C.numGates) :
    C.evalGate v c k hk =
      match C.gates ⟨k, hk⟩ with
      | .input x => v x
      | .const r => c r
      | .add i j =>
        C.evalGate v c i.val (lt_trans i.isLt hk) + C.evalGate v c j.val (lt_trans j.isLt hk)
      | .mul i j =>
        C.evalGate v c i.val (lt_trans i.isLt hk) * C.evalGate v c j.val (lt_trans j.isLt hk) := by
  conv_lhs => unfold evalGate

/-- Evaluate an arithmetic circuit `C` in a semiring `A`. -/
def eval {σ R A : Type*} [Semiring A] (v : σ → A) (c : R → A)
    (C : ArithmeticCircuit σ R) : A :=
  C.evalGate v c C.output.val C.output.isLt

/-- The formal multivariate polynomial in `MvPolynomial σ R` computed by `C`. -/
noncomputable def toMvPolynomial {σ R : Type*} [CommSemiring R]
    (C : ArithmeticCircuit σ R) : MvPolynomial σ R :=
  C.eval MvPolynomial.X MvPolynomial.C

/-- Circuit gate evaluation commutes with semiring homomorphisms. -/
theorem evalGate_map {σ R A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    (v : σ → A) (c : R → A) (C : ArithmeticCircuit σ R) (k : ℕ) (hk : k < C.numGates) :
    φ (C.evalGate v c k hk) = C.evalGate (φ ∘ v) (φ ∘ c) k hk := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [evalGate_eq, evalGate_eq]
    cases hg : C.gates ⟨k, hk⟩ with
    | input x => rfl
    | const r => rfl
    | add i j =>
      simp only [map_add, ih i.val i.isLt (lt_trans i.isLt hk),
        ih j.val j.isLt (lt_trans j.isLt hk)]
    | mul i j =>
      simp only [map_mul, ih i.val i.isLt (lt_trans i.isLt hk),
        ih j.val j.isLt (lt_trans j.isLt hk)]

/-- Circuit evaluation commutes with semiring homomorphisms. -/
theorem eval_map {σ R A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    (v : σ → A) (c : R → A) (C : ArithmeticCircuit σ R) :
    φ (C.eval v c) = C.eval (φ ∘ v) (φ ∘ c) :=
  C.evalGate_map φ v c C.output.val C.output.isLt

/-- Evaluating the formal polynomial `C.toMvPolynomial` at `v` agrees with evaluating `C` at `v`. -/
theorem eval_toMvPolynomial {σ R : Type*} [CommSemiring R]
    (C : ArithmeticCircuit σ R) (v : σ → R) :
    MvPolynomial.eval v C.toMvPolynomial = C.eval v id := by
  have hv : (MvPolynomial.eval v ∘ MvPolynomial.X) = v := funext MvPolynomial.eval_X
  have hc : (MvPolynomial.eval v ∘ MvPolynomial.C) = id := funext MvPolynomial.eval_C
  rw [toMvPolynomial, C.eval_map (MvPolynomial.eval v), hv, hc]

/-- A 1-gate circuit computing a constant `r : R`. -/
def const {σ R : Type*} (r : R) : ArithmeticCircuit σ R where
  numGates := 1
  gates _ := .const r
  output := ⟨0, Nat.zero_lt_one⟩

@[simp]
theorem toMvPolynomial_const {σ R : Type*} [CommSemiring R] (r : R) :
    (ArithmeticCircuit.const (σ := σ) r).toMvPolynomial = MvPolynomial.C r := by
  rw [toMvPolynomial, eval, evalGate_eq]
  rfl

/-- A 1-gate circuit computing an input indeterminate `X x`. -/
def input {σ R : Type*} (x : σ) : ArithmeticCircuit σ R where
  numGates := 1
  gates _ := .input x
  output := ⟨0, Nat.zero_lt_one⟩

@[simp]
theorem toMvPolynomial_input {σ R : Type*} [CommSemiring R] (x : σ) :
    (ArithmeticCircuit.input (R := R) x).toMvPolynomial = MvPolynomial.X x := by
  rw [toMvPolynomial, eval, evalGate_eq]
  rfl

/-- Gate `j` of the repeated-squaring circuit: input `0` at `j = 0`, and squaring gate `j - 1`
for `j > 0`. -/
def repeatedSquaringGate (R : Type*) : (j : ℕ) → Gate ℕ R j
  | 0 => .input 0
  | m + 1 => .mul ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩

/-- A `(k + 1)`-gate repeated-squaring circuit computing $X_0^{2^k}$, demonstrating gate sharing
(unrestricted fan-out) and exponential degree growth in linear circuit size. -/
def repeatedSquaring (R : Type*) (k : ℕ) : ArithmeticCircuit ℕ R where
  numGates := k + 1
  gates g := repeatedSquaringGate R g.1
  output := ⟨k, Nat.lt_succ_self k⟩

theorem evalGate_repeatedSquaring {R : Type*} [CommSemiring R] (k j : ℕ)
    (hj : j < (repeatedSquaring R k).numGates) :
    (repeatedSquaring R k).evalGate MvPolynomial.X MvPolynomial.C j hj =
      (MvPolynomial.X 0 : MvPolynomial ℕ R) ^ (2 ^ j) := by
  induction j with
  | zero =>
    rw [evalGate_eq]
    change (MvPolynomial.X 0 : MvPolynomial ℕ R) = _
    simp
  | succ m ih =>
    have hm : m < (repeatedSquaring R k).numGates := Nat.lt_of_succ_lt hj
    rw [evalGate_eq]
    change (repeatedSquaring R k).evalGate MvPolynomial.X MvPolynomial.C m hm *
        (repeatedSquaring R k).evalGate MvPolynomial.X MvPolynomial.C m hm = _
    rw [ih hm, pow_succ, pow_mul, sq]

theorem toMvPolynomial_repeatedSquaring {R : Type*} [CommSemiring R] (k : ℕ) :
    (repeatedSquaring R k).toMvPolynomial = (MvPolynomial.X 0 : MvPolynomial ℕ R) ^ (2 ^ k) :=
  evalGate_repeatedSquaring k k (Nat.lt_succ_self k)

end ArithmeticCircuit

/- ## Polynomial families and Valiant's classes VP and VNP -/

/-- A family of multivariate polynomials over `K` indexed by `ℕ`, with indeterminates in `ℕ`. -/
abbrev PolynomialFamily (K : Type*) [CommSemiring K] := ℕ → MvPolynomial ℕ K

/-- An algebraic complexity class over `K` is a set of polynomial families over `K`. -/
abbrev AlgebraicComplexityClass (K : Type*) [CommSemiring K] := Set (PolynomialFamily K)

/-- A polynomial family `(f n)` over `K` is a **$p$-family** if there is a polynomial
$p \in \mathbb{N}[T]$ such that for every $n$, $f_n \in K[X_0, \dots, X_{p(n)-1}]$ and
$\deg(f_n) \le p(n)$. -/
def IsPFamily {K : Type*} [CommSemiring K] (f : PolynomialFamily K) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n,
    (f n).vars ⊆ Finset.range (p.eval n) ∧ (f n).totalDegree ≤ p.eval n

/-- Valiant's complexity class **$\mathsf{VP}_K$**: the set of $p$-families $(f_n)$ over $K$
computable by division-free arithmetic circuits of polynomially bounded size. -/
def VP (K : Type*) [Field K] : AlgebraicComplexityClass K :=
  { f | IsPFamily f ∧
    ∃ p : Polynomial ℕ, ∀ n,
      ∃ C : ArithmeticCircuit ℕ K, C.numGates ≤ p.eval n ∧ C.toMvPolynomial = f n }

/-- Auxiliary substitution used to define $\mathsf{VNP}_K$: preserves the first `v` variables
$X_0, \dots, X_{v-1}$, substitutes the Boolean assignment $e \in \{0, 1\}^m$ into
$X_v, \dots, X_{v+m-1}$, and sends all higher variables to $0$. -/
noncomputable def vnpSubst {K : Type*} [CommSemiring K] (v m : ℕ) (e : Fin m → Bool) :
    ℕ → MvPolynomial ℕ K :=
  fun i =>
    if i < v then MvPolynomial.X i
    else if h : i - v < m then if e ⟨i - v, h⟩ then 1 else 0
    else 0

/-- Valiant's complexity class **$\mathsf{VNP}_K$**: the set of $p$-definable polynomial families
$(f_n)$ over $K$, i.e., those admitting polynomially bounded functions $v, m : \mathbb{N} \to
\mathbb{N}$ and a family $(g_n) \in \mathsf{VP}_K$ with $g_n \in K[X_0, \dots, X_{v(n)+m(n)-1}]$
such that
$$f_n(X_0, \dots, X_{v(n)-1}) = \sum_{e \in \{0, 1\}^{m(n)}}
  g_n(X_0, \dots, X_{v(n)-1}, e_0, \dots, e_{m(n)-1}).$$ -/
def VNP (K : Type*) [Field K] : AlgebraicComplexityClass K :=
  { f | ∃ (v m : ℕ → ℕ) (p : Polynomial ℕ) (g : PolynomialFamily K),
      g ∈ VP K ∧
      (∀ n, v n ≤ p.eval n) ∧
      (∀ n, m n ≤ p.eval n) ∧
      (∀ n, (g n).vars ⊆ Finset.range (v n + m n)) ∧
      ∀ n, f n = ∑ e : Fin (m n) → Bool, MvPolynomial.bind₁ (vnpSubst (v n) (m n) e) (g n) }

private lemma mem_vars_X {K : Type*} [CommSemiring K] {i x : ℕ}
    (hx : x ∈ (MvPolynomial.X i : MvPolynomial ℕ K).vars) : x = i := by
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset] at hx
  exact Multiset.mem_singleton.mp (Multiset.subset_of_le (MvPolynomial.degrees_X' i) hx)

private lemma totalDegree_X_le_one {K : Type*} [CommSemiring K] (i : ℕ) :
    (MvPolynomial.X i : MvPolynomial ℕ K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have hzero : (MvPolynomial.X i : MvPolynomial ℕ K) = 0 := Subsingleton.elim _ _
    simp [hzero]
  · simp [MvPolynomial.totalDegree_X]

private lemma vars_vnpSubst_subset {K : Type*} [CommSemiring K] (v m : ℕ) (e : Fin m → Bool)
    (i : ℕ) : (vnpSubst (K := K) v m e i).vars ⊆ Finset.range v := by
  unfold vnpSubst
  split_ifs with h1 h2 h3
  · intro x hx
    rw [Finset.mem_range, mem_vars_X hx]
    exact h1
  · simp
  · simp
  · simp

private lemma totalDegree_vnpSubst_le_one {K : Type*} [CommSemiring K] (v m : ℕ)
    (e : Fin m → Bool) (i : ℕ) : (vnpSubst (K := K) v m e i).totalDegree ≤ 1 := by
  unfold vnpSubst
  split_ifs
  · exact totalDegree_X_le_one i
  · simp
  · simp
  · simp

/-- Applying `vnpSubst v m e` maps any polynomial into $K[X_0, \dots, X_{v-1}]$. -/
theorem vars_bind₁_vnpSubst_subset {K : Type*} [CommSemiring K] (v m : ℕ) (e : Fin m → Bool)
    (q : MvPolynomial ℕ K) :
    (MvPolynomial.bind₁ (vnpSubst v m e) q).vars ⊆ Finset.range v := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add]
    exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hp hq)
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.bind₁_X_right]
    exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp (vars_vnpSubst_subset v m e i))

/-- Applying `vnpSubst v m e` never increases total degree. -/
theorem totalDegree_bind₁_vnpSubst_le {K : Type*} [CommSemiring K] (v m : ℕ) (e : Fin m → Bool)
    (q : MvPolynomial ℕ K) :
    (MvPolynomial.bind₁ (vnpSubst v m e) q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum q, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  have hmul :
      (MvPolynomial.C (MvPolynomial.coeff d q) *
        ∏ i ∈ d.support, vnpSubst (K := K) v m e i ^ d i).totalDegree ≤
      (∏ i ∈ d.support, vnpSubst (K := K) v m e i ^ d i).totalDegree := by
    calc (MvPolynomial.C (MvPolynomial.coeff d q) *
            ∏ i ∈ d.support, vnpSubst (K := K) v m e i ^ d i).totalDegree
        ≤ (MvPolynomial.C (MvPolynomial.coeff d q) : MvPolynomial ℕ K).totalDegree +
            (∏ i ∈ d.support, vnpSubst (K := K) v m e i ^ d i).totalDegree :=
          MvPolynomial.totalDegree_mul (MvPolynomial.C (MvPolynomial.coeff d q)) _
      _ = (∏ i ∈ d.support, vnpSubst (K := K) v m e i ^ d i).totalDegree := by simp
  refine hmul.trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum : (∑ i ∈ d.support, (vnpSubst (K := K) v m e i ^ d i).totalDegree) ≤
      d.sum fun _ k => k := by
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (vnpSubst (K := K) v m e i ^ d i).totalDegree
        ≤ d i * (vnpSubst (K := K) v m e i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (totalDegree_vnpSubst_le_one v m e i)
      _ = d i := Nat.mul_one _
  exact hsum.trans (MvPolynomial.le_totalDegree hd)

/-- Every polynomial family in $\mathsf{VP}_K$ is a $p$-family. -/
theorem vp_subset_isPFamily {K : Type*} [Field K] {f : PolynomialFamily K} (hf : f ∈ VP K) :
    IsPFamily f :=
  hf.1

/-- Every polynomial family in $\mathsf{VNP}_K$ is a $p$-family. -/
theorem vnp_subset_isPFamily {K : Type*} [Field K] {f : PolynomialFamily K} (hf : f ∈ VNP K) :
    IsPFamily f := by
  rcases hf with ⟨v, m, p, g, hg, hv, _, _, hfg⟩
  rcases hg.1 with ⟨q, hq⟩
  refine ⟨p + q, fun n => ⟨?_, ?_⟩⟩
  · rw [hfg n]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    refine Finset.biUnion_subset.mpr fun e _ => ?_
    refine (vars_bind₁_vnpSubst_subset (v n) (m n) e (g n)).trans ?_
    exact Finset.range_mono ((hv n).trans (by simp [Polynomial.eval_add]))
  · rw [hfg n]
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    exact (totalDegree_bind₁_vnpSubst_le (v n) (m n) e (g n)).trans
      ((hq n).2.trans (by simp [Polynomial.eval_add]))

/-- Every polynomial family in $\mathsf{VP}_K$ belongs to $\mathsf{VNP}_K$. -/
theorem mem_VNP_of_mem_VP {K : Type*} [Field K] {f : PolynomialFamily K} (hf : f ∈ VP K) :
    f ∈ VNP K := by
  rcases hf.1 with ⟨p, hp⟩
  refine ⟨fun n => p.eval n, fun _ => 0, p, f, hf, fun _ => le_rfl, fun _ => Nat.zero_le _,
    fun n => by simpa using (hp n).1, fun n => ?_⟩
  rw [Fintype.sum_unique]
  have hid : MvPolynomial.bind₁ (vnpSubst (K := K) (p.eval n) 0 default) (f n) =
      (AlgHom.id K (MvPolynomial ℕ K)) (f n) := by
    refine MvPolynomial.hom_congr_vars ?_ ?_ rfl
    · ext r
      simp
    · intro i hi _
      have hilt : i < p.eval n := Finset.mem_range.mp ((hp n).1 hi)
      simp [vnpSubst, hilt]
  exact hid.symm

/-- Inclusion $\mathsf{VP}_K \subseteq \mathsf{VNP}_K$ for every field $K$. -/
theorem vp_subset_vnp (K : Type*) [Field K] : VP K ⊆ VNP K :=
  fun _ => mem_VNP_of_mem_VP

/- ## Canonical determinant and permanent families -/

/-- The generic $n \times n$ matrix of indeterminates $X_{i \cdot n + j}$ in `MvPolynomial ℕ K`. -/
noncomputable def genericMatrix (K : Type*) [CommSemiring K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial ℕ K) :=
  fun i j => MvPolynomial.X (i.val * n + j.val)

/-- The **permanent polynomial family** $(\operatorname{perm}_n)_{n \in \mathbb{N}}$ over `K`,
where $\operatorname{perm}_n = \sum_{\sigma \in S_n} \prod_{i=0}^{n-1} X_{\sigma(i)\cdot n + i}$. -/
noncomputable def permanentFamily (K : Type*) [CommSemiring K] : PolynomialFamily K :=
  fun n => Matrix.permanent (genericMatrix K n)

/-- The **determinant polynomial family** $(\det_n)_{n \in \mathbb{N}}$ over `K`,
where $\det_n = \sum_{\sigma \in S_n} \operatorname{sgn}(\sigma) \prod_{i=0}^{n-1}
X_{\sigma(i)\cdot n + i}$. -/
noncomputable def determinantFamily (K : Type*) [CommRing K] : PolynomialFamily K :=
  fun n => Matrix.det (genericMatrix K n)

@[simp]
theorem permanentFamily_zero (K : Type*) [CommSemiring K] :
    permanentFamily K 0 = 1 :=
  Matrix.permanent_isEmpty

@[simp]
theorem determinantFamily_zero (K : Type*) [CommRing K] :
    determinantFamily K 0 = 1 :=
  Matrix.det_isEmpty

@[simp]
theorem permanentFamily_one (K : Type*) [CommSemiring K] :
    permanentFamily K 1 = MvPolynomial.X 0 := by
  simp [permanentFamily, genericMatrix]

@[simp]
theorem determinantFamily_one (K : Type*) [CommRing K] :
    determinantFamily K 1 = MvPolynomial.X 0 := by
  simp [determinantFamily, genericMatrix]

theorem permanentFamily_two (K : Type*) [CommSemiring K] :
    permanentFamily K 2 =
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [permanentFamily, Matrix.permanent, huniv,
    Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide)]
  simp [genericMatrix, Fin.prod_univ_two, mul_comm]

theorem determinantFamily_two (K : Type*) [CommRing K] :
    determinantFamily K 2 =
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 := by
  simp [determinantFamily, genericMatrix, Matrix.det_fin_two]

private lemma index_lt_sq {n : ℕ} (i j : Fin n) : i.val * n + j.val < n * n := by
  calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n i.isLt

/-- The permanent family is a $p$-family (at most $n^2$ variables and degree at most $n$). -/
theorem permanentFamily_isPFamily (K : Type*) [CommSemiring K] :
    IsPFamily (permanentFamily K) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X, fun n => ⟨?_, ?_⟩⟩
  · rw [permanentFamily, Matrix.permanent]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    refine Finset.biUnion_subset.mpr fun σ _ => ?_
    refine (MvPolynomial.vars_prod (s := Finset.univ)
      (f := fun i : Fin n => genericMatrix K n (σ i) i)).trans ?_
    refine Finset.biUnion_subset.mpr fun i _ => ?_
    intro x hx
    rw [Finset.mem_range, mem_vars_X hx, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, sq]
    exact lt_of_lt_of_le (index_lt_sq (σ i) i) (Nat.le_add_right _ _)
  · rw [permanentFamily, Matrix.permanent]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    have hdeg : (∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree ≤ n :=
      calc (∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree
          ≤ ∑ i : Fin n, (genericMatrix K n (σ i) i).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le_one _
        _ = n := by simp
    exact hdeg.trans (by simp [Polynomial.eval_add])

/-- The determinant family is a $p$-family (at most $n^2$ variables and degree at most $n$). -/
theorem determinantFamily_isPFamily (K : Type*) [CommRing K] :
    IsPFamily (determinantFamily K) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X, fun n => ⟨?_, ?_⟩⟩
  · rw [determinantFamily, Matrix.det_apply]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    refine Finset.biUnion_subset.mpr fun σ _ => ?_
    have hsmul :
        (Equiv.Perm.sign σ • ∏ i : Fin n, genericMatrix K n (σ i) i).vars ⊆
          (∏ i : Fin n, genericMatrix K n (σ i) i).vars := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h =>
        rw [h, Units.neg_smul, one_smul, ← neg_one_mul, ← map_one MvPolynomial.C,
          ← map_neg MvPolynomial.C]
        exact (MvPolynomial.vars_mul _ _).trans (by rw [MvPolynomial.vars_C, Finset.empty_union])
    refine hsmul.trans ((MvPolynomial.vars_prod (s := Finset.univ)
      (f := fun i : Fin n => genericMatrix K n (σ i) i)).trans ?_)
    refine Finset.biUnion_subset.mpr fun i _ => ?_
    intro x hx
    rw [Finset.mem_range, mem_vars_X hx, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, sq]
    exact lt_of_lt_of_le (index_lt_sq (σ i) i) (Nat.le_add_right _ _)
  · rw [determinantFamily, Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    have hsmul :
        (Equiv.Perm.sign σ • ∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree ≤
          (∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h =>
        rw [h, Units.neg_smul, one_smul, ← neg_one_mul, ← map_one MvPolynomial.C,
          ← map_neg MvPolynomial.C]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add])
    have hdeg : (Equiv.Perm.sign σ • ∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree ≤ n :=
      calc (Equiv.Perm.sign σ • ∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree
          ≤ (∏ i : Fin n, genericMatrix K n (σ i) i).totalDegree := hsmul
        _ ≤ ∑ i : Fin n, (genericMatrix K n (σ i) i).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le_one _
        _ = n := by simp
    exact hdeg.trans (by simp [Polynomial.eval_add])

/-- Over a commutative ring of characteristic $2$, the permanent and determinant polynomial
families coincide. -/
theorem permanentFamily_eq_determinantFamily_of_two_eq_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) :
    permanentFamily K = determinantFamily K := by
  have hneg : ∀ x : MvPolynomial ℕ K, -x = x := by
    intro x
    have h2p : (2 : MvPolynomial ℕ K) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2, h2, map_zero]
    have hsum : x + x = 0 := by
      rw [← two_mul, h2p, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr hsum
  funext n
  rw [permanentFamily, determinantFamily, Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
  | inl h => simp [h]
  | inr h => simp [h, hneg]

/-- Gate specification for the explicit 7-gate circuit computing the $2 \times 2$ permanent. -/
def permanentTwoGate (K : Type*) : (k : ℕ) → ArithmeticCircuit.Gate ℕ K k
  | 0 => .input 0
  | 1 => .input 1
  | 2 => .input 2
  | 3 => .input 3
  | 4 => .mul ⟨0, by decide⟩ ⟨3, by decide⟩
  | 5 => .mul ⟨1, by decide⟩ ⟨2, by decide⟩
  | _ + 6 => .add ⟨4, by omega⟩ ⟨5, by omega⟩

/-- An explicit 7-gate arithmetic circuit computing the $2 \times 2$ permanent
$X_0 X_3 + X_1 X_2$. -/
def permanentTwoCircuit (K : Type*) : ArithmeticCircuit ℕ K where
  numGates := 7
  gates k := permanentTwoGate K k.val
  output := ⟨6, by decide⟩

theorem toMvPolynomial_permanentTwoCircuit (K : Type*) [CommSemiring K] :
    (permanentTwoCircuit K).toMvPolynomial = permanentFamily K 2 := by
  have h0 : 0 < (permanentTwoCircuit K).numGates := by show 0 < 7; decide
  have h1 : 1 < (permanentTwoCircuit K).numGates := by show 1 < 7; decide
  have h2 : 2 < (permanentTwoCircuit K).numGates := by show 2 < 7; decide
  have h3 : 3 < (permanentTwoCircuit K).numGates := by show 3 < 7; decide
  have h4 : 4 < (permanentTwoCircuit K).numGates := by show 4 < 7; decide
  have h5 : 5 < (permanentTwoCircuit K).numGates := by show 5 < 7; decide
  rw [permanentFamily_two, ArithmeticCircuit.toMvPolynomial, ArithmeticCircuit.eval]
  rw [ArithmeticCircuit.evalGate_eq]
  change (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 4 h4 +
      (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 5 h5 = _
  rw [ArithmeticCircuit.evalGate_eq, ArithmeticCircuit.evalGate_eq]
  change (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 0 h0 *
      (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 3 h3 +
      (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 1 h1 *
      (permanentTwoCircuit K).evalGate MvPolynomial.X MvPolynomial.C 2 h2 = _
  rw [ArithmeticCircuit.evalGate_eq, ArithmeticCircuit.evalGate_eq,
    ArithmeticCircuit.evalGate_eq, ArithmeticCircuit.evalGate_eq]
  rfl

end ComplexityTheory
