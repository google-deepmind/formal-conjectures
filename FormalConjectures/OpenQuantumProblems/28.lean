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
# Open Quantum Problem 28: Local equivalence of graph states

**Problem:** Decide whether two graph states that can be mapped into each other by a local unitary
can also be mapped into each other by a local unitary from the Clifford group (the LU–LC
conjecture).

Given a finite simple graph $G = (V, E)$ on $n$ vertices, the associated $n$-qubit *graph state*
$|G\rangle \in (\mathbb{C}^2)^{\otimes n}$ has computational basis amplitudes
$$|G\rangle_x = \frac{1}{\sqrt{2}^n} (-1)^{\sum_{\{u, v\} \in E(G)} x_u x_v},
\qquad x \in \{0, 1\}^n,$$
equivalently characterized as the unique joint $+1$ eigenstate of the commuting stabilizer
generators $K_v = X_v \prod_{u \in N_G(v)} Z_u$ for $v \in V$ [Sc04, HEB04].

Two graph states $|G\rangle$ and $|H\rangle$ are *locally unitarily equivalent* (LU-equivalent) if
there exist single-qubit unitaries $U_1, \dots, U_n \in U(2)$ and a global phase $c \in \mathbb{C}$
with $|c| = 1$ such that $|H\rangle = c (U_1 \otimes \dots \otimes U_n) |G\rangle$. They are
*locally Clifford equivalent* (LC-equivalent) if the same holds with each $U_i$ belonging to the
single-qubit Clifford group $\mathcal{C}_1$, the normalizer of the single-qubit Pauli group in
$U(2)$. Van den Nest, Dehaene and De Moor [VDD04] proved that $|G\rangle$ and $|H\rangle$ are
LC-equivalent if and only if $G$ and $H$ are related by a finite sequence of local complementations.

**Resolution:** The answer is **no**. Following the reduction of Gross and Van den Nest [GV08] to
diagonal local unitaries and quadratic forms over $\mathbb{F}_2$, Ji, Chen, Wei and Ying [JCWY10]
disproved the LU–LC conjecture by constructing an explicit $27$-qubit counterexample: two
$27$-vertex graph states that are LU-equivalent but not LC-equivalent. On the positive side, LU and
LC equivalence coincide for all graph states on at most $8$ qubits [HEB04, CLMP09a, CLMP09b], as
well as for several structured families such as GHZ / star-graph states and $\mathrm{GL}(4)$-linear
stabilizer codes [VDD05].

*References:*
- Open Quantum Problems, Problem 28:
  <https://oqp.iqoqi.oeaw.ac.at/local-equivalence-of-graph-states>
- Formal Conjectures issue #3445:
  <https://github.com/google-deepmind/formal-conjectures/issues/3445>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [Sc04] D.-M. Schlingemann, *Cluster states, graphs and algorithms*,
  Quantum Inf. Comput. 4, 287–324 (2004),
  [arXiv:quant-ph/0305170](https://arxiv.org/abs/quant-ph/0305170).
- [HEB04] M. Hein, J. Eisert and H. J. Briegel, *Multi-party entanglement in graph states*,
  Phys. Rev. A 69, 062311 (2004),
  [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130).
- [VDD04] M. Van den Nest, J. Dehaene and B. De Moor,
  *Graphical description of the action of local Clifford transformations on graph states*,
  Phys. Rev. A 69, 022316 (2004),
  [arXiv:quant-ph/0308151](https://arxiv.org/abs/quant-ph/0308151).
- [VDD05] M. Van den Nest, J. Dehaene and B. De Moor,
  *On local unitary versus local Clifford equivalence of stabilizer states*,
  Phys. Rev. A 71, 062323 (2005),
  [arXiv:quant-ph/0411115](https://arxiv.org/abs/quant-ph/0411115).
- [GV08] D. Gross and M. Van den Nest,
  *The LU-LC conjecture, diagonal local operations and quadratic forms over GF(2)*,
  Quantum Inf. Comput. 8, 263–281 (2008),
  [arXiv:0707.4000](https://arxiv.org/abs/0707.4000).
- [JCWY10] Z. Ji, J. Chen, Z. Wei and M. Ying, *The LU-LC conjecture is false*,
  Quantum Inf. Comput. 10, 97–108 (2010),
  [arXiv:0709.1266](https://arxiv.org/abs/0709.1266).
- [CLMP09a] A. Cabello, A. J. López-Tarrida, P. Moreno and J. R. Portillo,
  *Entanglement in eight-qubit graph states*, Phys. Lett. A 373, 2219–2225 (2009),
  [arXiv:0812.4625](https://arxiv.org/abs/0812.4625).
- [CLMP09b] A. Cabello, A. J. López-Tarrida, P. Moreno and J. R. Portillo,
  *Compact set of invariants characterizing graph states of up to eight qubits*,
  Phys. Rev. A 80, 012102 (2009),
  [arXiv:0904.3551](https://arxiv.org/abs/0904.3551).
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem28

/-- A state vector in the $n$-qubit computational basis $(\mathbb{C}^2)^{\otimes n}$,
indexed by bitstrings $x : \operatorname{Fin} n \to \operatorname{Fin} 2$. -/
abbrev QubitState (n : ℕ) := (Fin n → Fin 2) → ℂ

/-- The number of undirected edges $\{u, v\}$ of $G$ whose endpoints both take value $1$ in $x$,
counted via ordered pairs $u < v$ to avoid double counting. -/
noncomputable def activeEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin 2) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ x p.1 = 1 ∧ x p.2 = 1).card

/-- The $n$-qubit graph state $|G\rangle$ associated to a simple graph $G$ on $\operatorname{Fin} n$:
$$|G\rangle_x = \frac{1}{\sqrt{2}^n} (-1)^{\sum_{\{u, v\} \in E(G)} x_u x_v}.$$ -/
noncomputable def graphState {n : ℕ} (G : SimpleGraph (Fin n)) : QubitState n :=
  fun x => ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ activeEdgeCount G x

/-- The action of a tensor product of single-qubit operators $M_1 \otimes \dots \otimes M_n$ on an
$n$-qubit state vector $\psi$. -/
def localOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitState n) : QubitState n :=
  fun x => ∑ y : Fin n → Fin 2, (∏ i : Fin n, M i (x i) (y i)) * ψ y

/-- The $2 \times 2$ identity matrix $I$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli $Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli $Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The four single-qubit Pauli matrices $\{I, X, Y, Z\}$. -/
def pauliMatrices : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {pauliI, pauliX, pauliY, pauliZ}

/-- The single-qubit Pauli group $\mathcal{P}_1 = \{\pm 1, \pm i\} \cdot \{I, X, Y, Z\}$. -/
def pauliGroup : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {M | ∃ (α : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
    α ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧ P ∈ pauliMatrices ∧ M = α • P}

/-- The single-qubit Clifford group $\mathcal{C}_1$, consisting of all $2 \times 2$ unitary
matrices that normalize the single-qubit Pauli group $\mathcal{P}_1$ under conjugation. -/
def SingleQubitClifford : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {U | U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ∀ P ∈ pauliGroup, U * P * star U ∈ pauliGroup}

/-- The Hadamard gate $H = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]

/-- The phase gate $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$. -/
def phaseGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- The $T$ gate $T = \begin{pmatrix} 1 & 0 \\ 0 & e^{i\pi/4} \end{pmatrix}$. -/
noncomputable def tGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * Real.pi / 4)]

/-- Two graph states $|G\rangle$ and $|H\rangle$ are *locally unitarily equivalent* (LU-equivalent)
if there exist single-qubit unitaries $U_1, \dots, U_n \in U(2)$ and a unit-modulus global phase
$c \in \mathbb{C}$ such that $|H\rangle = c (U_1 \otimes \dots \otimes U_n) |G\rangle$. -/
def LUEquiv {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ (c : ℂ) (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    ‖c‖ = 1 ∧ (∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    graphState H = c • localOp U (graphState G)

/-- Two graph states $|G\rangle$ and $|H\rangle$ are *locally Clifford equivalent* (LC-equivalent)
if there exist single-qubit Clifford unitaries $U_1, \dots, U_n \in \mathcal{C}_1$ and a
unit-modulus global phase $c \in \mathbb{C}$ such that
$|H\rangle = c (U_1 \otimes \dots \otimes U_n) |G\rangle$. -/
def LCEquiv {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ (c : ℂ) (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    ‖c‖ = 1 ∧ (∀ i, U i ∈ SingleQubitClifford) ∧
    graphState H = c • localOp U (graphState G)

/-- The stabilizer generator $K_v = X_v \prod_{u \in N_G(v)} Z_u$ associated to a vertex $v$ of a
simple graph $G$, represented as a family of single-qubit Pauli operators. -/
noncomputable def stabilizerGen {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  letI := Classical.decRel G.Adj
  fun i => if i = v then pauliX else if G.Adj v i then pauliZ else pauliI

/-- Local complementation $\tau_v(G)$ of a simple graph $G$ at a vertex $v$: replaces the induced
subgraph on the neighborhood $N_G(v)$ by its complement while keeping all other edges unchanged. -/
def localComplement {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ ((G.Adj v u ∧ G.Adj v w ∧ ¬ G.Adj u w) ∨
    (¬ (G.Adj v u ∧ G.Adj v w) ∧ G.Adj u w))
  symm := ⟨fun u w h => by
    rcases h with ⟨hne, ⟨hvu, hvw, hnot⟩ | ⟨hnot, huw⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hvw, hvu, fun h => hnot h.symm⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩, huw.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two simple graphs are equivalent under local complementations if one can be obtained from the
other by a finite sequence of local complementations $\tau_v$. -/
def LocalComplementEquiv {V : Type*} (G H : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fun G₁ G₂ => ∃ v, G₂ = localComplement G₁ v) G H

/- ### Basic API and sanity tests -/

@[category API, AMS 15 81]
theorem localOp_one {n : ℕ} (ψ : QubitState n) :
    localOp (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ψ = ψ := by
  ext x
  simp only [localOp, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hyx (funext h).symm
    have h0 : ∏ j : Fin n, (if x j = y j then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [h0]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

@[category API, AMS 15 81]
theorem localOp_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitState n) :
    localOp (fun i => A i * B i) ψ = localOp A (localOp B ψ) := by
  ext x
  simp only [localOp, Matrix.mul_apply, Fintype.prod_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

@[category API, AMS 15 81]
theorem localOp_smul {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (ψ : QubitState n) :
    localOp M (c • ψ) = c • localOp M ψ := by
  ext x
  simp only [localOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

@[category API, AMS 15 81]
theorem graphState_norm_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ x : Fin n → Fin 2, ‖graphState G x‖ ^ 2 = 1 := by
  have hterm : ∀ x : Fin n → Fin 2, ‖graphState G x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [graphState, norm_mul, norm_inv, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have hsqrt : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [hsqrt, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (pow_ne_zero n (by norm_num))

@[category test, AMS 5 15 81]
theorem graphState_bot {n : ℕ} (x : Fin n → Fin 2) :
    graphState (⊥ : SimpleGraph (Fin n)) x = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ := by
  simp [graphState, activeEdgeCount]

@[category test, AMS 5 15 81]
theorem graphState_top_two :
    graphState (⊤ : SimpleGraph (Fin 2)) ![0, 0] = (2 : ℂ)⁻¹ ∧
    graphState (⊤ : SimpleGraph (Fin 2)) ![0, 1] = (2 : ℂ)⁻¹ ∧
    graphState (⊤ : SimpleGraph (Fin 2)) ![1, 0] = (2 : ℂ)⁻¹ ∧
    graphState (⊤ : SimpleGraph (Fin 2)) ![1, 1] = -(2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h00 : activeEdgeCount (⊤ : SimpleGraph (Fin 2)) ![0, 0] = 0 := by
    unfold activeEdgeCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have h01 : activeEdgeCount (⊤ : SimpleGraph (Fin 2)) ![0, 1] = 0 := by
    unfold activeEdgeCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have h10 : activeEdgeCount (⊤ : SimpleGraph (Fin 2)) ![1, 0] = 0 := by
    unfold activeEdgeCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  have h11 : activeEdgeCount (⊤ : SimpleGraph (Fin 2)) ![1, 1] = 1 := by
    unfold activeEdgeCount
    refine Finset.card_eq_one.mpr ⟨(0, 1), ?_⟩
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  simp [graphState, hsq, h00, h01, h10, h11]

/-- Every graph state $|G\rangle$ is a $+1$ eigenstate of each stabilizer generator
$K_v = X_v \prod_{u \in N_G(v)} Z_u$. -/
@[category API, AMS 5 15 81]
theorem localOp_stabilizerGen_graphState {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    localOp (stabilizerGen G v) (graphState G) = graphState G := by
  classical
  ext x
  let x' : Fin n → Fin 2 := Function.update x v (x v + 1)
  have hx'_self : x' v = x v + 1 := Function.update_self v _ x
  have hx'_ne : ∀ i, i ≠ v → x' i = x i := fun i hi => Function.update_of_ne hi _ x
  have hprod_zero : ∀ y : Fin n → Fin 2, y ≠ x' →
      ∏ i : Fin n, stabilizerGen G v i (x i) (y i) = 0 := by
    intro y hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x' i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hiv : i = v
    · subst hiv
      simp only [stabilizerGen, ↓reduceIte, pauliX]
      rw [hx'_self] at hi
      generalize hxi : x i = a at hi ⊢
      generalize hyi : y i = b at hi ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    · rw [hx'_ne i hiv] at hi
      simp only [stabilizerGen, hiv, ↓reduceIte]
      generalize hxi : x i = a at hi ⊢
      generalize hyi : y i = b at hi ⊢
      split_ifs <;> simp only [pauliZ, pauliI, Matrix.one_apply] <;>
        fin_cases a <;> fin_cases b <;> simp_all
  rw [localOp, Finset.sum_eq_single x' (fun y _ hy => by rw [hprod_zero y hy, zero_mul])
    (fun h => (h (Finset.mem_univ x')).elim)]
  have hprod_x' : ∏ i : Fin n, stabilizerGen G v i (x i) (x' i) =
      (-1 : ℂ) ^ (Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1).card := by
    have hterm : ∀ i : Fin n, stabilizerGen G v i (x i) (x' i) =
        if G.Adj v i ∧ x i = 1 then (-1 : ℂ) else 1 := by
      intro i
      by_cases hiv : i = v
      · subst hiv
        simp only [stabilizerGen, ↓reduceIte, pauliX, G.loopless.irrefl, false_and, hx'_self]
        generalize hxi : x i = a
        fin_cases a <;> simp
      · simp only [stabilizerGen, hiv, ↓reduceIte, hx'_ne i hiv]
        by_cases hadj : G.Adj v i
        · simp only [hadj, ↓reduceIte, true_and, pauliZ]
          generalize hxi : x i = a
          fin_cases a <;> simp
        · simp only [hadj, ↓reduceIte, false_and, pauliI, Matrix.one_apply]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod_x', graphState, graphState]
  have hpar : ((Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1).card +
      activeEdgeCount G x') % 2 = activeEdgeCount G x % 2 := by
    let S (z : Fin n → Fin 2) := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ z p.1 = 1 ∧ z p.2 = 1
    let N := Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1
    have hact_x : activeEdgeCount G x = (S x).card := by
      unfold activeEdgeCount; congr! 1
    have hact_x' : activeEdgeCount G x' = (S x').card := by
      unfold activeEdgeCount; congr! 1
    rw [hact_x, hact_x']
    let S_no_v := (S x).filter fun p => p.1 ≠ v ∧ p.2 ≠ v
    let S_with_v (z : Fin n → Fin 2) := (S z).filter fun p => p.1 = v ∨ p.2 = v
    have hsplit : ∀ z, (S z).card =
        ((S z).filter fun p => p.1 ≠ v ∧ p.2 ≠ v).card + (S_with_v z).card := by
      intro z
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, S_with_v]
        tauto
      · rw [Finset.disjoint_filter]
        intro p _ h1 h2
        tauto
    have hno_eq : ((S x').filter fun p => p.1 ≠ v ∧ p.2 ≠ v) = S_no_v := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S_no_v]
      constructor
      · rintro ⟨⟨hlt, hadj, ha, hb⟩, hav, hbv⟩
        rw [hx'_ne a hav] at ha
        rw [hx'_ne b hbv] at hb
        exact ⟨⟨hlt, hadj, ha, hb⟩, hav, hbv⟩
      · rintro ⟨⟨hlt, hadj, ha, hb⟩, hav, hbv⟩
        rw [hx'_ne a hav, hx'_ne b hbv]
        exact ⟨⟨hlt, hadj, ha, hb⟩, hav, hbv⟩
    have hwith_card : ∀ z : Fin n → Fin 2, (∀ i, i ≠ v → z i = x i) →
        (S_with_v z).card = if z v = 1 then N.card else 0 := by
      intro z hz
      by_cases hzv : z v = 1
      · simp only [hzv, ↓reduceIte]
        let f : Fin n → Fin n × Fin n := fun u => if u < v then (u, v) else (v, u)
        have hEq : S_with_v z = N.image f := by
          ext ⟨a, b⟩
          simp only [S_with_v, S, N, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, f]
          constructor
          · rintro ⟨⟨hlt, hadj, ha, hb⟩, hav | hbv⟩
            · subst hav
              refine ⟨b, ⟨hadj, by rw [← hz b (ne_of_gt hlt)]; exact hb⟩, ?_⟩
              simp [not_lt.mpr (le_of_lt hlt)]
            · subst hbv
              refine ⟨a, ⟨hadj.symm, by rw [← hz a (ne_of_lt hlt)]; exact ha⟩, ?_⟩
              simp [hlt]
          · rintro ⟨u, ⟨hadj, hxu⟩, hfab⟩
            have huv : u ≠ v := fun h => G.loopless.irrefl v (h ▸ hadj)
            by_cases hlt : u < v
            · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hfab
              rcases hfab with ⟨rfl, rfl⟩
              exact ⟨⟨hlt, hadj.symm, by rw [hz u huv]; exact hxu, hzv⟩, Or.inr rfl⟩
            · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hfab
              rcases hfab with ⟨rfl, rfl⟩
              have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
              exact ⟨⟨hgt, hadj, hzv, by rw [hz u huv]; exact hxu⟩, Or.inl rfl⟩
        rw [hEq, Finset.card_image_of_injOn]
        intro u₁ h1 u₂ h2 heq
        simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hne1 : u₁ ≠ v := fun h => G.loopless.irrefl v (h ▸ h1.1)
        have hne2 : u₂ ≠ v := fun h => G.loopless.irrefl v (h ▸ h2.1)
        simp only [f] at heq
        split_ifs at heq with hlt1 hlt2 hlt2
        · exact (Prod.mk.inj heq).1
        · exact (hne1 (Prod.mk.inj heq).1).elim
        · exact (hne2 (Prod.mk.inj heq).1.symm).elim
        · exact (Prod.mk.inj heq).2
      · simp only [hzv, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ⟨a, b⟩ hp
        simp only [S_with_v, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2 with rfl | rfl
        · exact hzv hp.1.2.2.1
        · exact hzv hp.1.2.2.2
    change (N.card + (S x').card) % 2 = (S x).card % 2
    rw [hsplit x, hsplit x', hno_eq, hwith_card x (fun _ _ => rfl), hwith_card x' hx'_ne, hx'_self]
    change (N.card + (S_no_v.card + if x v + 1 = 1 then N.card else 0)) % 2 =
      (S_no_v.card + if x v = 1 then N.card else 0) % 2
    generalize hxv : x v = a
    fin_cases a <;> simp <;> omega
  have hpow : (-1 : ℂ) ^ (Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1).card *
      (-1 : ℂ) ^ activeEdgeCount G x' = (-1 : ℂ) ^ activeEdgeCount G x := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
  calc
    (-1 : ℂ) ^ (Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1).card *
        (((Real.sqrt 2 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ activeEdgeCount G x')
      = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ *
        ((-1 : ℂ) ^ (Finset.univ.filter fun u : Fin n => G.Adj v u ∧ x u = 1).card *
          (-1 : ℂ) ^ activeEdgeCount G x') := by ring
    _ = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * (-1 : ℂ) ^ activeEdgeCount G x := by rw [hpow]

@[category API, AMS 15 20 81]
theorem mem_pauliGroup_of_conj_pauliMatrices {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hI : U * pauliI * star U ∈ pauliGroup)
    (hX : U * pauliX * star U ∈ pauliGroup)
    (hY : U * pauliY * star U ∈ pauliGroup)
    (hZ : U * pauliZ * star U ∈ pauliGroup) :
    ∀ P ∈ pauliGroup, U * P * star U ∈ pauliGroup := by
  rintro P ⟨α, Q, hα, hQ, rfl⟩
  have hconj : U * Q * star U ∈ pauliGroup := by
    rcases hQ with rfl | rfl | rfl | rfl <;> assumption
  rcases hconj with ⟨β, R, hβ, hR, hEQ⟩
  refine ⟨α * β, R, ?_, hR, ?_⟩
  · rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl <;>
      simp [Complex.I_mul_I]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hEQ, smul_smul]

@[category test, AMS 15 20 81]
theorem pauliI_mem_singleQubitClifford : pauliI ∈ SingleQubitClifford :=
  ⟨by simp [pauliI], fun P hP => by simpa [pauliI] using hP⟩

@[category test, AMS 15 20 81]
theorem pauliX_mem_singleQubitClifford : pauliX ∈ SingleQubitClifford := by
  refine ⟨?_, mem_pauliGroup_of_conj_pauliMatrices ?_ ?_ ?_ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliI, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliI, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliX, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliY, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliZ, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[category test, AMS 15 20 81]
theorem pauliY_mem_singleQubitClifford : pauliY ∈ SingleQubitClifford := by
  refine ⟨?_, mem_pauliGroup_of_conj_pauliMatrices ?_ ?_ ?_ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliI, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliI, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliX, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliY, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliZ, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[category test, AMS 15 20 81]
theorem pauliZ_mem_singleQubitClifford : pauliZ ∈ SingleQubitClifford := by
  refine ⟨?_, mem_pauliGroup_of_conj_pauliMatrices ?_ ?_ ?_ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliI, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliI, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliX, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliY, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliZ, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[category test, AMS 15 20 81]
theorem hadamardGate_mem_singleQubitClifford : hadamardGate ∈ SingleQubitClifford := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, mem_pauliGroup_of_conj_pauliMatrices ?_ ?_ ?_ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardGate, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [hsq]; norm_num)
  · refine ⟨1, pauliI, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardGate, pauliI, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [hsq]; norm_num)
  · refine ⟨1, pauliZ, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardGate, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [hsq]; norm_num)
  · refine ⟨-1, pauliY, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardGate, pauliY, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [hsq]; ring)
  · refine ⟨1, pauliX, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardGate, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [hsq]; norm_num)

@[category test, AMS 15 20 81]
theorem phaseGate_mem_singleQubitClifford : phaseGate ∈ SingleQubitClifford := by
  refine ⟨?_, mem_pauliGroup_of_conj_pauliMatrices ?_ ?_ ?_ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [phaseGate, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliI, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseGate, pauliI, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliY, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseGate, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, pauliX, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseGate, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, pauliZ, by simp, by simp [pauliMatrices], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [phaseGate, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

@[category test, AMS 15 20 81]
theorem tGate_mem_unitaryGroup : tGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : Complex.exp (Complex.I * Real.pi / 4) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * ↑Real.pi / 4 + (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = 0 := by
      have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
      simp [h4]
      ring
    rw [h0, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tGate, Matrix.mul_apply, Fin.sum_univ_two, hstar]

/-- The $T$ gate is unitary but does not lie in the single-qubit Clifford group, witnessing that
$\mathcal{C}_1 \subsetneq U(2)$. -/
@[category test, AMS 15 20 81]
theorem tGate_notMem_singleQubitClifford : tGate ∉ SingleQubitClifford := by
  intro ⟨_, hnorm⟩
  have hX : pauliX ∈ pauliGroup := ⟨1, pauliX, by simp, by simp [pauliMatrices], by simp⟩
  rcases hnorm pauliX hX with ⟨α, Q, hα, hQ, hEQ⟩
  have h01 := congr_fun (congr_fun hEQ 0) 1
  simp only [tGate, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, star_zero] at h01
  rw [Complex.star_def] at h01
  set w : ℂ := (starRingEnd ℂ) (Complex.exp (Complex.I * ↑Real.pi / 4))
  have hval : w.re = Real.sqrt 2 / 2 ∧ w.im = -(Real.sqrt 2 / 2) := by
    have he : Complex.I * ↑Real.pi / 4 = ↑(Real.pi / 4) * Complex.I := by push_cast; ring
    simp only [w, Complex.conj_re, Complex.conj_im, he, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor <;> ring
  have hne0 : w.re ≠ 0 ∧ w.im ≠ 0 := by
    rw [hval.1, hval.2]
    exact ⟨by positivity, neg_ne_zero.mpr (by positivity)⟩
  have hre_or_im : w.re = 0 ∨ w.im = 0 := by
    rcases hQ with rfl | rfl | rfl | rfl <;>
      rcases hα with rfl | rfl | rfl | rfl <;>
      simp [pauliI, pauliX, pauliY, pauliZ] at h01 <;>
      simp [h01]
  exact hre_or_im.elim hne0.1 hne0.2

@[category API, AMS 15 20 81]
theorem SingleQubitClifford.mul_mem {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ SingleQubitClifford) (hV : V ∈ SingleQubitClifford) :
    U * V ∈ SingleQubitClifford := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    simp [star_mul, Matrix.mul_assoc]
  rw [this]
  exact hU.2 _ (hV.2 P hP)

@[category API, AMS 15 20 81]
theorem SingleQubitClifford.star_mem {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ SingleQubitClifford) : star U ∈ SingleQubitClifford := by
  classical
  have hstarU : star U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hU.1
  refine ⟨hstarU, fun Q hQ => ?_⟩
  have hfin : pauliGroup.Finite := by
    have hS : ({1, -1, Complex.I, -Complex.I} : Set ℂ).Finite := by simp
    have hP : pauliMatrices.Finite := by simp [pauliMatrices]
    refine (hS.prod hP).image (fun p : ℂ × Matrix (Fin 2) (Fin 2) ℂ => p.1 • p.2) |>.subset ?_
    rintro M ⟨α, P, hα, hP, rfl⟩
    exact ⟨(α, P), ⟨hα, hP⟩, rfl⟩
  let f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun P => U * P * star U
  have hinj : Set.InjOn f pauliGroup := by
    intro P₁ _ P₂ _ heq
    have h1 := congrArg (fun M => star U * M * U) heq
    have hL : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, star U * (U * P * star U) * U = P := fun P => by
      calc
        star U * (U * P * star U) * U
          = (star U * U) * P * (star U * U) := by simp [Matrix.mul_assoc]
        _ = P := by rw [Matrix.mem_unitaryGroup_iff'.mp hU.1, Matrix.one_mul, Matrix.mul_one]
    simpa only [f, hL] using h1
  let s : Finset (Matrix (Fin 2) (Fin 2) ℂ) := hfin.toFinset
  have hsub : s.image f ⊆ s := by
    intro M hM
    rw [Finset.mem_image] at hM
    rcases hM with ⟨P, hPs, rfl⟩
    rw [Set.Finite.mem_toFinset] at hPs ⊢
    exact hU.2 P hPs
  have hcard : (s.image f).card = s.card := by
    refine Finset.card_image_of_injOn fun P₁ h1 P₂ h2 heq => hinj ?_ ?_ heq
    · exact (Set.Finite.mem_toFinset hfin).mp h1
    · exact (Set.Finite.mem_toFinset hfin).mp h2
  have himg_eq : s.image f = s := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hQs : Q ∈ s.image f := by
    rw [himg_eq, Set.Finite.mem_toFinset]
    exact hQ
  rcases Finset.mem_image.mp hQs with ⟨P, hPs, rfl⟩
  have hP : P ∈ pauliGroup := (Set.Finite.mem_toFinset hfin).mp hPs
  have hcalc : star U * f P * star (star U) = P := by
    rw [star_star]
    calc
      star U * (U * P * star U) * U
        = (star U * U) * P * (star U * U) := by simp [Matrix.mul_assoc]
      _ = P := by rw [Matrix.mem_unitaryGroup_iff'.mp hU.1, Matrix.one_mul, Matrix.mul_one]
  rwa [hcalc]

@[category API, AMS 5 15 20 81]
theorem LCEquiv.luEquiv {n : ℕ} {G H : SimpleGraph (Fin n)} (h : LCEquiv G H) :
    LUEquiv G H := by
  rcases h with ⟨c, U, hc, hU, hEq⟩
  exact ⟨c, U, hc, fun i => (hU i).1, hEq⟩

@[category API, AMS 5 15 81]
theorem LUEquiv.refl {n : ℕ} (G : SimpleGraph (Fin n)) : LUEquiv G G :=
  ⟨1, fun _ => 1, by simp, fun _ => by simp, by rw [localOp_one, one_smul]⟩

@[category API, AMS 5 15 81]
theorem LUEquiv.symm {n : ℕ} {G H : SimpleGraph (Fin n)} (h : LUEquiv G H) : LUEquiv H G := by
  rcases h with ⟨c, U, hc, hU, hEq⟩
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc; norm_num at hc
  refine ⟨c⁻¹, fun i => star (U i), by rw [norm_inv, hc, inv_one], fun i => ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp (hU i)
  · rw [hEq, localOp_smul, ← localOp_mul]
    have hmul : (fun i => star (U i) * U i) = fun _ => 1 := funext fun i =>
      Matrix.mem_unitaryGroup_iff'.mp (hU i)
    rw [hmul, localOp_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]

@[category API, AMS 5 15 81]
theorem LUEquiv.trans {n : ℕ} {G H K : SimpleGraph (Fin n)}
    (h1 : LUEquiv G H) (h2 : LUEquiv H K) : LUEquiv G K := by
  rcases h1 with ⟨c₁, U₁, hc₁, hU₁, hEq₁⟩
  rcases h2 with ⟨c₂, U₂, hc₂, hU₂, hEq₂⟩
  refine ⟨c₂ * c₁, fun i => U₂ i * U₁ i, by rw [norm_mul, hc₂, hc₁, mul_one],
    fun i => Submonoid.mul_mem _ (hU₂ i) (hU₁ i), ?_⟩
  rw [hEq₂, hEq₁, localOp_smul, smul_smul, localOp_mul]

@[category API, AMS 5 15 20 81]
theorem LCEquiv.refl {n : ℕ} (G : SimpleGraph (Fin n)) : LCEquiv G G :=
  ⟨1, fun _ => pauliI, by simp, fun _ => pauliI_mem_singleQubitClifford, by
    rw [pauliI, localOp_one, one_smul]⟩

@[category API, AMS 5 15 20 81]
theorem LCEquiv.symm {n : ℕ} {G H : SimpleGraph (Fin n)} (h : LCEquiv G H) : LCEquiv H G := by
  rcases h with ⟨c, U, hc, hU, hEq⟩
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc; norm_num at hc
  refine ⟨c⁻¹, fun i => star (U i), by rw [norm_inv, hc, inv_one],
    fun i => SingleQubitClifford.star_mem (hU i), ?_⟩
  rw [hEq, localOp_smul, ← localOp_mul]
  have hmul : (fun i => star (U i) * U i) = fun _ => 1 := funext fun i =>
    Matrix.mem_unitaryGroup_iff'.mp (hU i).1
  rw [hmul, localOp_one, smul_smul, inv_mul_cancel₀ hc0, one_smul]

@[category API, AMS 5 15 20 81]
theorem LCEquiv.trans {n : ℕ} {G H K : SimpleGraph (Fin n)}
    (h1 : LCEquiv G H) (h2 : LCEquiv H K) : LCEquiv G K := by
  rcases h1 with ⟨c₁, U₁, hc₁, hU₁, hEq₁⟩
  rcases h2 with ⟨c₂, U₂, hc₂, hU₂, hEq₂⟩
  refine ⟨c₂ * c₁, fun i => U₂ i * U₁ i, by rw [norm_mul, hc₂, hc₁, mul_one],
    fun i => SingleQubitClifford.mul_mem (hU₂ i) (hU₁ i), ?_⟩
  rw [hEq₂, hEq₁, localOp_smul, smul_smul, localOp_mul]

@[category API, AMS 5]
theorem localComplement_adj_self_iff {V : Type*} (G : SimpleGraph V) (v u : V) :
    (localComplement G v).Adj v u ↔ G.Adj v u := by
  simp only [localComplement, G.loopless.irrefl v, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

@[category API, AMS 5]
theorem localComplement_involutive {V : Type*} (G : SimpleGraph V) (v : V) :
    localComplement (localComplement G v) v = G := by
  ext u w
  change (u ≠ w ∧ (((localComplement G v).Adj v u ∧ (localComplement G v).Adj v w ∧
    ¬ (localComplement G v).Adj u w) ∨
    (¬ ((localComplement G v).Adj v u ∧ (localComplement G v).Adj v w) ∧
      (localComplement G v).Adj u w))) ↔ G.Adj u w
  rw [localComplement_adj_self_iff, localComplement_adj_self_iff]
  simp only [localComplement]
  by_cases hne : u = w
  · subst hne; simp
  · tauto

@[category test, AMS 5]
theorem localComplement_bot {V : Type*} (v : V) :
    localComplement (⊥ : SimpleGraph V) v = ⊥ := by
  ext u w
  simp [localComplement]

@[category API, AMS 5]
theorem LocalComplementEquiv.refl {V : Type*} (G : SimpleGraph V) : LocalComplementEquiv G G :=
  Relation.ReflTransGen.refl

@[category API, AMS 5]
theorem LocalComplementEquiv.symm {V : Type*} {G H : SimpleGraph V}
    (h : LocalComplementEquiv G H) : LocalComplementEquiv H G := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨v, rfl⟩
    exact Relation.ReflTransGen.head ⟨v, (localComplement_involutive _ v).symm⟩ ih

@[category API, AMS 5]
theorem LocalComplementEquiv.trans {V : Type*} {G H K : SimpleGraph V}
    (h1 : LocalComplementEquiv G H) (h2 : LocalComplementEquiv H K) :
    LocalComplementEquiv G K :=
  Relation.ReflTransGen.trans h1 h2

/- ### Main problem and variants -/

/--
**Open Quantum Problem 28 (LU–LC conjecture).** Are any two locally unitarily equivalent graph
states also locally Clifford equivalent?

The answer is **no**. Ji, Chen, Wei and Ying [JCWY10] disproved the conjecture by constructing
an explicit pair of $27$-qubit graph states that are LU-equivalent but not LC-equivalent.
-/
@[category research solved, question, AMS 5 15 20 81]
theorem local_equivalence_of_graph_states :
    ¬ ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), LUEquiv G H → LCEquiv G H := by
  sorry

/--
Ji, Chen, Wei and Ying [JCWY10] constructed a $27$-qubit counterexample to the LU–LC conjecture:
there exist two simple graphs on $27$ vertices whose graph states are locally unitarily equivalent
but not locally Clifford equivalent.
-/
@[category research solved, AMS 5 15 20 81]
theorem local_equivalence_of_graph_states.variants.twenty_seven :
    ¬ ∀ (G H : SimpleGraph (Fin 27)), LUEquiv G H → LCEquiv G H := by
  sorry

/--
For graph states on at most $8$ qubits, local unitary equivalence coincides with local Clifford
equivalence [HEB04, CLMP09a, CLMP09b].
-/
@[category research solved, AMS 5 15 20 81]
theorem local_equivalence_of_graph_states.variants.le_eight :
    ∀ (n : ℕ), n ≤ 8 → ∀ (G H : SimpleGraph (Fin n)), LUEquiv G H → LCEquiv G H := by
  sorry

/--
Van den Nest, Dehaene and De Moor [VDD04]: two graph states $|G\rangle$ and $|H\rangle$ are
locally Clifford equivalent if and only if their graphs $G$ and $H$ are related by a finite
sequence of local complementations.
-/
@[category research solved, AMS 5 15 20 81]
theorem local_equivalence_of_graph_states.variants.lc_iff_localComplement :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), LCEquiv G H ↔ LocalComplementEquiv G H := by
  sorry

end OpenQuantumProblem28
