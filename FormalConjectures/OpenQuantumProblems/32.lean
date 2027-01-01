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
# Open Quantum Problem 32: Bell inequalities: many questions, a few answers

Open Quantum Problem 32 is a collection of Bell-nonlocality questions posed by Nicolas Gisin in
*Bell inequalities: many questions, a few answers* (2007) and indexed as subproblems A–M on the
Open Quantum Problems site. Rather than a single conjecture, it gathers fundamental questions about
local hidden-variable models, activation of nonlocality, measurement and Hilbert-space resources,
bound entanglement, and non-signalling or communication simulations of quantum correlations.

This file formalises the shared finite-dimensional Bell-scenario framework (conditional probability
tables, local polytopes, Bell inequalities, non-signalling boxes, bipartite and multipartite
quantum states, POVMs and projective measurements, local filtering, sequential local instruments,
tensor powers, one-bit classical communication, and finite non-signalling box wirings) together
with the mathematically crisp subproblems from the problem page:

* **Part A (Hidden nonlocality).**
  - `oqp_32.part_a_generic_hidden_nonlocality` (**solved: no**): Is hidden nonlocality generic for
    all entangled states, i.e. does every entangled state become Bell-nonlocal after some local
    filtering operation? Hirsch, Quintino, Bowles, Vértesi and Brunner (2016) proved that two-qubit
    Werner states $\rho_W(p) = p|\psi^-\rangle\langle\psi^-| + (1-p)\frac{I}{4}$ with
    $1/3 < p \le 0.3656$ are entangled yet remain Bell-local after every single-copy local
    filtering operation (`oqp_32.part_a_werner_no_hidden_nonlocality`).
  - `oqp_32.part_a_sequential_filtering` (**open**): Is there an entangled state whose hidden
    nonlocality requires a sequence of local filters/instruments rather than a single one, when the
    local model must reproduce all intermediate outcomes (a time-ordered local hidden-variable
    model)?
* **Part B (Superactivation of nonlocality).**
  - `oqp_32.part_b_superactivation` (**solved: yes**): Is there a Bell-local state $\rho$ such that
    finitely many tensor copies $\rho^{\otimes n}$ violate some Bell inequality? Answered
    affirmatively by Palazuelos (2012).
* **Part D (POVM advantage over projective measurements).**
  - `oqp_32.part_d_povm_advantage` (**solved**): Existence of a Bell inequality and a quantum state
    whose optimal quantum violation strictly requires general POVMs rather than projective
    measurements. Solved by Vértesi and Bene (2010) on a two-qubit state.
* **Part E (Real vs complex quantum mechanics).**
  - `oqp_32.part_e_real_vs_complex` (**solved: no**): Are there Bell inequalities that distinguish
    real-Hilbert-space quantum mechanics from complex-Hilbert-space quantum mechanics? Answered in
    the negative for bipartite scenarios by Pál and Vértesi (2008) and for general multipartite
    scenarios by McKague, Mosca and Gisin (2009).
* **Part F (Bound entanglement and Bell violation).**
  - `oqp_32.part_f_bound_entanglement` (**solved: yes**): Is there a bound entangled (in particular,
    PPT entangled) state that violates some Bell inequality? Answered affirmatively by Vértesi and
    Brunner (2012, tripartite; 2014, bipartite), disproving the Peres conjecture.
* **Part J (One-bit communication simulation).**
  - `oqp_32.part_j_one_bit_simulation` (**open**): Is there a Bell inequality satisfied by every
    correlation simulable with a single bit of classical communication (and shared randomness) yet
    violated by local projective measurements on some partially entangled two-qubit pure state
    $|\psi_p\rangle = \sqrt{p}|00\rangle + \sqrt{1-p}|11\rangle$? Renner and Quintino (2023) showed
    one bit suffices for $p \ge 0.835$ (and one trit suffices for all $p$), leaving the remaining
    range open.
* **Part L (Finite non-signalling box simulation).**
  - `oqp_32.part_l_finite_ns_box_simulation` (**open**): Existence of a non-signalling box with
    finitely many inputs and outputs that simulates all local projective-measurement correlations
    of partially entangled two-qubit pure states. (Brunner, Gisin, Popescu and Scarani (2008)
    achieved such a simulation using an infinite-input non-signalling box.)

The remaining items on the problem page are not formalised here: Parts H (experimentally friendly
loophole-free inequalities, addressed via CHSH in Hensen et al. 2015) and I (simple quantum optics
and homodyne detection, Cavalcanti et al. 2011) are informal experimental desiderata; Part G asks
for a general detection algorithm (resolved up to $\delta$-approximation by Hirsch et al. 2016);
and Parts C (genuine $n$-party inequalities for all pure entangled states), K (characterising
two-PR-box correlations), and M (secret-key distillation from arbitrary nonlocal correlations)
involve distinct frameworks left for dedicated formalisations.

## References

- Open Quantum Problem 32:
  <https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-many-questions-a-few-answers>.
- Open Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems>.
- Formal Conjectures issue #3449:
  <https://github.com/google-deepmind/formal-conjectures/issues/3449>.
- N. Gisin, *Bell inequalities: many questions, a few answers* (2007),
  [arXiv:quant-ph/0702021](https://arxiv.org/abs/quant-ph/0702021).
- S. Popescu, *Bell's inequalities and density matrices: revealing "hidden" nonlocality*,
  Phys. Rev. Lett. 74, 2619–2622 (1995),
  [arXiv:quant-ph/9502005](https://arxiv.org/abs/quant-ph/9502005).
- F. Hirsch, M. T. Quintino, J. Bowles, T. Vértesi and N. Brunner,
  *Entanglement without hidden nonlocality*, New J. Phys. 18, 113019 (2016),
  [arXiv:1606.02215](https://arxiv.org/abs/1606.02215).
- C. Palazuelos, *Superactivation of quantum nonlocality*,
  Phys. Rev. Lett. 109, 190401 (2012),
  [arXiv:1205.3118](https://arxiv.org/abs/1205.3118).
- T. Vértesi and E. Bene, *A two-qubit Bell inequality for which POVM measurements are relevant*,
  Phys. Rev. A 82, 062115 (2010),
  [arXiv:1007.2578](https://arxiv.org/abs/1007.2578).
- K. F. Pál and T. Vértesi, *Efficiency of higher-dimensional Hilbert spaces for the violation of
  Bell inequalities*, Phys. Rev. A 77, 042105 (2008),
  [arXiv:0712.4320](https://arxiv.org/abs/0712.4320).
- M. McKague, M. Mosca and N. Gisin, *Simulating quantum systems using real Hilbert spaces*,
  Phys. Rev. Lett. 102, 020505 (2009),
  [arXiv:0810.1923](https://arxiv.org/abs/0810.1923).
- T. Vértesi and N. Brunner, *Quantum nonlocality does not imply entanglement distillability*,
  Phys. Rev. Lett. 108, 030403 (2012),
  [arXiv:1106.4850](https://arxiv.org/abs/1106.4850).
- T. Vértesi and N. Brunner, *Disproving the Peres conjecture: Bell nonlocality from bipartite
  bound entanglement*, Nat. Commun. 5, 5297 (2014),
  [arXiv:1405.4502](https://arxiv.org/abs/1405.4502).
- F. Hirsch, M. T. Quintino, T. Vértesi, M. F. Pusey and N. Brunner,
  *Algorithmic construction of local hidden variable models for entangled quantum states*,
  Phys. Rev. Lett. 117, 190402 (2016),
  [arXiv:1512.00262](https://arxiv.org/abs/1512.00262).
- D. Cavalcanti, N. Brunner, P. Skrzypczyk, A. Salles and V. Scarani,
  *Large violation of Bell inequalities using both particle and wave measurements*,
  Phys. Rev. A 84, 022105 (2011),
  [arXiv:1012.1916](https://arxiv.org/abs/1012.1916).
- N. Brunner, N. Gisin, S. Popescu and V. Scarani,
  *Simulation of partial entanglement with nonsignaling resources*,
  Phys. Rev. A 78, 052111 (2008),
  [arXiv:0803.2359](https://arxiv.org/abs/0803.2359).
- M. J. Renner and M. T. Quintino,
  *The minimal communication cost for simulating entangled qubits*,
  Quantum 7, 1149 (2023),
  [arXiv:2207.12457](https://arxiv.org/abs/2207.12457).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem32

noncomputable section

/-! ### Finite-dimensional quantum states and measurements -/

/-- A square complex matrix acting on a finite-dimensional Hilbert space indexed by `I`. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A density matrix is positive semidefinite and has trace $1$. -/
def IsDensityMatrix {I : Type*} [Fintype I] (ρ : Operator I) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Transpose the second tensor factor of a bipartite operator in its computational basis. -/
def partialTransposeRight {I J : Type*} (X : Operator (I × J)) : Operator (I × J) :=
  fun i j ↦ X (i.1, j.2) (j.1, i.2)

/-- A bipartite operator is positive under partial transpose (PPT) if both it and its right
partial transpose are positive semidefinite. -/
def IsPPT {I J : Type*} (X : Operator (I × J)) : Prop :=
  X.PosSemidef ∧ (partialTransposeRight X).PosSemidef

/-- A bipartite quantum state is separable if it is a finite convex combination of product density
matrices. -/
def IsSeparable {I J : Type*} [Fintype I] [Fintype J] (ρ : Operator (I × J)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (X : Fin k → Operator I) (Y : Fin k → Operator J),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensityMatrix (X i)) ∧ (∀ i, IsDensityMatrix (Y i)) ∧
    ρ = ∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)

/-- A positive operator-valued measure (POVM) with outcomes indexed by `A`: a family of positive
semidefinite operators summing to the identity. -/
def IsPOVM {I A : Type*} [Fintype A] [DecidableEq I] (M : A → Operator I) : Prop :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

/-- A projective measurement (PVM): a POVM whose effects are pairwise orthogonal projections. -/
def IsPVM {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] (P : A → Operator I) : Prop :=
  IsPOVM P ∧ (∀ a, P a * P a = P a) ∧ (∀ a b, a ≠ b → P a * P b = 0)

/-- The $n$-fold tensor power $\rho^{\otimes n}$ of a bipartite operator $\rho$ on
$(I \times J)$, viewed as a bipartite operator on $(\mathrm{Fin}\, n \to I) \times
(\mathrm{Fin}\, n \to J)$. -/
def tensorPowerBipartite {I J : Type*} (n : ℕ) (ρ : Operator (I × J)) :
    Operator ((Fin n → I) × (Fin n → J)) :=
  fun r c ↦ ∏ k : Fin n, ρ (r.1 k, r.2 k) (c.1 k, c.2 k)

/-- The tensor product $\bigotimes_{i=0}^{N-1} A_i$ of $N$ local operators on
$\bigotimes_{i=0}^{N-1} \mathbb{C}^{d_i}$. -/
def kronMulti {N : ℕ} {d : Fin N → ℕ} (A : (i : Fin N) → Operator (Fin (d i))) :
    Operator ((i : Fin N) → Fin (d i)) :=
  fun r c ↦ ∏ i : Fin N, A i (r i) (c i)

/-- A matrix has purely real entries in the computational basis. -/
def IsRealMatrix {I : Type*} (M : Operator I) : Prop :=
  ∀ i j, (M i j).im = 0

/-! ### Standard two-qubit states -/

/-- The two-qubit singlet vector $|\psi^-\rangle = \frac{1}{\sqrt{2}}(|01\rangle - |10\rangle)$. -/
def singletVec : Fin 2 × Fin 2 → ℂ
  | (0, 1) => (Real.sqrt 2 : ℂ)⁻¹
  | (1, 0) => -(Real.sqrt 2 : ℂ)⁻¹
  | _ => 0

/-- The two-qubit singlet density matrix $|\psi^-\rangle\langle\psi^-|$. -/
def singletState : Operator (Fin 2 × Fin 2) :=
  fun r c ↦ singletVec r * star (singletVec c)

/-- The two-qubit Werner state $\rho_W(p) = p|\psi^-\rangle\langle\psi^-| + (1-p)\frac{I}{4}$. -/
def wernerState2 (p : ℝ) : Operator (Fin 2 × Fin 2) :=
  (p : ℂ) • singletState + (((1 - p) / 4 : ℝ) : ℂ) • (1 : Operator (Fin 2 × Fin 2))

/-- The partially entangled two-qubit state vector
$|\psi_p\rangle = \sqrt{p}|00\rangle + \sqrt{1-p}|11\rangle$. -/
def partiallyEntangledVec (p : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (Real.sqrt p : ℂ)
  | (1, 1) => (Real.sqrt (1 - p) : ℂ)
  | _ => 0

/-- The partially entangled two-qubit pure state $|\psi_p\rangle\langle\psi_p|$. -/
def partiallyEntangledState (p : ℝ) : Operator (Fin 2 × Fin 2) :=
  fun r c ↦ partiallyEntangledVec p r * star (partiallyEntangledVec p c)

/-! ### Bipartite Bell scenarios, locality, and non-signalling -/

/-- A bipartite conditional probability table (behavior) $p(a, b \mid x, y)$. -/
abbrev BipartiteBehavior (X Y A B : Type*) := X → Y → A → B → ℝ

/-- A bipartite behavior is a valid conditional probability distribution if every entry is
nonnegative and $\sum_{a, b} p(a, b \mid x, y) = 1$ for all inputs $(x, y)$. -/
def IsCondProb {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : BipartiteBehavior X Y A B) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-- A bipartite behavior is non-signalling if it is a valid conditional probability distribution
whose marginals on each party do not depend on the other party's input. -/
def IsNonSignalling {X Y A B : Type*} [Fintype A] [Fintype B]
    (p : BipartiteBehavior X Y A B) : Prop :=
  IsCondProb p ∧
    (∀ x y y' a, ∑ b, p x y a b = ∑ b, p x y' a b) ∧
    (∀ x x' y b, ∑ a, p x y a b = ∑ a, p x' y a b)

/-- The deterministic local behavior associated with local response functions `f : X → A` and
`g : Y → B`. -/
def detBehavior {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) : BipartiteBehavior X Y A B :=
  fun x y a b ↦ if f x = a ∧ g y = b then 1 else 0

/-- A bipartite behavior is local (admits a local hidden-variable model) if it is a finite convex
combination of deterministic local behaviors. For finite scenarios this agrees with the general
hidden-variable integral definition by Carathéodory's theorem. -/
def IsLocal {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (p : BipartiteBehavior X Y A B) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (f : Fin k → X → A) (g : Fin k → Y → B),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y a b, p x y a b = ∑ i, w i * detBehavior (f i) (g i) x y a b

/-- The linear Bell functional $\sum_{x, y, a, b} c(a, b \mid x, y) p(a, b \mid x, y)$. -/
def bellFunctional {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (c p : BipartiteBehavior X Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, c x y a b * p x y a b

/-- A Bell inequality `(c, β)` is valid if `bellFunctional c p ≤ β` for every local behavior `p`. -/
def IsBellInequality {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (c : BipartiteBehavior X Y A B) (β : ℝ) : Prop :=
  ∀ p, IsLocal p → bellFunctional c p ≤ β

/-- The Born-rule behavior $p(a, b \mid x, y) = \operatorname{Re}\operatorname{Tr}
(\rho (M_{a|x} \otimes N_{b|y}))$. -/
def bornBehavior {I J X Y A B : Type*} [Fintype I] [Fintype J]
    (ρ : Operator (I × J)) (M : X → A → Operator I) (N : Y → B → Operator J) :
    BipartiteBehavior X Y A B :=
  fun x y a b ↦ (ρ * (M x a ⊗ₖ N y b)).trace.re

/-- A bipartite quantum state $\rho$ is Bell-local if every finite-input, finite-output pair of
local POVMs produces a local behavior. -/
def IsBellLocalState {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Operator (I × J)) : Prop :=
  ∀ (nX nY nA nB : ℕ) (M : Fin nX → Fin nA → Operator I) (N : Fin nY → Fin nB → Operator J),
    (∀ x, IsPOVM (M x)) → (∀ y, IsPOVM (N y)) → IsLocal (bornBehavior ρ M N)

/-! ### Local filtering and sequential local instruments (Part A) -/

/-- A local filtering operator $F$ satisfies $F^\dagger F \le I$, so $X \mapsto F X F^\dagger$ is
completely positive and trace-nonincreasing. -/
def IsLocalFilter {I : Type*} [Fintype I] [DecidableEq I] (F : Operator I) : Prop :=
  (1 - Fᴴ * F).PosSemidef

/-- The unnormalized post-selected operator $(F_A \otimes F_B)\rho(F_A \otimes F_B)^\dagger$. -/
def unnormFiltered {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Operator (I × J)) (FA : Operator I) (FB : Operator J) : Operator (I × J) :=
  (FA ⊗ₖ FB) * ρ * (FA ⊗ₖ FB)ᴴ

/-- The probability that the local filters $F_A$ and $F_B$ both succeed on $\rho$. -/
def filterProb {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Operator (I × J)) (FA : Operator I) (FB : Operator J) : ℝ :=
  (unnormFiltered ρ FA FB).trace.re

/-- The normalized post-selected state after local filtering by $F_A \otimes F_B$. -/
def filteredState {I J : Type*} [Fintype I] [Fintype J]
    (ρ : Operator (I × J)) (FA : Operator I) (FB : Operator J) : Operator (I × J) :=
  ((filterProb ρ FA FB : ℂ)⁻¹) • unnormFiltered ρ FA FB

/-- A bipartite state $\rho$ exhibits Bell nonlocality after a single local filtering operation
(hidden nonlocality in the sense of Popescu 1995 and Gisin 1996, including the trivial filter
when $\rho$ is already nonlocal). -/
def HasHiddenNonlocality {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Operator (I × J)) : Prop :=
  ∃ (FA : Operator I) (FB : Operator J),
    IsLocalFilter FA ∧ IsLocalFilter FB ∧
    0 < filterProb ρ FA FB ∧ ¬ IsBellLocalState (filteredState ρ FA FB)

/-- A $k$-step adaptive local quantum instrument on system `I`: at step `t`, the Kraus operator
may depend on the party's past inputs $(x_0, \dots, x_t)$, past outcomes $(a_0, \dots, a_{t-1})$,
and current outcome $a_t$. -/
abbrev SeqInstrument (I : Type*) (k nX nA : ℕ) :=
  (t : Fin k) → (Fin (t.1 + 1) → Fin nX) → (Fin t.1 → Fin nA) → Fin nA → Operator I

/-- A $k$-step sequential instrument is valid if at every step and for every local history, the
Kraus operators satisfy $\sum_{a_t} K_{a_t}^\dagger K_{a_t} = I$. -/
def IsSeqInstrument {I : Type*} [Fintype I] [DecidableEq I] {k nX nA : ℕ}
    (K : SeqInstrument I k nX nA) : Prop :=
  ∀ (t : Fin k) (xHist : Fin (t.1 + 1) → Fin nX) (aHist : Fin t.1 → Fin nA),
    ∑ a : Fin nA, (K t xHist aHist a)ᴴ * K t xHist aHist a = 1

/-- Recursive prefix product $K_{m-1} \cdots K_0$ of the first `m` steps of a $k$-step sequential
instrument. -/
def seqKrausAux {I : Type*} [Fintype I] [DecidableEq I] {k nX nA : ℕ}
    (K : SeqInstrument I k nX nA) (x : Fin k → Fin nX) (a : Fin k → Fin nA) :
    (m : ℕ) → m ≤ k → Operator I
  | 0, _ => 1
  | m + 1, hm =>
      let t : Fin k := ⟨m, hm⟩
      K t (fun j ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
          (fun j ↦ a ⟨j.1, Nat.lt_trans j.2 hm⟩) (a t) *
        seqKrausAux K x a m (Nat.le_of_succ_le hm)

/-- The composite Kraus operator $K_{\vec{a} \mid \vec{x}} = K_{k-1} \cdots K_0$ of a $k$-step
sequential instrument. -/
def seqKraus {I : Type*} [Fintype I] [DecidableEq I] {k nX nA : ℕ}
    (K : SeqInstrument I k nX nA) (x : Fin k → Fin nX) (a : Fin k → Fin nA) : Operator I :=
  seqKrausAux K x a k le_rfl

/-- The joint distribution over all intermediate and final outcomes $(\vec{a}, \vec{b})$ produced
by $k$-step sequential local instruments `K` and `L` acting on $\rho$. -/
def seqBornBehavior {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {k nX nY nA nB : ℕ} (ρ : Operator (I × J))
    (K : SeqInstrument I k nX nA) (L : SeqInstrument J k nY nB) :
    BipartiteBehavior (Fin k → Fin nX) (Fin k → Fin nY) (Fin k → Fin nA) (Fin k → Fin nB) :=
  fun x y a b ↦
    (ρ * (((seqKraus K x a)ᴴ * seqKraus K x a) ⊗ₖ
          ((seqKraus L y b)ᴴ * seqKraus L y b))).trace.re

/-- A deterministic sequential strategy is causal (time-ordered) if the output at step `t`
depends only on the inputs at steps $s \le t$. -/
def IsCausalStrategy {k : ℕ} {X A : Type*} (f : (Fin k → X) → (Fin k → A)) : Prop :=
  ∀ (t : Fin k) (x x' : Fin k → X), (∀ s : Fin k, s ≤ t → x s = x' s) → f x t = f x' t

/-- A sequential bipartite behavior admits a time-ordered local hidden-variable (TOLHV) model if
it is a finite convex combination of products of causal deterministic strategies, thus reproducing
all intermediate and final outcomes causally. -/
def IsTimeOrderedLocal {k : ℕ} {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (p : BipartiteBehavior (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B)) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ)
    (f : Fin m → (Fin k → X) → (Fin k → A))
    (g : Fin m → (Fin k → Y) → (Fin k → B)),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, IsCausalStrategy (f i)) ∧ (∀ i, IsCausalStrategy (g i)) ∧
    ∀ x y a b, p x y a b = ∑ i, w i * detBehavior (f i) (g i) x y a b

/-- A bipartite state $\rho$ is $k$-step sequentially local if every $k$-step sequential pair of
local quantum instruments on $\rho$ admits a time-ordered local hidden-variable model. For $k = 1$
this is standard Bell locality; for $k = 2$ it captures a single local filter/instrument followed
by a Bell test. -/
def IsSeqLocalState {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (k : ℕ) (ρ : Operator (I × J)) : Prop :=
  ∀ (nX nY nA nB : ℕ) (K : SeqInstrument I k nX nA) (L : SeqInstrument J k nY nB),
    IsSeqInstrument K → IsSeqInstrument L → IsTimeOrderedLocal (seqBornBehavior ρ K L)

/-! ### Multipartite behaviors and real vs complex quantum correlations (Part E) -/

/-- An $N$-party conditional probability table $p(a_0, \dots, a_{N-1} \mid x_0, \dots, x_{N-1})$. -/
abbrev MultiBehavior {N : ℕ} (X A : Fin N → Type*) :=
  ((i : Fin N) → X i) → ((i : Fin N) → A i) → ℝ

/-- The Born-rule multipartite behavior
$p(a \mid x) = \operatorname{Re}\operatorname{Tr}(\rho \bigotimes_i M^{(i)}_{a_i \mid x_i})$. -/
def bornMulti {N : ℕ} {d : Fin N → ℕ} {X A : Fin N → Type*}
    (ρ : Operator ((i : Fin N) → Fin (d i)))
    (M : (i : Fin N) → X i → A i → Operator (Fin (d i))) : MultiBehavior X A :=
  fun x a ↦ (ρ * kronMulti (fun i ↦ M i (x i) (a i))).trace.re

/-- A multipartite linear Bell functional $\sum_{x, a} c(a \mid x) p(a \mid x)$. -/
def multiBellFunctional {N : ℕ} {X A : Fin N → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (c p : MultiBehavior X A) : ℝ :=
  ∑ x, ∑ a, c x a * p x a

/-- A multipartite behavior is achievable in finite-dimensional complex quantum mechanics. -/
def IsMultiQuantumBehavior {N : ℕ} {nX nA : Fin N → ℕ}
    (p : MultiBehavior (fun i ↦ Fin (nX i)) (fun i ↦ Fin (nA i))) : Prop :=
  ∃ (d : Fin N → ℕ) (ρ : Operator ((i : Fin N) → Fin (d i)))
    (M : (i : Fin N) → Fin (nX i) → Fin (nA i) → Operator (Fin (d i))),
    IsDensityMatrix ρ ∧ (∀ i x, IsPOVM (M i x)) ∧ p = bornMulti ρ M

/-- A multipartite behavior is achievable in finite-dimensional real quantum mechanics (density
matrix and all local POVM elements have real entries in the computational basis). -/
def IsMultiRealQuantumBehavior {N : ℕ} {nX nA : Fin N → ℕ}
    (p : MultiBehavior (fun i ↦ Fin (nX i)) (fun i ↦ Fin (nA i))) : Prop :=
  ∃ (d : Fin N → ℕ) (ρ : Operator ((i : Fin N) → Fin (d i)))
    (M : (i : Fin N) → Fin (nX i) → Fin (nA i) → Operator (Fin (d i))),
    IsDensityMatrix ρ ∧ IsRealMatrix ρ ∧
    (∀ i x, IsPOVM (M i x)) ∧ (∀ i x a, IsRealMatrix (M i x a)) ∧
    p = bornMulti ρ M

/-! ### One-bit communication and finite non-signalling box simulation (Parts J and L) -/

/-- Deterministic bipartite behavior with one bit of classical communication from Alice to Bob. -/
def detOneBitAB {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (msg : X → Fin 2) (f : X → A) (g : Y → Fin 2 → B) : BipartiteBehavior X Y A B :=
  fun x y a b ↦ if f x = a ∧ g y (msg x) = b then 1 else 0

/-- Deterministic bipartite behavior with one bit of classical communication from Bob to Alice. -/
def detOneBitBA {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (msg : Y → Fin 2) (f : X → Fin 2 → A) (g : Y → B) : BipartiteBehavior X Y A B :=
  fun x y a b ↦ if f x (msg y) = a ∧ g y = b then 1 else 0

/-- A bipartite behavior is simulable with one bit of classical communication (and shared
randomness) if it is a finite convex combination of deterministic one-bit protocols (either from
Alice to Bob or from Bob to Alice). -/
def IsOneBitCommBehavior {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (p : BipartiteBehavior X Y A B) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (q : Fin k → BipartiteBehavior X Y A B),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, (∃ msg f g, q i = detOneBitAB msg f g) ∨
          (∃ msg f g, q i = detOneBitBA msg f g)) ∧
    ∀ x y a b, p x y a b = ∑ i, w i * q i x y a b

/-- The bipartite behavior obtained by a single deterministic local wiring `(u, v, f, g)` around a
non-signalling resource box `box`. -/
def wiredBehavior {U V R S X Y A B : Type*} [Fintype R] [Fintype S]
    [DecidableEq A] [DecidableEq B]
    (box : BipartiteBehavior U V R S)
    (u : X → U) (v : Y → V) (f : X → R → A) (g : Y → S → B) :
    BipartiteBehavior X Y A B :=
  fun x y a b ↦
    ∑ r : R, ∑ s : S, if f x r = a ∧ g y s = b then box (u x) (v y) r s else 0

/-- A bipartite behavior is simulable using shared randomness and a single use of a finite
non-signalling box `box` if it is a finite convex combination of local wirings of `box`. -/
def IsSimulableByBox {U V R S X Y A B : Type*} [Fintype R] [Fintype S]
    [DecidableEq A] [DecidableEq B]
    (box : BipartiteBehavior U V R S) (p : BipartiteBehavior X Y A B) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ)
    (u : Fin k → X → U) (v : Fin k → Y → V)
    (f : Fin k → X → R → A) (g : Fin k → Y → S → B),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y a b, p x y a b = ∑ i, w i * wiredBehavior box (u i) (v i) (f i) (g i) x y a b

/-- The Popescu–Rohrlich (PR) box on binary inputs and outputs: $p(a, b \mid x, y) = 1/2$ when
$a \oplus b = x y$ and $0$ otherwise. -/
def prBox : BipartiteBehavior (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun x y a b ↦ if (a.1 + b.1) % 2 = (x.1 * y.1) % 2 then (1 / 2 : ℝ) else 0

/-- Standard CHSH Bell-functional coefficients: $(-1)^{a + b + x y}$. -/
def chshCoeffs : BipartiteBehavior (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun x y a b ↦ if (a.1 + b.1) % 2 = (x.1 * y.1) % 2 then 1 else -1

/-! ### Open Quantum Problem 32 statements -/

/-- **Open Quantum Problem 32, Part A (Generic hidden nonlocality).**
Is hidden nonlocality generic for all entangled states, i.e. does every entangled bipartite state
become Bell-nonlocal after some local filtering operation?
Answered in the negative by Hirsch, Quintino, Bowles, Vértesi and Brunner (2016), who showed that
certain entangled two-qubit Werner states remain Bell-local after every single-copy local
filtering operation. -/
@[category research solved, question, AMS 15 81]
theorem oqp_32.part_a_generic_hidden_nonlocality :
    ¬ ∀ (dA dB : ℕ) (ρ : Operator (Fin dA × Fin dB)),
      IsDensityMatrix ρ → ¬ IsSeparable ρ → HasHiddenNonlocality ρ := by
  sorry

/-- **Open Quantum Problem 32, Part A (Werner-state counterexample).**
Hirsch, Quintino, Bowles, Vértesi and Brunner (2016) proved that two-qubit Werner states
$\rho_W(p) = p|\psi^-\rangle\langle\psi^-| + (1-p)\frac{I}{4}$ remain Bell-local under arbitrary
single-copy local filtering for $p \le 0.3656$ (and in particular for $1/3 < p \le 9/25$), where
$\rho_W(p)$ is entangled. -/
@[category research solved, AMS 15 81]
theorem oqp_32.part_a_werner_no_hidden_nonlocality :
    ∀ p : ℝ, 1 / 3 < p → p ≤ 9 / 25 →
      ¬ IsSeparable (wernerState2 p) ∧ ¬ HasHiddenNonlocality (wernerState2 p) := by
  sorry

/-- **Open Quantum Problem 32, Part A (Sequential local filtering).**
Is there an entangled bipartite state whose hidden nonlocality requires a sequence of local
filters/instruments rather than a single one, when the local model must reproduce all intermediate
outcomes? Formally, does there exist a density matrix $\rho$ that is $2$-step sequentially local
(every single local filter/instrument followed by a Bell test admits a time-ordered LHV model)
yet fails to be $k$-step sequentially local for some $k \ge 3$? -/
@[category research open, question, AMS 15 81]
theorem oqp_32.part_a_sequential_filtering :
    ∃ (dA dB : ℕ) (ρ : Operator (Fin dA × Fin dB)),
      IsDensityMatrix ρ ∧ IsSeqLocalState 2 ρ ∧
        ∃ k : ℕ, 3 ≤ k ∧ ¬ IsSeqLocalState k ρ := by
  sorry

/-- **Open Quantum Problem 32, Part B (Superactivation of quantum nonlocality).**
Is there a Bell-local bipartite quantum state $\rho$ such that finitely many tensor copies
$\rho^{\otimes n}$ violate some Bell inequality?
Answered in the affirmative by Palazuelos (2012). -/
@[category research solved, question, AMS 15 81]
theorem oqp_32.part_b_superactivation :
    ∃ (dA dB n : ℕ) (ρ : Operator (Fin dA × Fin dB)),
      1 ≤ n ∧ IsDensityMatrix ρ ∧ IsBellLocalState ρ ∧
        ¬ IsBellLocalState (tensorPowerBipartite n ρ) := by
  sorry

/-- **Open Quantum Problem 32, Part D (POVM advantage over projective measurements).**
Existence of a Bell inequality and a finite-dimensional bipartite quantum state whose optimal
quantum violation strictly requires general POVMs and cannot be achieved (or approached) by
projective measurements on that state. Solved by Vértesi and Bene (2010) on two qubits. -/
@[category research solved, AMS 15 81]
theorem oqp_32.part_d_povm_advantage :
    ∃ (dA dB nX nY nA nB : ℕ) (ρ : Operator (Fin dA × Fin dB))
      (c : BipartiteBehavior (Fin nX) (Fin nY) (Fin nA) (Fin nB)) (β γ : ℝ)
      (M : Fin nX → Fin nA → Operator (Fin dA)) (N : Fin nY → Fin nB → Operator (Fin dB)),
      IsDensityMatrix ρ ∧ IsBellInequality c β ∧
      (∀ x, IsPOVM (M x)) ∧ (∀ y, IsPOVM (N y)) ∧
      (∀ (P : Fin nX → Fin nA → Operator (Fin dA)) (Q : Fin nY → Fin nB → Operator (Fin dB)),
        (∀ x, IsPVM (P x)) → (∀ y, IsPVM (Q y)) →
          bellFunctional c (bornBehavior ρ P Q) ≤ γ) ∧
      β < bellFunctional c (bornBehavior ρ M N) ∧
      γ < bellFunctional c (bornBehavior ρ M N) := by
  sorry

/-- **Open Quantum Problem 32, Part E (Real vs complex quantum mechanics).**
Are there Bell inequalities that distinguish real-Hilbert-space quantum mechanics from
complex-Hilbert-space quantum mechanics?
Answered in the negative by Pál and Vértesi (2008) for bipartite scenarios and by McKague, Mosca
and Gisin (2009) for arbitrary multipartite scenarios. -/
@[category research solved, question, AMS 15 81]
theorem oqp_32.part_e_real_vs_complex :
    ¬ ∃ (N : ℕ) (nX nA : Fin N → ℕ)
      (c : MultiBehavior (fun i ↦ Fin (nX i)) (fun i ↦ Fin (nA i))) (β : ℝ),
      (∀ p, IsMultiRealQuantumBehavior p → multiBellFunctional c p ≤ β) ∧
      ∃ p, IsMultiQuantumBehavior p ∧ β < multiBellFunctional c p := by
  sorry

/-- **Open Quantum Problem 32, Part F (Bound entanglement and Bell nonlocality).**
Is there a bound entangled (in particular, PPT entangled) quantum state that violates some Bell
inequality? Answered in the affirmative by Vértesi and Brunner (2014) with an explicit bipartite
two-qutrit PPT entangled state (following their 2012 tripartite example), disproving the Peres
conjecture. -/
@[category research solved, question, AMS 15 81]
theorem oqp_32.part_f_bound_entanglement :
    ∃ (dA dB : ℕ) (ρ : Operator (Fin dA × Fin dB)),
      IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ IsSeparable ρ ∧ ¬ IsBellLocalState ρ := by
  sorry

/-- **Open Quantum Problem 32, Part J (One-bit communication simulation).**
Is there a Bell inequality satisfied by every correlation simulable with a single bit of classical
communication (and shared randomness) yet violated by local projective measurements on some
partially entangled two-qubit pure state $|\psi_p\rangle = \sqrt{p}|00\rangle +
\sqrt{1-p}|11\rangle$ ($0 < p < 1$)?
Still open in general; Toner and Bacon (2003) proved one bit suffices for $p = 1/2$, and Renner
and Quintino (2023) proved one bit suffices for $p \ge 0.835$ (while one trit suffices for all
$p$). -/
@[category research open, question, AMS 15 81 94]
theorem oqp_32.part_j_one_bit_simulation :
    ∃ (p : ℝ) (nX nY : ℕ)
      (c : BipartiteBehavior (Fin nX) (Fin nY) (Fin 2) (Fin 2)) (β : ℝ)
      (M : Fin nX → Fin 2 → Operator (Fin 2)) (N : Fin nY → Fin 2 → Operator (Fin 2)),
      0 < p ∧ p < 1 ∧
      (∀ q, IsOneBitCommBehavior q → bellFunctional c q ≤ β) ∧
      (∀ x, IsPVM (M x)) ∧ (∀ y, IsPVM (N y)) ∧
      β < bellFunctional c (bornBehavior (partiallyEntangledState p) M N) := by
  sorry

/-- **Open Quantum Problem 32, Part L (Finite non-signalling box simulation).**
Does there exist a non-signalling box with finitely many inputs and outputs with which one can
simulate all local projective-measurement correlations of every partially entangled two-qubit pure
state $|\psi_p\rangle = \sqrt{p}|00\rangle + \sqrt{1-p}|11\rangle$ ($0 < p < 1$)?
Still open; Brunner, Gisin, Popescu and Scarani (2008) constructed a simulation using an
infinite-input non-signalling box. -/
@[category research open, question, AMS 15 81 94]
theorem oqp_32.part_l_finite_ns_box_simulation :
    ∃ (kX kY kA kB : ℕ) (box : BipartiteBehavior (Fin kX) (Fin kY) (Fin kA) (Fin kB)),
      IsNonSignalling box ∧
      ∀ (p : ℝ), 0 < p → p < 1 →
        ∀ (nX nY : ℕ)
          (M : Fin nX → Fin 2 → Operator (Fin 2)) (N : Fin nY → Fin 2 → Operator (Fin 2)),
          (∀ x, IsPVM (M x)) → (∀ y, IsPVM (N y)) →
            IsSimulableByBox box (bornBehavior (partiallyEntangledState p) M N) := by
  sorry

/-! ### API and sanity-check tests -/

section Tests

/-- Rank-1 outer products $v v^\dagger$ are positive semidefinite. -/
@[category API, AMS 15 81]
private lemma posSemidef_outer {I : Type*} [Fintype I] (v : I → ℂ) :
    (Matrix.of fun r c ↦ v r * star (v c)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  · have h : star x ⬝ᵥ (Matrix.of fun r c ↦ v r * star (v c)).mulVec x =
        (∑ i, star (x i) * v i) * star (∑ i, star (x i) * v i) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_sum, star_mul',
        star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h]
    exact mul_star_self_nonneg _

@[category API, AMS 15 81]
theorem isDensityMatrix_singletState : IsDensityMatrix singletState := by
  refine ⟨posSemidef_outer singletVec, ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, singletState, Fintype.sum_prod_type, Fin.sum_univ_two, singletVec]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, h2]
  simp [hinv]
  norm_num

@[category API, AMS 15 81]
theorem isDensityMatrix_wernerState2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (wernerState2 p) := by
  have h1 : (0 : ℝ) ≤ (1 - p) / 4 := by linarith
  refine ⟨?_, ?_⟩
  · exact (isDensityMatrix_singletState.1.smul (Complex.zero_le_real.mpr hp0)).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr h1))
  · rw [wernerState2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      isDensityMatrix_singletState.2, Matrix.trace_one]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    push_cast
    ring

@[category API, AMS 15 81]
theorem isDensityMatrix_partiallyEntangledState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (partiallyEntangledState p) := by
  refine ⟨posSemidef_outer (partiallyEntangledVec p), ?_⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, partiallyEntangledState, Fintype.sum_prod_type, Fin.sum_univ_two,
    partiallyEntangledVec]
  have hp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  simp [hp, hq]

@[category API, AMS 15 81]
theorem isSeparable_kronecker {I J : Type*} [Fintype I] [Fintype J]
    {X : Operator I} {Y : Operator J} (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) :
    IsSeparable (X ⊗ₖ Y) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ X, fun _ ↦ Y, by simp, by simp, fun _ ↦ hX, fun _ ↦ hY, by simp⟩

@[category API, AMS 15 81]
theorem isPPT_of_isSeparable {I J : Type*} [Fintype I] [Fintype J]
    {ρ : Operator (I × J)} (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨k, p, X, Y, hp, _, hX, hY, rfl⟩ := h
  constructor
  · exact posSemidef_sum _ fun i _ ↦
      ((hX i).1.kronecker (hY i).1).smul (Complex.zero_le_real.mpr (hp i))
  · have ht : partialTransposeRight (∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)) =
        ∑ i, (p i : ℂ) • (X i ⊗ₖ (Y i)ᵀ) := by
      ext i j
      simp [partialTransposeRight, Matrix.sum_apply]
    rw [ht]
    exact posSemidef_sum _ fun i _ ↦
      ((hX i).1.kronecker (hY i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

@[category API, AMS 15 81]
theorem isDensityMatrix_of_isSeparable {I J : Type*} [Fintype I] [Fintype J]
    {ρ : Operator (I × J)} (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  refine ⟨(isPPT_of_isSeparable h).1, ?_⟩
  obtain ⟨k, p, X, Y, _, hsum, hX, hY, rfl⟩ := h
  simpa [trace_sum, trace_smul, trace_kronecker, (hX _).2, (hY _).2] using
    congrArg Complex.ofReal hsum

/-- Two-qubit Werner states with $p > 1/3$ fail the PPT criterion and are therefore entangled. -/
@[category test, AMS 15 81]
theorem not_isSeparable_wernerState2 {p : ℝ} (hp : 1 / 3 < p) :
    ¬ IsSeparable (wernerState2 p) := by
  intro hsep
  have hpt := (isPPT_of_isSeparable hsep).2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpt
  let v : Fin 2 × Fin 2 → ℂ := fun i ↦ if i.1 = i.2 then 1 else 0
  have hv := hpt.2 v
  have hval : star v ⬝ᵥ (partialTransposeRight (wernerState2 p)).mulVec v =
      (((1 - 3 * p) / 2 : ℝ) : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, h2]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      partialTransposeRight, wernerState2, singletState, singletVec, v,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Pi.star_apply, ite_true]
    simp [hinv]
    ring
  rw [hval, Complex.zero_le_real] at hv
  linarith

open scoped MatrixOrder in
/-- The trace of a product of two positive semidefinite matrices is real and nonnegative. -/
@[category API, AMS 15 81]
private lemma trace_mul_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Operator I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hK, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same K).trace_nonneg).imp_right Eq.symm

@[category API, AMS 15 81]
theorem isDensityMatrix_filteredState {I J : Type*} [Fintype I] [Fintype J]
    {ρ : Operator (I × J)} {FA : Operator I} {FB : Operator J}
    (hρ : IsDensityMatrix ρ) (hpos : 0 < filterProb ρ FA FB) :
    IsDensityMatrix (filteredState ρ FA FB) := by
  have hU : (unnormFiltered ρ FA FB).PosSemidef :=
    hρ.1.mul_mul_conjTranspose_same (FA ⊗ₖ FB)
  have htr0 : 0 ≤ (unnormFiltered ρ FA FB).trace := hU.trace_nonneg
  have htr_re : (unnormFiltered ρ FA FB).trace = (filterProb ρ FA FB : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [(Complex.nonneg_iff.mp htr0).2.symm]
  have hinv_nonneg : (0 : ℂ) ≤ (filterProb ρ FA FB : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  refine ⟨hU.smul hinv_nonneg, ?_⟩
  rw [filteredState, Matrix.trace_smul, smul_eq_mul, htr_re]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

@[category API, AMS 15 81]
theorem hasHiddenNonlocality_of_not_isBellLocalState {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {ρ : Operator (I × J)} (hρ : IsDensityMatrix ρ) (hnl : ¬ IsBellLocalState ρ) :
    HasHiddenNonlocality ρ := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
  · simp [IsLocalFilter, Matrix.PosSemidef.zero]
  · simp [IsLocalFilter, Matrix.PosSemidef.zero]
  · simp [filterProb, unnormFiltered, hρ.2]
  · have hfs : filteredState ρ 1 1 = ρ := by
      simp [filteredState, filterProb, unnormFiltered, hρ.2]
    rwa [hfs]

@[category API, AMS 15 81]
theorem isDensityMatrix_tensorPowerBipartite {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) {ρ : Operator (I × J)} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPowerBipartite n ρ) := by
  induction n with
  | zero =>
    let u0 : (Fin 0 → I) × (Fin 0 → J) := (Fin.elim0, Fin.elim0)
    have huniq : ∀ p : (Fin 0 → I) × (Fin 0 → J), p = u0 :=
      fun p ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have huniv : (Finset.univ : Finset ((Fin 0 → I) × (Fin 0 → J))) = {u0} := by
      ext p; simp [huniq p]
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · ext r c
        simp [tensorPowerBipartite, Matrix.conjTranspose_apply]
      · simp only [dotProduct, Matrix.mulVec, tensorPowerBipartite, Finset.univ_eq_empty,
          Finset.prod_empty, one_mul, huniv, Finset.sum_singleton, Pi.star_apply]
        rw [mul_comm]
        exact mul_star_self_nonneg (x u0)
    · simp [Matrix.trace, tensorPowerBipartite, huniv]
  | succ m ih =>
    let e : ((Fin (m + 1) → I) × (Fin (m + 1) → J)) ≃
        ((I × J) × ((Fin m → I) × (Fin m → J))) :=
      { toFun := fun p ↦ ((p.1 0, p.2 0), (fun k ↦ p.1 k.succ, fun k ↦ p.2 k.succ))
        invFun := fun q ↦ (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p ↦ by ext k <;> cases k using Fin.cases <;> rfl
        right_inv := fun q ↦ by
          rcases q with ⟨⟨a, b⟩, ⟨f, g⟩⟩
          ext <;> rfl }
    have hsub : tensorPowerBipartite (m + 1) ρ =
        (ρ ⊗ₖ tensorPowerBipartite m ρ).submatrix e e := by
      ext r c
      simp [tensorPowerBipartite, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
        Fin.prod_univ_succ]
    refine ⟨?_, ?_⟩
    · rw [hsub]
      exact (hρ.1.kronecker ih.1).submatrix e
    · have htr : ((ρ ⊗ₖ tensorPowerBipartite m ρ).submatrix e e).trace =
          (ρ ⊗ₖ tensorPowerBipartite m ρ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [hsub, htr, Matrix.trace_kronecker, hρ.2, ih.2, mul_one]

@[category API, AMS 52 81]
theorem isLocal_detBehavior {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : X → A) (g : Y → B) : IsLocal (detBehavior f g) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ f, fun _ ↦ g, by simp, by simp, fun _ _ _ _ ↦ by simp⟩

@[category API, AMS 52 81]
theorem isNonSignalling_of_isLocal {X Y A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {p : BipartiteBehavior X Y A B} (hp : IsLocal p) :
    IsNonSignalling p := by
  obtain ⟨k, w, f, g, hw, hsum, hrep⟩ := hp
  have hdet_nonneg : ∀ i x y a b, 0 ≤ detBehavior (f i) (g i) x y a b := by
    intro i x y a b; unfold detBehavior; split_ifs <;> norm_num
  have hdet_sumB : ∀ i x y a,
      ∑ b, detBehavior (f i) (g i) x y a b = if f i x = a then 1 else 0 := by
    intro i x y a
    simp only [detBehavior]
    by_cases hfx : f i x = a
    · simp [hfx]
    · simp [hfx]
  have hdet_sumA : ∀ i x y b,
      ∑ a, detBehavior (f i) (g i) x y a b = if g i y = b then 1 else 0 := by
    intro i x y b
    simp only [detBehavior]
    by_cases hgy : g i y = b
    · simp [hgy]
    · simp [hgy]
  refine ⟨⟨fun x y a b ↦ ?_, fun x y ↦ ?_⟩, fun x y y' a ↦ ?_, fun x x' y b ↦ ?_⟩
  · rw [hrep]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hdet_nonneg i x y a b)
  · simp_rw [hrep]
    calc ∑ a, ∑ b, ∑ i, w i * detBehavior (f i) (g i) x y a b
        = ∑ a, ∑ i, w i * ∑ b, detBehavior (f i) (g i) x y a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, w i * ∑ a, ∑ b, detBehavior (f i) (g i) x y a b := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, w i * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hdet_sumB]
      _ = 1 := by simpa using hsum
  · calc ∑ b, p x y a b
        = ∑ i, w i * ∑ b, detBehavior (f i) (g i) x y a b := by
          simp_rw [hrep]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, w i * ∑ b, detBehavior (f i) (g i) x y' a b := by
          simp_rw [hdet_sumB]
      _ = ∑ b, p x y' a b := by
          simp_rw [hrep]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  · calc ∑ a, p x y a b
        = ∑ i, w i * ∑ a, detBehavior (f i) (g i) x y a b := by
          simp_rw [hrep]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, w i * ∑ a, detBehavior (f i) (g i) x' y a b := by
          simp_rw [hdet_sumA]
      _ = ∑ a, p x' y a b := by
          simp_rw [hrep]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]

@[category API, AMS 15 81]
theorem bornBehavior_isNonSignalling {I J X Y A B : Type*}
    [Fintype I] [Fintype J] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]
    {ρ : Operator (I × J)} {M : X → A → Operator I} {N : Y → B → Operator J}
    (hρ : IsDensityMatrix ρ) (hM : ∀ x, IsPOVM (M x)) (hN : ∀ y, IsPOVM (N y)) :
    IsNonSignalling (bornBehavior ρ M N) := by
  have hsumR : ∀ (U : Operator I) (V : B → Operator J),
      ∑ b, (U ⊗ₖ V b) = U ⊗ₖ (∑ b, V b) := by
    intro U V; ext i j
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hsumL : ∀ (U : A → Operator I) (V : Operator J),
      ∑ a, (U a ⊗ₖ V) = (∑ a, U a) ⊗ₖ V := by
    intro U V; ext i j
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine ⟨⟨fun x y a b ↦ ?_, fun x y ↦ ?_⟩, fun x y y' a ↦ ?_, fun x x' y b ↦ ?_⟩
  · exact (trace_mul_posSemidef_nonneg hρ.1 (((hM x).1 a).kronecker ((hN y).1 b))).1
  · simp only [bornBehavior, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      hsumR, (hN y).2, hsumL, (hM x).2, Matrix.one_kronecker_one, mul_one, hρ.2, Complex.one_re]
  · simp only [bornBehavior, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      hsumR, (hN y).2, (hN y').2]
  · simp only [bornBehavior, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      hsumL, (hM x).2, (hM x').2]

/-- A finite convex combination of local behaviors is local. -/
@[category API, AMS 52 81]
private lemma isLocal_convex_comb {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    {m : ℕ} {c : Fin m → ℝ} {q : Fin m → BipartiteBehavior X Y A B}
    (hc : ∀ j, 0 ≤ c j) (hcsum : ∑ j, c j = 1) (hq : ∀ j, IsLocal (q j)) :
    IsLocal (fun x y a b ↦ ∑ j, c j * q j x y a b) := by
  choose k w f g hw hws hrep using hq
  let idx := (j : Fin m) × Fin (k j)
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  refine ⟨Fintype.card idx, fun r ↦ c (e r).1 * w (e r).1 (e r).2,
    fun r ↦ f (e r).1 (e r).2, fun r ↦ g (e r).1 (e r).2, ?_, ?_, ?_⟩
  · intro r
    exact mul_nonneg (hc _) (hw _ _)
  · rw [Fintype.sum_equiv e _ (fun s : idx ↦ c s.1 * w s.1 s.2) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum, hws, mul_one, hcsum]
  · intro x y a b
    rw [Fintype.sum_equiv e _
      (fun s : idx ↦ c s.1 * w s.1 s.2 * detBehavior (f s.1 s.2) (g s.1 s.2) x y a b)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrep j x y a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Any product of local stochastic response distributions is a local behavior. -/
@[category API, AMS 52 81]
private lemma isLocal_product_stochastic {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {qA : X → A → ℝ} {qB : Y → B → ℝ}
    (hqA0 : ∀ x a, 0 ≤ qA x a) (hqA1 : ∀ x, ∑ a, qA x a = 1)
    (hqB0 : ∀ y b, 0 ≤ qB y b) (hqB1 : ∀ y, ∑ b, qB y b = 1) :
    IsLocal (fun x y a b ↦ qA x a * qB y b) := by
  let S := (X → A) × (Y → B)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let wS : S → ℝ := fun fg ↦ (∏ x, qA x (fg.1 x)) * (∏ y, qB y (fg.2 y))
  have hsumA : ∑ f : X → A, ∏ x, qA x (f x) = 1 := by
    rw [← Fintype.prod_sum]; simp [hqA1]
  have hsumB : ∑ g : Y → B, ∏ y, qB y (g y) = 1 := by
    rw [← Fintype.prod_sum]; simp [hqB1]
  have hmargA : ∀ x₀ a₀, ∑ f : X → A, (if f x₀ = a₀ then (1 : ℝ) else 0) * ∏ x, qA x (f x) =
      qA x₀ a₀ := by
    intro x₀ a₀
    let gA : X → A → ℝ := fun x a ↦ if x = x₀ then (if a = a₀ then qA x a else 0) else qA x a
    have hstep : ∀ f : X → A,
        (if f x₀ = a₀ then (1 : ℝ) else 0) * ∏ x, qA x (f x) = ∏ x, gA x (f x) := by
      intro f
      by_cases hfx : f x₀ = a₀
      · simp only [hfx, ite_true, one_mul]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        by_cases hx : x = x₀
        · subst hx; simp [gA, hfx]
        · simp [gA, hx]
      · simp only [hfx, ite_false, zero_mul]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [gA, hfx])
    simp_rw [hstep]
    rw [← Fintype.prod_sum]
    rw [Finset.prod_eq_single x₀]
    · simp [gA]
    · intro x _ hx
      simp [gA, hx, hqA1]
    · intro hx; exact (hx (Finset.mem_univ x₀)).elim
  have hmargB : ∀ y₀ b₀, ∑ g : Y → B, (if g y₀ = b₀ then (1 : ℝ) else 0) * ∏ y, qB y (g y) =
      qB y₀ b₀ := by
    intro y₀ b₀
    let gB : Y → B → ℝ := fun y b ↦ if y = y₀ then (if b = b₀ then qB y b else 0) else qB y b
    have hstep : ∀ g : Y → B,
        (if g y₀ = b₀ then (1 : ℝ) else 0) * ∏ y, qB y (g y) = ∏ y, gB y (g y) := by
      intro g
      by_cases hgy : g y₀ = b₀
      · simp only [hgy, ite_true, one_mul]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        by_cases hy : y = y₀
        · subst hy; simp [gB, hgy]
        · simp [gB, hy]
      · simp only [hgy, ite_false, zero_mul]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ y₀) (by simp [gB, hgy])
    simp_rw [hstep]
    rw [← Fintype.prod_sum]
    rw [Finset.prod_eq_single y₀]
    · simp [gB]
    · intro y _ hy
      simp [gB, hy, hqB1]
    · intro hy; exact (hy (Finset.mem_univ y₀)).elim
  refine ⟨Fintype.card S, fun r ↦ wS (e r), fun r ↦ (e r).1, fun r ↦ (e r).2, ?_, ?_, ?_⟩
  · intro r
    exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ hqA0 x _)
      (Finset.prod_nonneg fun y _ ↦ hqB0 y _)
  · rw [Fintype.sum_equiv e _ wS (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [wS, ← Finset.mul_sum, hsumB, mul_one, hsumA]
  · intro x y a b
    rw [Fintype.sum_equiv e _
      (fun fg : S ↦ wS fg * detBehavior fg.1 fg.2 x y a b) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hsplit : ∀ (f : X → A) (g : Y → B),
        wS (f, g) * detBehavior f g x y a b =
          ((if f x = a then (1 : ℝ) else 0) * ∏ x', qA x' (f x')) *
          ((if g y = b then (1 : ℝ) else 0) * ∏ y', qB y' (g y')) := by
      intro f g
      simp only [wS, detBehavior]
      by_cases hf : f x = a <;> by_cases hg : g y = b <;> simp [hf, hg]
    simp_rw [hsplit, ← Finset.mul_sum, hmargB, ← Finset.sum_mul, hmargA]

/-- Every separable bipartite quantum state is Bell-local. -/
@[category API, AMS 15 81]
theorem isBellLocalState_of_isSeparable {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {ρ : Operator (I × J)} (hsep : IsSeparable ρ) : IsBellLocalState ρ := by
  obtain ⟨k, p, X, Y, hp0, hpsum, hX, hY, rfl⟩ := hsep
  intro nX nY nA nB M N hM hN
  have hborn : bornBehavior (∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)) M N =
      fun x y a b ↦ ∑ i, p i * ((X i * M x a).trace.re * (Y i * N y b).trace.re) := by
    ext x y a b
    simp only [bornBehavior, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.re_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXi := trace_mul_posSemidef_nonneg (hX i).1 ((hM x).1 a)
    simp [Complex.mul_re, hXi.2]
  rw [hborn]
  refine isLocal_convex_comb hp0 hpsum fun i ↦ ?_
  refine isLocal_product_stochastic
    (fun x a ↦ (trace_mul_posSemidef_nonneg (hX i).1 ((hM x).1 a)).1)
    (fun x ↦ ?_)
    (fun y b ↦ (trace_mul_posSemidef_nonneg (hY i).1 ((hN y).1 b)).1)
    (fun y ↦ ?_)
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, (hM x).2, mul_one,
      (hX i).2, Complex.one_re]
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, (hN y).2, mul_one,
      (hY i).2, Complex.one_re]

@[category API, AMS 81]
theorem isCausalStrategy_one {X A : Type*} (f : (Fin 1 → X) → (Fin 1 → A)) :
    IsCausalStrategy f := by
  intro t x x' h
  have hxx' : x = x' := by
    ext s
    exact h s (by omega)
  rw [hxx']

@[category API, AMS 81 94]
theorem isOneBitCommBehavior_of_isLocal {X Y A B : Type*} [DecidableEq A] [DecidableEq B]
    {p : BipartiteBehavior X Y A B} (hp : IsLocal p) : IsOneBitCommBehavior p := by
  obtain ⟨k, w, f, g, hw, hsum, hrep⟩ := hp
  refine ⟨k, w, fun i ↦ detBehavior (f i) (g i), hw, hsum, fun i ↦ Or.inl ?_, hrep⟩
  exact ⟨fun _ ↦ 0, f i, fun y _ ↦ g i y, rfl⟩

@[category API, AMS 81 94]
theorem isSimulableByBox_of_isLocal {U V R S X Y A B : Type*}
    [Fintype R] [Fintype S] [Nonempty U] [Nonempty V] [DecidableEq A] [DecidableEq B]
    {box : BipartiteBehavior U V R S} (hbox : IsCondProb box)
    {p : BipartiteBehavior X Y A B} (hp : IsLocal p) :
    IsSimulableByBox box p := by
  obtain ⟨u0⟩ := ‹Nonempty U›
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨k, w, f, g, hw, hsum, hrep⟩ := hp
  refine ⟨k, w, fun _ _ ↦ u0, fun _ _ ↦ v0, fun i x _ ↦ f i x, fun i y _ ↦ g i y, hw, hsum, ?_⟩
  intro x y a b
  rw [hrep]
  congr 1; ext i
  have hwired : wiredBehavior box (fun _ ↦ u0) (fun _ ↦ v0)
      (fun x _ ↦ f i x) (fun y _ ↦ g i y) x y a b = detBehavior (f i) (g i) x y a b := by
    simp only [wiredBehavior, detBehavior]
    by_cases h : f i x = a ∧ g i y = b
    · simp [h, hbox.2 u0 v0]
    · simp [h]
  rw [hwired]

@[category test, AMS 52 81]
theorem isNonSignalling_prBox : IsNonSignalling prBox := by
  refine ⟨⟨fun x y a b ↦ ?_, fun x y ↦ ?_⟩, fun x y y' a ↦ ?_, fun x x' y b ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> norm_num [prBox]
  · fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_two, prBox]
  · fin_cases x <;> fin_cases y <;> fin_cases y' <;> fin_cases a <;>
      norm_num [Fin.sum_univ_two, prBox]
  · fin_cases x <;> fin_cases x' <;> fin_cases y <;> fin_cases b <;>
      norm_num [Fin.sum_univ_two, prBox]

/-- The CHSH Bell inequality holds for every local behavior with local bound $2$. -/
@[category test, AMS 52 81]
theorem chsh_isBellInequality : IsBellInequality chshCoeffs 2 := by
  intro p ⟨k, w, f, g, hw, hsum, hrep⟩
  have hdet : ∀ (f0 g0 : Fin 2 → Fin 2), bellFunctional chshCoeffs (detBehavior f0 g0) ≤ 2 := by
    intro f0 g0
    have hval : bellFunctional chshCoeffs (detBehavior f0 g0) =
        ∑ x : Fin 2, ∑ y : Fin 2, chshCoeffs x y (f0 x) (g0 y) := by
      simp only [bellFunctional, detBehavior]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single (f0 x)]
      · rw [Finset.sum_eq_single (g0 y)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hval]
    generalize hf0 : f0 0 = a0
    generalize hf1 : f0 1 = a1
    generalize hg0 : g0 0 = b0
    generalize hg1 : g0 1 = b1
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      norm_num [Fin.sum_univ_two, chshCoeffs, hf0, hf1, hg0, hg1]
  have hlin : bellFunctional chshCoeffs p =
      ∑ i, w i * bellFunctional chshCoeffs (detBehavior (f i) (g i)) := by
    simp only [bellFunctional, hrep, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y; arg 2; ext a
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hlin]
  calc ∑ i, w i * bellFunctional chshCoeffs (detBehavior (f i) (g i))
      ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hdet (f i) (g i)) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The PR-box achieves the algebraic CHSH value $4$ and is therefore nonlocal. -/
@[category test, AMS 52 81]
theorem chsh_prBox_and_not_isLocal :
    bellFunctional chshCoeffs prBox = 4 ∧ ¬ IsLocal prBox := by
  have h4 : bellFunctional chshCoeffs prBox = 4 := by
    norm_num [bellFunctional, Fin.sum_univ_two, chshCoeffs, prBox]
  refine ⟨h4, fun hloc ↦ ?_⟩
  have hle := chsh_isBellInequality prBox hloc
  linarith

@[category API, AMS 15 81]
theorem isMultiQuantumBehavior_of_real {N : ℕ} {nX nA : Fin N → ℕ}
    {p : MultiBehavior (fun i ↦ Fin (nX i)) (fun i ↦ Fin (nA i))}
    (hp : IsMultiRealQuantumBehavior p) : IsMultiQuantumBehavior p := by
  obtain ⟨d, ρ, M, hρ, _, hM, _, rfl⟩ := hp
  exact ⟨d, ρ, M, hρ, hM, rfl⟩

end Tests

end

end OpenQuantumProblem32
