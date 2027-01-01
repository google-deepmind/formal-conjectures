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
# Open Quantum Problem 49: Single-prover interactive proofs for quantum computations

**Problem:** Does every language $L \in \mathrm{BQP}$ admit a single-prover interactive proof
system with a fully classical randomized polynomial-time verifier, an honest polynomial-time
quantum prover (completeness $\ge 2/3$), and unconditional (information-theoretic) soundness
($\le 1/3$) against all cheating provers?

By $\mathrm{BQP} \subseteq \mathrm{PSPACE}$ and $\mathrm{IP} = \mathrm{PSPACE}$ [LFKN92, Sh92],
every language in $\mathrm{BQP}$ has a classical-verifier single-prover interactive proof when
the honest prover is allowed $\mathrm{PSPACE}$ power. The open problem asks whether the honest
prover's power can be restricted to $\mathrm{BQP}$ while keeping the verifier entirely classical
and preserving unconditional soundness.

Several relaxations are known:
* **Almost-classical verifier (constant quantum register):** Aharonov, Ben-Or, Eban, and Mahadev
  [ABEM17] and Broadbent, Fitzsimons, and Kashefi [BFK09] construct protocols (including blind
  verification) where the verifier only manipulates a constant number of qubits.
* **Fully classical verifier with two entangled provers:** Reichardt, Unger, and Vazirani [RUV13]
  achieve classical verification of $\mathrm{BQP}$ using two non-communicating entangled
  $\mathrm{BQP}$ provers with unconditional soundness.
* **Computational soundness (cryptographic assumptions):** Mahadev [Ma18] constructs a
  single-prover fully classical verification protocol for $\mathrm{BQP}$ whose soundness holds
  against computationally bounded provers assuming the hardness of Learning With Errors (LWE).

Note: On the Open Quantum Problems website this entry is listed as Problem 45 (a duplicate
number); in Formal Conjectures it is numbered Problem 49.

*References:*
* Open Quantum Problems, Problem 49:
  <https://oqp.iqoqi.oeaw.ac.at/single-prover-interactive-proofs-for-quantum-computations>
  and [master list](https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems).
* [LFKN92] C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive
  proof systems*, J. ACM 39 (1992), no. 4, 859–868.
* [Sh92] A. Shamir, *IP = PSPACE*, J. ACM 39 (1992), no. 4, 869–877.
* [ABEM17] D. Aharonov, M. Ben-Or, E. Eban, and U. Mahadev, *Interactive proofs for quantum
  computations*, [arXiv:1704.04487](https://arxiv.org/abs/1704.04487).
* [BFK09] A. Broadbent, J. Fitzsimons, and E. Kashefi, *Universal blind quantum computation*,
  FOCS 2009, [arXiv:0807.4154](https://arxiv.org/abs/0807.4154).
* [RUV13] B. W. Reichardt, F. Unger, and U. Vazirani, *Classical command of quantum systems*,
  Nature 496 (2013), 456–460, [arXiv:1209.0449](https://arxiv.org/abs/1209.0449).
* [Ma18] U. Mahadev, *Classical verification of quantum computations*, FOCS 2018,
  [arXiv:1804.01082](https://arxiv.org/abs/1804.01082).
* [GKK19] A. Gheorghiu, T. Kapourniotis, and E. Kashefi, *Verification of quantum computation:
  an overview of existing approaches*, Theory Comput. Syst. 63 (2019), 715–808,
  [arXiv:1709.06984](https://arxiv.org/abs/1709.06984).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace OpenQuantumProblem49

/-! ## Universal quantum circuits and `BQP` -/

/-- Elementary gates from the universal Clifford+$T$ gate set acting on qubit indices in `ℕ`.
Out-of-range indices (or a `cnot` with equal control and target) act as the identity. -/
inductive ElementaryGate where
  | hadamard (target : ℕ)
  | tGate (target : ℕ)
  | cnot (control target : ℕ)
  deriving DecidableEq

/-- Canonical encoding of `ElementaryGate` into `ℕ × ℕ × ℕ`. -/
def ElementaryGate.toTriple : ElementaryGate → ℕ × ℕ × ℕ
  | .hadamard t => (0, t, 0)
  | .tGate t => (1, t, 0)
  | .cnot c t => (2, c, t)

/-- Partial inverse of `ElementaryGate.toTriple`. -/
def ElementaryGate.ofTriple : ℕ × ℕ × ℕ → Option ElementaryGate
  | (0, t, 0) => some (.hadamard t)
  | (1, t, 0) => some (.tGate t)
  | (2, c, t) => some (.cnot c t)
  | _ => none

@[category API, AMS 68 81]
instance : BitstringEncoding ElementaryGate :=
  BitstringEncoding.ofLeftInverse ElementaryGate.toTriple ElementaryGate.ofTriple fun g => by
    cases g <;> rfl

/-- A finite quantum circuit over the Clifford+$T$ gate set on `numQubits` qubits. -/
structure QuantumCircuit where
  /-- Total number of qubits in the register. -/
  numQubits : ℕ
  /-- Sequence of elementary gates applied in order. -/
  gates : List ElementaryGate

@[category API, AMS 68 81]
instance : BitstringEncoding QuantumCircuit :=
  BitstringEncoding.ofLeftInverse
    (fun c => (c.numQubits, c.gates))
    (fun p => some ⟨p.1, p.2⟩)
    (fun _ => rfl)

/-- A pure quantum state vector on `m` qubits in the computational basis $\{0, 1\}^m$. -/
abbrev StateVec (m : ℕ) := (Fin m → Bool) → ℂ

/-- Squared Euclidean norm $\sum_{z \in \{0,1\}^m} |\psi(z)|^2$ of an $m$-qubit state vector. -/
noncomputable def normSq {m : ℕ} (ψ : StateVec m) : ℝ :=
  ∑ z : Fin m → Bool, ‖ψ z‖ ^ 2

/-- Computational basis state $|z\rangle$ on `m` qubits. -/
def basisVec {m : ℕ} (z : Fin m → Bool) : StateVec m :=
  fun w => if w = z then 1 else 0

/-- Classical input bitstring `x` padded with `false` ($|0\rangle$) ancillas to `m` qubits. -/
def inputBasis (m : ℕ) (x : List Bool) : Fin m → Bool :=
  fun i => x.getD i.val false

/-- The phase factor $e^{i\pi/4} = (1 + i)/\sqrt{2}$ of the $T$ gate. -/
noncomputable def tPhase : ℂ :=
  ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)

/-- Apply one elementary Clifford+$T$ gate to an $m$-qubit state vector. -/
noncomputable def applyGate (m : ℕ) (g : ElementaryGate) (ψ : StateVec m) : StateVec m :=
  match g with
  | .hadamard k =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      fun z =>
        ((Real.sqrt 2 : ℂ)⁻¹) *
          (ψ (Function.update z i false) +
            (if z i then (-1 : ℂ) else 1) * ψ (Function.update z i true))
    else ψ
  | .tGate k =>
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      fun z => if z i then tPhase * ψ z else ψ z
    else ψ
  | .cnot c t =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      let ic : Fin m := ⟨c, h.1⟩
      let it : Fin m := ⟨t, h.2.1⟩
      fun z => if z ic then ψ (Function.update z it (!z it)) else ψ z
    else ψ

/-- Apply a sequence of elementary gates in order to an $m$-qubit state vector. -/
noncomputable def applyGateList (m : ℕ) (gates : List ElementaryGate) (ψ : StateVec m) :
    StateVec m :=
  gates.foldl (fun s g => applyGate m g s) ψ

/-- Evaluate a quantum circuit on a classical input bitstring `x` (padded with $|0\rangle$
ancillas) and return the probability of measuring `true` ($|1\rangle$) on qubit `0`. -/
noncomputable def acceptProb (c : QuantumCircuit) (x : List Bool) : ℝ :=
  if h0 : 0 < c.numQubits then
    let ψ := applyGateList c.numQubits c.gates (basisVec (inputBasis c.numQubits x))
    ∑ z : Fin c.numQubits → Bool, if z ⟨0, h0⟩ then ‖ψ z‖ ^ 2 else 0
  else 0

/-- A uniform polynomial-size family of Clifford+$T$ quantum circuits: `gen` takes the input
length in unary (`List.replicate n true`), runs in classical polynomial time, and outputs a
circuit with `max 1 n ≤ numQubits ≤ p(n)` and `gates.length ≤ p(n)`. -/
def IsUniformPolyQuantumFamily (gen : List Bool → QuantumCircuit) : Prop :=
  ComplexityTheory.IsPolyTime gen ∧
  ∃ p : Polynomial ℕ, ∀ n : ℕ,
    max 1 n ≤ (gen (List.replicate n true)).numQubits ∧
    (gen (List.replicate n true)).numQubits ≤ p.eval n ∧
    (gen (List.replicate n true)).gates.length ≤ p.eval n

/-- The complexity class `BQP` (bounded-error quantum polynomial time): decision problems
decidable with error at most `1/3` by a uniform polynomial-size Clifford+$T$ circuit family. -/
def BQP : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ gen : List Bool → QuantumCircuit,
      IsUniformPolyQuantumFamily gen ∧
      ∀ x : List Bool,
        let c := gen (List.replicate x.length true)
        (L x = true → (2 : ℝ) / 3 ≤ acceptProb c x) ∧
        (L x = false → acceptProb c x ≤ (1 : ℝ) / 3) }

/-! ## Classical randomized verifiers and single-prover interactive proofs -/

/-- A classical randomized interactive verifier exchanging classical bitstrings with a single
prover. Each prover reply is truncated to `msgLen(|x|)` bits so the transcript size remains
bounded by `rounds(|x|) * msgLen(|x|)`. -/
structure ClassicalVerifier where
  /-- Number of interaction rounds as a polynomial in `|x|`. -/
  rounds : Polynomial ℕ
  /-- Number of random bits as a polynomial in `|x|`. -/
  randLen : Polynomial ℕ
  /-- Maximum message length per round as a polynomial in `|x|`. -/
  msgLen : Polynomial ℕ
  /-- Given `(x, randBits, proverMsgsSoFar)`, produces the verifier's next message. -/
  nextMsg : (List Bool × List Bool × List (List Bool)) → List Bool
  /-- Given `(x, randBits, fullProverMsgs)`, outputs accept (`true`) or reject (`false`). -/
  decide : (List Bool × List Bool × List (List Bool)) → Bool

/-- A classical verifier runs in polynomial time if both its message-generation function and its
final decision predicate are polynomial-time computable. -/
def ClassicalVerifier.IsPolyTime (V : ClassicalVerifier) : Prop :=
  ComplexityTheory.IsPolyTime V.nextMsg ∧ ComplexityTheory.IsPolyTime V.decide

/-- Run `t` rounds of interaction between verifier `V` (on input `x` and random tape `r`) and a
deterministic prover strategy `P` mapping the verifier's messages so far to the next reply.
Returns `(verifierMsgs, proverMsgs)`. -/
def runDetInteraction (V : ClassicalVerifier) (x r : List Bool)
    (P : List (List Bool) → List Bool) : ℕ → List (List Bool) × List (List Bool)
  | 0 => ([], [])
  | t + 1 =>
    let res := runDetInteraction V x r P t
    let a := (V.nextMsg (x, r, res.2)).take (V.msgLen.eval x.length)
    let vMsgs' := res.1 ++ [a]
    let b := (P vMsgs').take (V.msgLen.eval x.length)
    (vMsgs', res.2 ++ [b])

/-- Acceptance probability of classical verifier `V` on input `x` interacting with deterministic
prover strategy `P`. For a single prover exchanging classical messages with a classical verifier,
the supremum over arbitrary randomized or quantum cheating provers equals the supremum over
deterministic strategies `P`. -/
noncomputable def detAcceptProb (V : ClassicalVerifier) (P : List (List Bool) → List Bool)
    (x : List Bool) : ℝ :=
  let m := V.randLen.eval x.length
  let R := V.rounds.eval x.length
  ((Finset.univ.filter fun r : Fin m → Bool =>
      V.decide (x, List.ofFn r, (runDetInteraction V x (List.ofFn r) P R).2) = true).card : ℝ) /
    (2 : ℝ) ^ m

/-- The complexity class `IP`: languages admitting a classical randomized polynomial-time
interactive proof with completeness `≥ 2/3` (for some unbounded prover) and unconditional
soundness `≤ 1/3` (against all cheating provers). -/
def IP : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ V : ClassicalVerifier, V.IsPolyTime ∧
      ∀ x : List Bool,
        (L x = true → ∃ P, (2 : ℝ) / 3 ≤ detAcceptProb V P x) ∧
        (L x = false → ∀ P, detAcceptProb V P x ≤ (1 : ℝ) / 3) }

/-! ## Stateful polynomial-time quantum honest provers (`ClassicalQPIP`) -/

/-- Project an $m$-qubit state vector onto the computational basis subspace where the first
$\ell$ qubits equal `b : Fin ℓ → Bool` (keeping the unnormalized post-measurement state so its
squared norm equals the exact Born probability of outcome `b`). -/
def projectPrefix (m ℓ : ℕ) (b : Fin ℓ → Bool) (ψ : StateVec m) : StateVec m :=
  fun z => if ∀ j : Fin ℓ, (hj : j.val < m) → z ⟨j.val, hj⟩ = b j then ψ z else 0

/-- A stateful quantum interactive prover with polynomial-size workspace `numQubits(|x|)` and
message width `msgWidth(|x|)`. At round `t`, given `(x, t, verifierMsgs, proverMsgs)`, the
prover's classical controller generates a Clifford+$T$ circuit `roundCircuit`, applies it to its
quantum register, and measures the first `msgWidth(|x|)` qubits to produce its classical reply
while retaining the post-measurement quantum state for future rounds. -/
structure HonestQuantumProver where
  /-- Workspace qubit count as a polynomial in `|x|`. -/
  numQubits : Polynomial ℕ
  /-- Measured message width as a polynomial in `|x|`. -/
  msgWidth : Polynomial ℕ
  /-- Per-round gate count bound as a polynomial in `|x|`. -/
  gateBound : Polynomial ℕ
  /-- Classical circuit generator taking `(x, roundIdx, verifierMsgs, proverMsgs)`. -/
  roundCircuit : (List Bool × ℕ × List (List Bool) × List (List Bool)) → QuantumCircuit

/-- Polynomial-time uniformity condition for an honest quantum interactive prover. -/
def HonestQuantumProver.IsPolyTime (P : HonestQuantumProver) : Prop :=
  ComplexityTheory.IsPolyTime P.roundCircuit ∧
  (∀ n : ℕ, P.msgWidth.eval n ≤ P.numQubits.eval n) ∧
  (∀ x t vMsgs pMsgs,
    (P.roundCircuit (x, t, vMsgs, pMsgs)).gates.length ≤ P.gateBound.eval x.length)

/-- Conditional (unnormalized) acceptance probability of verifier `V` interacting with honest
quantum prover `P` on input `x` and fixed random tape `r`, starting from round `t` with `rem`
rounds remaining and unnormalized quantum state `ψ`. -/
noncomputable def quantumAcceptWeight (V : ClassicalVerifier) (P : HonestQuantumProver)
    (q ℓ : ℕ) (x r : List Bool) :
    ℕ → ℕ → List (List Bool) → List (List Bool) → StateVec q → ℝ
  | 0, _, _, pMsgs, ψ =>
    if V.decide (x, r, pMsgs) then normSq ψ else 0
  | rem + 1, t, vMsgs, pMsgs, ψ =>
    let a := (V.nextMsg (x, r, pMsgs)).take (V.msgLen.eval x.length)
    let vMsgs' := vMsgs ++ [a]
    let c := P.roundCircuit (x, t, vMsgs', pMsgs)
    let ψ' := applyGateList q c.gates ψ
    ∑ b : Fin ℓ → Bool,
      quantumAcceptWeight V P q ℓ x r rem (t + 1) vMsgs'
        (pMsgs ++ [(List.ofFn b).take (V.msgLen.eval x.length)])
        (projectPrefix q ℓ b ψ')

/-- Acceptance probability of classical verifier `V` on input `x` interacting with stateful
quantum honest prover `P` initialized in $|0\cdots 0\rangle$. -/
noncomputable def quantumAcceptProb (V : ClassicalVerifier) (P : HonestQuantumProver)
    (x : List Bool) : ℝ :=
  let m := V.randLen.eval x.length
  let R := V.rounds.eval x.length
  let q := P.numQubits.eval x.length
  let ℓ := P.msgWidth.eval x.length
  let ψ₀ : StateVec q := basisVec (fun _ => false)
  (∑ r : Fin m → Bool, quantumAcceptWeight V P q ℓ x (List.ofFn r) R 0 [] [] ψ₀) /
    (2 : ℝ) ^ m

/-- Languages admitting a single-prover classical-verifier interactive proof with a
polynomial-time quantum honest prover (completeness `≥ 2/3`) and unconditional soundness
(`≤ 1/3`) against all computationally unbounded cheating provers. -/
def ClassicalQPIP : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (V : ClassicalVerifier) (P : HonestQuantumProver),
      V.IsPolyTime ∧ P.IsPolyTime ∧
      ∀ x : List Bool,
        (L x = true → (2 : ℝ) / 3 ≤ quantumAcceptProb V P x) ∧
        (L x = false → ∀ P' : List (List Bool) → List Bool,
          detAcceptProb V P' x ≤ (1 : ℝ) / 3) }

/-! ## Two-prover classical-verifier entangled protocols (Reichardt–Unger–Vazirani) -/

/-- A classical randomized verifier interacting with two non-communicating provers. -/
structure TwoProverVerifier where
  /-- Number of interaction rounds as a polynomial in `|x|`. -/
  rounds : Polynomial ℕ
  /-- Number of random bits as a polynomial in `|x|`. -/
  randLen : Polynomial ℕ
  /-- Maximum message length per round as a polynomial in `|x|`. -/
  msgLen : Polynomial ℕ
  /-- Next message to prover 1 given `(x, randBits, prover1Msgs, prover2Msgs)`. -/
  nextMsg₁ : (List Bool × List Bool × List (List Bool) × List (List Bool)) → List Bool
  /-- Next message to prover 2 given `(x, randBits, prover1Msgs, prover2Msgs)`. -/
  nextMsg₂ : (List Bool × List Bool × List (List Bool) × List (List Bool)) → List Bool
  /-- Final acceptance decision given `(x, randBits, prover1Msgs, prover2Msgs)`. -/
  decide : (List Bool × List Bool × List (List Bool) × List (List Bool)) → Bool

/-- Polynomial-time condition for a two-prover classical verifier. -/
def TwoProverVerifier.IsPolyTime (V : TwoProverVerifier) : Prop :=
  ComplexityTheory.IsPolyTime V.nextMsg₁ ∧
  ComplexityTheory.IsPolyTime V.nextMsg₂ ∧
  ComplexityTheory.IsPolyTime V.decide

/-- A bipartite pure state on `Fin d₁ × Fin d₂`. -/
abbrev BipartiteState (d₁ d₂ : ℕ) := (Fin d₁ × Fin d₂) → ℂ

/-- Squared norm of a bipartite pure state. -/
noncomputable def bipartiteNormSq {d₁ d₂ : ℕ} (ψ : BipartiteState d₁ d₂) : ℝ :=
  ∑ p : Fin d₁ × Fin d₂, ‖ψ p‖ ^ 2

/-- Apply local linear operators `A ⊗ B` to a bipartite pure state `ψ`. -/
def applyLocalOps {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (ψ : BipartiteState d₁ d₂) :
    BipartiteState d₁ d₂ :=
  fun p => ∑ i' : Fin d₁, ∑ j' : Fin d₂, A p.1 i' * B p.2 j' * ψ (i', j')

/-- A general finite-dimensional non-communicating entangled two-prover strategy: the provers
share a normalized bipartite state `ψ₀` on $\mathbb{C}^{d_1} \otimes \mathbb{C}^{d_2}$, and at
each round each prover applies an arbitrary local quantum instrument (Kraus family summing to
the identity) depending only on its own local transcript. -/
structure EntangledTwoProverStrategy (ℓ : ℕ) where
  /-- Local Hilbert space dimension of prover 1. -/
  d₁ : ℕ
  /-- Local Hilbert space dimension of prover 2. -/
  d₂ : ℕ
  /-- Shared initial entangled state. -/
  initState : BipartiteState d₁ d₂
  /-- Normalization of the shared initial state. -/
  init_norm : bipartiteNormSq initState = 1
  /-- Local quantum instrument of prover 1 given its local transcript `(vMsgs₁, pMsgs₁)`. -/
  inst₁ :
    (List (List Bool) × List (List Bool)) →
      (Fin ℓ → Bool) → Matrix (Fin d₁) (Fin d₁) ℂ
  /-- Completeness of prover 1's local instrument: $\sum_b A_b^\dagger A_b = I$. -/
  inst₁_complete : ∀ h, ∑ b : Fin ℓ → Bool, (inst₁ h b)ᴴ * inst₁ h b = 1
  /-- Local quantum instrument of prover 2 given its local transcript `(vMsgs₂, pMsgs₂)`. -/
  inst₂ :
    (List (List Bool) × List (List Bool)) →
      (Fin ℓ → Bool) → Matrix (Fin d₂) (Fin d₂) ℂ
  /-- Completeness of prover 2's local instrument: $\sum_b B_b^\dagger B_b = I$. -/
  inst₂_complete : ∀ h, ∑ b : Fin ℓ → Bool, (inst₂ h b)ᴴ * inst₂ h b = 1

/-- Conditional acceptance weight of a two-prover verifier `V` interacting with an entangled
two-prover strategy `S`. -/
noncomputable def twoProverAcceptWeight {ℓ : ℕ} (V : TwoProverVerifier)
    (S : EntangledTwoProverStrategy ℓ) (x r : List Bool) :
    ℕ → List (List Bool) → List (List Bool) → List (List Bool) → List (List Bool) →
    BipartiteState S.d₁ S.d₂ → ℝ
  | 0, _, _, p₁, p₂, ψ =>
    if V.decide (x, r, p₁, p₂) then bipartiteNormSq ψ else 0
  | rem + 1, v₁, v₂, p₁, p₂, ψ =>
    let a₁ := (V.nextMsg₁ (x, r, p₁, p₂)).take (V.msgLen.eval x.length)
    let a₂ := (V.nextMsg₂ (x, r, p₁, p₂)).take (V.msgLen.eval x.length)
    let v₁' := v₁ ++ [a₁]
    let v₂' := v₂ ++ [a₂]
    ∑ b₁ : Fin ℓ → Bool, ∑ b₂ : Fin ℓ → Bool,
      twoProverAcceptWeight V S x r rem v₁' v₂'
        (p₁ ++ [(List.ofFn b₁).take (V.msgLen.eval x.length)])
        (p₂ ++ [(List.ofFn b₂).take (V.msgLen.eval x.length)])
        (applyLocalOps (S.inst₁ (v₁', p₁) b₁) (S.inst₂ (v₂', p₂) b₂) ψ)

/-- Acceptance probability of two-prover verifier `V` on input `x` with entangled strategy `S`. -/
noncomputable def twoProverAcceptProb {ℓ : ℕ} (V : TwoProverVerifier)
    (S : EntangledTwoProverStrategy ℓ) (x : List Bool) : ℝ :=
  let m := V.randLen.eval x.length
  let R := V.rounds.eval x.length
  (∑ r : Fin m → Bool,
      twoProverAcceptWeight V S x (List.ofFn r) R [] [] [] [] S.initState) /
    (2 : ℝ) ^ m

/-- Initial state of `e` shared EPR pairs $|\Phi^+\rangle^{\otimes e}$ padded with $|0\rangle$
ancillas on two local registers of `q₁` and `q₂` qubits. -/
noncomputable def eprInitState (q₁ q₂ e : ℕ) :
    (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ :=
  fun z =>
    if (∀ j : Fin e, (hj₁ : j.val < q₁) → (hj₂ : j.val < q₂) →
        z.1 ⟨j.val, hj₁⟩ = z.2 ⟨j.val, hj₂⟩) ∧
       (∀ i : Fin q₁, e ≤ i.val → z.1 i = false) ∧
       (∀ i : Fin q₂, e ≤ i.val → z.2 i = false) then
      ((Real.sqrt 2 : ℂ)⁻¹) ^ e
    else 0

/-- Apply a gate sequence to the first (resp. second) register of a bipartite qubit state. -/
noncomputable def applyLeftGates (q₁ q₂ : ℕ) (gates : List ElementaryGate)
    (ψ : (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ) :
    (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ :=
  fun p => applyGateList q₁ gates (fun z₁ => ψ (z₁, p.2)) p.1

/-- Apply a gate sequence to the second register of a bipartite qubit state. -/
noncomputable def applyRightGates (q₁ q₂ : ℕ) (gates : List ElementaryGate)
    (ψ : (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ) :
    (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ :=
  fun p => applyGateList q₂ gates (fun z₂ => ψ (p.1, z₂)) p.2

/-- Project both local registers onto prefix outcomes `b₁, b₂ : Fin ℓ → Bool`. -/
def projectBipartitePrefix (q₁ q₂ ℓ : ℕ) (b₁ b₂ : Fin ℓ → Bool)
    (ψ : (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ) :
    (Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ :=
  fun p =>
    if (∀ j : Fin ℓ, (hj₁ : j.val < q₁) → p.1 ⟨j.val, hj₁⟩ = b₁ j) ∧
       (∀ j : Fin ℓ, (hj₂ : j.val < q₂) → p.2 ⟨j.val, hj₂⟩ = b₂ j) then
      ψ p
    else 0

/-- A pair of honest polynomial-time quantum provers sharing `eprCount(|x|)` EPR pairs. -/
structure HonestTwoProver where
  /-- Number of shared EPR pairs as a polynomial in `|x|`. -/
  eprCount : Polynomial ℕ
  /-- Honest quantum prover 1. -/
  prover₁ : HonestQuantumProver
  /-- Honest quantum prover 2. -/
  prover₂ : HonestQuantumProver

/-- Polynomial-time uniformity for an honest entangled two-prover pair. -/
def HonestTwoProver.IsPolyTime (P : HonestTwoProver) : Prop :=
  P.prover₁.IsPolyTime ∧ P.prover₂.IsPolyTime ∧
  (∀ n : ℕ, P.eprCount.eval n ≤ P.prover₁.numQubits.eval n) ∧
  (∀ n : ℕ, P.eprCount.eval n ≤ P.prover₂.numQubits.eval n) ∧
  (∀ n : ℕ, P.prover₁.msgWidth.eval n = P.prover₂.msgWidth.eval n)

/-- Conditional acceptance weight for a classical verifier interacting with an honest entangled
two-prover pair. -/
noncomputable def honestTwoProverWeight (V : TwoProverVerifier) (P : HonestTwoProver)
    (q₁ q₂ ℓ : ℕ) (x r : List Bool) :
    ℕ → ℕ → List (List Bool) → List (List Bool) → List (List Bool) →
    List (List Bool) → ((Fin q₁ → Bool) × (Fin q₂ → Bool) → ℂ) → ℝ
  | 0, _, _, _, p₁, p₂, ψ =>
    if V.decide (x, r, p₁, p₂) then ∑ p, ‖ψ p‖ ^ 2 else 0
  | rem + 1, t, v₁, v₂, p₁, p₂, ψ =>
    let a₁ := (V.nextMsg₁ (x, r, p₁, p₂)).take (V.msgLen.eval x.length)
    let a₂ := (V.nextMsg₂ (x, r, p₁, p₂)).take (V.msgLen.eval x.length)
    let v₁' := v₁ ++ [a₁]
    let v₂' := v₂ ++ [a₂]
    let c₁ := P.prover₁.roundCircuit (x, t, v₁', p₁)
    let c₂ := P.prover₂.roundCircuit (x, t, v₂', p₂)
    let ψ' := applyRightGates q₁ q₂ c₂.gates (applyLeftGates q₁ q₂ c₁.gates ψ)
    ∑ b₁ : Fin ℓ → Bool, ∑ b₂ : Fin ℓ → Bool,
      honestTwoProverWeight V P q₁ q₂ ℓ x r rem (t + 1) v₁' v₂'
        (p₁ ++ [(List.ofFn b₁).take (V.msgLen.eval x.length)])
        (p₂ ++ [(List.ofFn b₂).take (V.msgLen.eval x.length)])
        (projectBipartitePrefix q₁ q₂ ℓ b₁ b₂ ψ')

/-- Acceptance probability of two-prover verifier `V` with honest entangled provers `P`. -/
noncomputable def honestTwoProverAcceptProb (V : TwoProverVerifier) (P : HonestTwoProver)
    (x : List Bool) : ℝ :=
  let m := V.randLen.eval x.length
  let R := V.rounds.eval x.length
  let q₁ := P.prover₁.numQubits.eval x.length
  let q₂ := P.prover₂.numQubits.eval x.length
  let ℓ := P.prover₁.msgWidth.eval x.length
  let e := P.eprCount.eval x.length
  (∑ r : Fin m → Bool,
      honestTwoProverWeight V P q₁ q₂ ℓ x (List.ofFn r) R 0 [] [] [] []
        (eprInitState q₁ q₂ e)) /
    (2 : ℝ) ^ m

/-- Languages admitting a fully classical two-prover interactive proof with honest entangled
`BQP` provers (completeness `≥ 2/3`) and unconditional soundness (`≤ 1/3`) against arbitrary
finite-dimensional non-communicating entangled cheating provers. -/
def ClassicalTwoProverQPIP : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (V : TwoProverVerifier) (P : HonestTwoProver),
      V.IsPolyTime ∧ P.IsPolyTime ∧
      ∀ x : List Bool,
        (L x = true → (2 : ℝ) / 3 ≤ honestTwoProverAcceptProb V P x) ∧
        (L x = false → ∀ (S : EntangledTwoProverStrategy (V.msgLen.eval x.length)),
          twoProverAcceptProb V S x ≤ (1 : ℝ) / 3) }

/-! ## Open Quantum Problem 49 and related theorems -/

/--
**Open Quantum Problem 49** (*Single-prover interactive proofs for quantum computations*).

Does every language in $\mathrm{BQP}$ admit a single-prover interactive proof with a fully
classical randomized polynomial-time verifier, an honest polynomial-time quantum prover
(completeness $\ge 2/3$), and unconditional soundness ($\le 1/3$) against all cheating provers?
-/
@[category research open, question, AMS 68 81 94]
theorem single_prover_classical_verification_of_bqp :
    BQP ⊆ ClassicalQPIP := by
  sorry

/--
When the honest prover is allowed unbounded ($\mathrm{PSPACE}$) power, every language in
$\mathrm{BQP}$ admits a single-prover classical-verifier interactive proof: this follows from
$\mathrm{BQP} \subseteq \mathrm{PSPACE}$ and $\mathrm{IP} = \mathrm{PSPACE}$ [LFKN92, Sh92].
-/
@[category research solved, AMS 68 81 94]
theorem single_prover_classical_verification_of_bqp.variants.bqp_subset_ip :
    BQP ⊆ IP := by
  sorry

/--
**Reichardt–Unger–Vazirani theorem** [RUV13]. Every language in $\mathrm{BQP}$ admits a
fully classical interactive proof with two non-communicating entangled $\mathrm{BQP}$ provers
and unconditional soundness against arbitrary finite-dimensional entangled cheating provers.
-/
@[category research solved, AMS 68 81 94]
theorem single_prover_classical_verification_of_bqp.variants.two_prover_ruv :
    BQP ⊆ ClassicalTwoProverQPIP := by
  sorry

/-- Every language with a single-prover classical-verifier QPIP protocol lies in `IP`. -/
@[category textbook, AMS 68 81 94]
theorem single_prover_classical_verification_of_bqp.variants.classical_qpip_subset_ip :
    ClassicalQPIP ⊆ IP := by
  sorry

/-- Every language decidable in classical randomized polynomial time lies in `BQP`. -/
@[category textbook, AMS 68 81 94]
theorem single_prover_classical_verification_of_bqp.variants.bpp_subset_bqp :
    ComplexityTheory.BPP ⊆ BQP := by
  sorry

/-! ## Basic API and unitarity proofs -/

@[category API, AMS 81]
theorem normSq_nonneg {m : ℕ} (ψ : StateVec m) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[category API, AMS 81]
theorem normSq_basisVec {m : ℕ} (z : Fin m → Bool) : normSq (basisVec z) = 1 := by
  unfold normSq basisVec
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ z) h

@[category API, AMS 81]
theorem norm_tPhase_sq : ‖tPhase‖ ^ 2 = 1 := by
  unfold tPhase
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  rw [h1]
  norm_num

/-- Every elementary Clifford+$T$ gate preserves the squared Euclidean norm of a state vector. -/
@[category API, AMS 81]
theorem normSq_applyGate (m : ℕ) (g : ElementaryGate) (ψ : StateVec m) :
    normSq (applyGate m g ψ) = normSq ψ := by
  cases g with
  | hadamard k =>
    dsimp only [applyGate]
    split_ifs with hk
    · set i : Fin m := ⟨k, hk⟩
      have hpair : ∀ z : Fin m → Bool,
          ‖((Real.sqrt 2 : ℂ)⁻¹) * (ψ (Function.update z i false) +
              ψ (Function.update z i true))‖ ^ 2 +
          ‖((Real.sqrt 2 : ℂ)⁻¹) * (ψ (Function.update z i false) +
              (-1 : ℂ) * ψ (Function.update z i true))‖ ^ 2 =
          ‖ψ (Function.update z i false)‖ ^ 2 + ‖ψ (Function.update z i true)‖ ^ 2 := by
        intro z
        set a := ψ (Function.update z i false)
        set b := ψ (Function.update z i true)
        have hsqrt : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (2 : ℝ)⁻¹ := by
          rw [norm_inv, inv_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
          have := parallelogram_law_with_norm (𝕜 := ℂ) a b
          linarith
        have hneg : a + (-1 : ℂ) * b = a - b := by ring
        rw [hneg, norm_mul, norm_mul, mul_pow, mul_pow, hsqrt]
        linarith
      unfold normSq
      let S₀ := Finset.univ.filter fun z : Fin m → Bool => z i = false
      let S₁ := Finset.univ.filter fun z : Fin m → Bool => z i = true
      have hsplit : ∀ f : (Fin m → Bool) → ℝ,
          ∑ z : Fin m → Bool, f z =
            ∑ z ∈ S₀, (f z + f (Function.update z i true)) := by
        intro f
        have hpart : ∑ z : Fin m → Bool, f z = (∑ z ∈ S₀, f z) + ∑ z ∈ S₁, f z := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun z : Fin m → Bool => z i = false)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z
          simp [S₁]
        rw [hpart, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_nbij (fun z => Function.update z i false) ?_ ?_ ?_ ?_
        · intro z hz
          simp [S₀]
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hz₁ hz₂
          ext j
          by_cases hj : j = i
          · subst hj; rw [hz₁, hz₂]
          · have := congrFun heq j
            simpa [Function.update_of_ne hj] using this
        · intro z hz
          simp only [S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨Function.update z i true, ?_, ?_⟩
          · simp [S₁]
          · ext j
            by_cases hj : j = i
            · subst hj; simp [hz]
            · simp [Function.update_of_ne hj]
        · intro z hz
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          congr 1
          ext j
          by_cases hj : j = i
          · subst hj; simp [hz]
          · simp [Function.update_of_ne hj]
      rw [hsplit, hsplit]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hupd0 : Function.update z i false = z := Function.update_eq_self_iff.mpr hz.symm
      have hupd1 : Function.update (Function.update z i true) i false = z := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hz]
        · simp [Function.update_of_ne hj]
      have hupd2 : Function.update (Function.update z i true) i true =
          Function.update z i true := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have hz0 : z i = false := hz
      have hz1 : Function.update z i true i = true := by simp
      simpa [hz0, hz1, hupd0, hupd1, hupd2] using hpair z
    · rfl
  | tGate k =>
    dsimp only [applyGate]
    split_ifs with hk
    · unfold normSq
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only
      split_ifs
      · rw [norm_mul, mul_pow, norm_tPhase_sq, one_mul]
      · rfl
    · rfl
  | cnot c t =>
    dsimp only [applyGate]
    split_ifs with h
    · set ic : Fin m := ⟨c, h.1⟩
      set it : Fin m := ⟨t, h.2.1⟩
      have hne : ic ≠ it := fun heq => h.2.2 (congrArg Fin.val heq)
      let σ : Equiv.Perm (Fin m → Bool) :=
        { toFun := fun z => if z ic then Function.update z it (!z it) else z
          invFun := fun z => if z ic then Function.update z it (!z it) else z
          left_inv := fun z => by
            by_cases hc : z ic = true
            · simp only [hc, ↓reduceIte, Function.update_of_ne hne]
              ext j
              by_cases hj : j = it
              · subst hj; simp
              · simp [Function.update_of_ne hj]
            · simp [hc]
          right_inv := fun z => by
            by_cases hc : z ic = true
            · simp only [hc, ↓reduceIte, Function.update_of_ne hne]
              ext j
              by_cases hj : j = it
              · subst hj; simp
              · simp [Function.update_of_ne hj]
            · simp [hc] }
      unfold normSq
      refine Fintype.sum_equiv σ _ _ fun z => ?_
      simp [σ]
      split_ifs <;> rfl
    · rfl

/-- Applying any sequence of Clifford+$T$ gates preserves the squared Euclidean norm. -/
@[category API, AMS 81]
theorem normSq_applyGateList (m : ℕ) (gates : List ElementaryGate) (ψ : StateVec m) :
    normSq (applyGateList m gates ψ) = normSq ψ := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyGateList, List.foldl_cons] at ih ⊢
    rw [ih, normSq_applyGate]

/-- Exact Born rule for projective measurement on the first `ℓ ≤ m` qubits: the squared norms
of the unnormalized post-measurement states sum to `normSq ψ`. -/
@[category API, AMS 81]
theorem sum_normSq_projectPrefix (m ℓ : ℕ) (hℓ : ℓ ≤ m) (ψ : StateVec m) :
    ∑ b : Fin ℓ → Bool, normSq (projectPrefix m ℓ b ψ) = normSq ψ := by
  unfold normSq projectPrefix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let b₀ : Fin ℓ → Bool := fun j => z ⟨j.val, lt_of_lt_of_le j.isLt hℓ⟩
  have hiff : ∀ b : Fin ℓ → Bool,
      (∀ j : Fin ℓ, (hj : j.val < m) → z ⟨j.val, hj⟩ = b j) ↔ b = b₀ := by
    intro b
    constructor
    · intro h
      ext j
      exact (h j (lt_of_lt_of_le j.isLt hℓ)).symm
    · rintro rfl j hj
      rfl
  rw [Finset.sum_eq_single b₀]
  · simp [hiff]
  · intro b _ hb
    have hfalse : ¬ (∀ j : Fin ℓ, (hj : j.val < m) → z ⟨j.val, hj⟩ = b j) := by
      rw [hiff]
      exact hb
    simp [hfalse]
  · intro hmem
    exact absurd (Finset.mem_univ b₀) hmem

@[category API, AMS 68 81]
theorem acceptProb_nonneg (c : QuantumCircuit) (x : List Bool) : 0 ≤ acceptProb c x := by
  unfold acceptProb
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

@[category API, AMS 68 81]
theorem acceptProb_le_one (c : QuantumCircuit) (x : List Bool) : acceptProb c x ≤ 1 := by
  unfold acceptProb
  split_ifs with h0
  · set ψ := applyGateList c.numQubits c.gates (basisVec (inputBasis c.numQubits x))
    calc
      ∑ z : Fin c.numQubits → Bool, (if z ⟨0, h0⟩ then ‖ψ z‖ ^ 2 else 0)
        ≤ ∑ z : Fin c.numQubits → Bool, ‖ψ z‖ ^ 2 :=
          Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      _ = normSq ψ := rfl
      _ = 1 := by rw [normSq_applyGateList, normSq_basisVec]
  · norm_num

@[category API, AMS 68]
theorem detAcceptProb_nonneg (V : ClassicalVerifier) (P : List (List Bool) → List Bool)
    (x : List Bool) : 0 ≤ detAcceptProb V P x := by
  unfold detAcceptProb
  positivity

@[category API, AMS 68]
theorem detAcceptProb_le_one (V : ClassicalVerifier) (P : List (List Bool) → List Bool)
    (x : List Bool) : detAcceptProb V P x ≤ 1 := by
  unfold detAcceptProb
  dsimp only
  set m := V.randLen.eval x.length
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_one hpos]
  have hcard : (Finset.univ.filter fun r : Fin m → Bool =>
      V.decide (x, List.ofFn r,
        (runDetInteraction V x (List.ofFn r) P (V.rounds.eval x.length)).2) = true).card ≤
      Fintype.card (Fin m → Bool) := Finset.card_filter_le _ _
  have htot : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp
  exact_mod_cast hcard.trans_eq (by simp)

@[category API, AMS 68 81]
theorem quantumAcceptWeight_nonneg (V : ClassicalVerifier) (P : HonestQuantumProver)
    (q ℓ : ℕ) (x r : List Bool) (rem t : ℕ) (vMsgs pMsgs : List (List Bool))
    (ψ : StateVec q) :
    0 ≤ quantumAcceptWeight V P q ℓ x r rem t vMsgs pMsgs ψ := by
  induction rem generalizing t vMsgs pMsgs ψ with
  | zero =>
    unfold quantumAcceptWeight
    split_ifs
    · exact normSq_nonneg ψ
    · exact le_rfl
  | succ rem ih =>
    unfold quantumAcceptWeight
    exact Finset.sum_nonneg fun _ _ => ih _ _ _ _

@[category API, AMS 68 81]
theorem quantumAcceptWeight_le_normSq (V : ClassicalVerifier) (P : HonestQuantumProver)
    (q ℓ : ℕ) (hℓ : ℓ ≤ q) (x r : List Bool) (rem t : ℕ)
    (vMsgs pMsgs : List (List Bool)) (ψ : StateVec q) :
    quantumAcceptWeight V P q ℓ x r rem t vMsgs pMsgs ψ ≤ normSq ψ := by
  induction rem generalizing t vMsgs pMsgs ψ with
  | zero =>
    unfold quantumAcceptWeight
    split_ifs
    · exact le_rfl
    · exact normSq_nonneg ψ
  | succ rem ih =>
    unfold quantumAcceptWeight
    dsimp only
    calc
      ∑ b : Fin ℓ → Bool,
          quantumAcceptWeight V P q ℓ x r rem (t + 1) _ _ (projectPrefix q ℓ b _)
        ≤ ∑ b : Fin ℓ → Bool, normSq (projectPrefix q ℓ b _) :=
          Finset.sum_le_sum fun b _ => ih _ _ _ _
      _ = normSq (applyGateList q _ ψ) := sum_normSq_projectPrefix q ℓ hℓ _
      _ = normSq ψ := normSq_applyGateList q _ ψ

@[category API, AMS 68 81]
theorem quantumAcceptProb_nonneg (V : ClassicalVerifier) (P : HonestQuantumProver)
    (x : List Bool) : 0 ≤ quantumAcceptProb V P x := by
  unfold quantumAcceptProb
  dsimp only
  exact div_nonneg (Finset.sum_nonneg fun _ _ => quantumAcceptWeight_nonneg _ _ _ _ _ _ _ _ _ _ _)
    (by positivity)

@[category API, AMS 68 81]
theorem quantumAcceptProb_le_one (V : ClassicalVerifier) (P : HonestQuantumProver)
    (hP : P.IsPolyTime) (x : List Bool) : quantumAcceptProb V P x ≤ 1 := by
  unfold quantumAcceptProb
  dsimp only
  set m := V.randLen.eval x.length
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_one hpos]
  calc
    ∑ r : Fin m → Bool,
        quantumAcceptWeight V P (P.numQubits.eval x.length) (P.msgWidth.eval x.length)
          x (List.ofFn r) (V.rounds.eval x.length) 0 [] [] (basisVec fun _ => false)
      ≤ ∑ _r : Fin m → Bool,
          normSq (basisVec (m := P.numQubits.eval x.length) fun _ => false) :=
        Finset.sum_le_sum fun r _ =>
          quantumAcceptWeight_le_normSq V P _ _ (hP.2.1 x.length) _ _ _ _ _ _ _
    _ = (2 : ℝ) ^ m := by simp [normSq_basisVec]

/-! ## Sanity checks and unit tests -/

/-- For a 0-round verifier (a pure classical randomized algorithm), the quantum-prover
acceptance probability agrees with the deterministic-prover acceptance probability, regardless
of the prover. -/
@[category test, AMS 68 81]
theorem quantumAcceptProb_zero_rounds (V : ClassicalVerifier) (hR : V.rounds = 0)
    (P : HonestQuantumProver) (P' : List (List Bool) → List Bool) (x : List Bool) :
    quantumAcceptProb V P x = detAcceptProb V P' x := by
  unfold quantumAcceptProb detAcceptProb
  simp [hR, quantumAcceptWeight, runDetInteraction, normSq_basisVec, Finset.sum_boole]

/-- Applying a Hadamard gate to $|0\rangle$ yields acceptance probability $1/2$. -/
@[category test, AMS 81]
theorem acceptProb_hadamard_zero :
    acceptProb ⟨1, [.hadamard 0]⟩ [] = (1 : ℝ) / 2 := by
  unfold acceptProb applyGateList
  simp only [Nat.zero_lt_one, ↓reduceDIte, List.foldl_cons, List.foldl_nil]
  have hsum : ∑ z : Fin 1 → Bool,
      (if z 0 then
        ‖applyGate 1 (.hadamard 0) (basisVec (inputBasis 1 [])) z‖ ^ 2 else 0) =
      ‖applyGate 1 (.hadamard 0) (basisVec (inputBasis 1 [])) (fun _ => true)‖ ^ 2 := by
    rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
    · simp
    · intro z _ hz
      have h0 : z 0 = false := by
        cases h : z 0
        · rfl
        · exfalso
          apply hz
          ext i
          fin_cases i
          exact h
      simp [h0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  change (∑ z : Fin 1 → Bool,
      if z 0 then ‖applyGate 1 (.hadamard 0) (basisVec (inputBasis 1 [])) z‖ ^ 2 else 0) = _
  rw [hsum]
  have hval : applyGate 1 (.hadamard 0) (basisVec (inputBasis 1 [])) (fun _ => true) =
      (Real.sqrt 2 : ℂ)⁻¹ := by
    dsimp only [applyGate, basisVec]
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    have hinp : inputBasis 1 [] = fun _ => false := rfl
    have h1 : Function.update (fun _ : Fin 1 => true) 0 false = (fun _ : Fin 1 => false) := by
      ext i; fin_cases i; rfl
    have h2 : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h => by
      have := congrFun h 0; simp at this
    simp [hinp, h1, h2]
  rw [hval, norm_inv, inv_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Applying two Hadamard gates ($H^2 = I$) to $|0\rangle$ yields acceptance probability $0$. -/
@[category test, AMS 81]
theorem acceptProb_hadamard_sq_zero :
    acceptProb ⟨1, [.hadamard 0, .hadamard 0]⟩ [] = 0 := by
  unfold acceptProb applyGateList
  simp only [Nat.zero_lt_one, ↓reduceDIte, List.foldl_cons, List.foldl_nil]
  refine Finset.sum_eq_zero fun z _ => ?_
  split_ifs with hz
  · have hzt : z = fun _ => true := by ext i; fin_cases i; exact hz
    subst hzt
    have h0 : applyGate 1 (.hadamard 0)
        (applyGate 1 (.hadamard 0) (basisVec (inputBasis 1 []))) (fun _ => true) = 0 := by
      dsimp only [applyGate, basisVec]
      simp only [Nat.zero_lt_one, ↓reduceDIte]
      have hinp : inputBasis 1 [] = fun _ => false := rfl
      have h1 : Function.update (fun _ : Fin 1 => true) 0 false = (fun _ : Fin 1 => false) := by
        ext i; fin_cases i; rfl
      have h1' : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ : Fin 1 => true) := by
        ext i; fin_cases i; rfl
      have h2 : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h => by
        have := congrFun h 0; simp at this
      simp [hinp, h1, h1', h2]
    rw [h0]
    simp
  · rfl

end OpenQuantumProblem49
