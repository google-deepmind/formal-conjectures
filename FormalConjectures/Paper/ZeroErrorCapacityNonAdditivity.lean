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
# Entanglement-assisted zero-error capacity and the Lovász theta number

For a nonempty finite simple graph $G = (V, E)$ viewed as the confusability graph of a classical
discrete memoryless channel, shared quantum entanglement between sender and receiver can strictly
increase the one-shot zero-error capacity $\alpha_*(G)$ over the classical independence number
$\alpha(G)$ [CLMW10].

The regularized entanglement-assisted Shannon capacity is
$$\Theta_*(G) := \sup_{k \ge 1} \alpha_*(G^{\boxtimes k})^{1/k}
  = \lim_{k \to \infty} \alpha_*(G^{\boxtimes k})^{1/k},$$
where $G^{\boxtimes k}$ denotes the $k$-th strong graph power of $G$, and the regularized
entanglement-assisted zero-error classical capacity is $C_{0E}(G) = \log_2 \Theta_*(G)$.

Beigi [Be10] and Duan, Severini, and Winter [DSW13] proved that the Lovász theta number
$\vartheta(G)$ [Lo79] upper-bounds $\Theta_*(G)$ for every finite simple graph $G$, and asked
whether $\Theta_*(G) = \vartheta(G)$ always holds for classical graphs. Since $\vartheta$ is
multiplicative under the strong graph product ($\vartheta(G \boxtimes H) = \vartheta(G)
\vartheta(H)$), equality $\Theta_*(G) = \vartheta(G)$ would imply multiplicativity of $\Theta_*$
(equivalently, additivity of $C_{0E}$) on classical channels. For general quantum channels
(noncommutative graphs), Wang and Duan [WD18] separated the entanglement-assisted zero-error
capacity from the quantum Lovász number $\widetilde{\vartheta}$, while both questions remained
open for classical confusability graphs.

## References

- [Sh56] C. E. Shannon, *The zero error capacity of a noisy channel*,
  IRE Trans. Inform. Theory **2** (1956), no. 3, 8–19.
- [Lo79] L. Lovász, *On the Shannon capacity of a graph*,
  IEEE Trans. Inform. Theory **25** (1979), no. 1, 1–7.
- [Ha79] W. Haemers, *On some problems of Lovász concerning the Shannon capacity of a graph*,
  IEEE Trans. Inform. Theory **25** (1979), no. 2, 231–232.
- [Be10] S. Beigi, *Entanglement-assisted zero-error capacity is upper-bounded by the Lovász
  $\vartheta$ function*, Phys. Rev. A **82** (2010), no. 1, 010303.
- [CLMW10] T. S. Cubitt, D. Leung, W. Matthews, and A. Winter, *Improving zero-error classical
  communication with entanglement*, Phys. Rev. Lett. **104** (2010), no. 23, 230503.
- [DSW13] R. Duan, S. Severini, and A. Winter, *Zero-error communication via quantum channels,
  noncommutative graphs, and a quantum Lovász number*,
  IEEE Trans. Inform. Theory **59** (2013), no. 2, 1164–1174, arXiv:1002.2514.
- [WD18] X. Wang and R. Duan, *Separation between quantum Lovász number and
  entanglement-assisted zero-error classical capacity*,
  IEEE Trans. Inform. Theory **64** (2018), no. 3, 1454–1460, arXiv:1608.04508.
-/

@[expose] public section

namespace ZeroErrorCapacityNonAdditivity

open scoped ComplexOrder

/-- The strong graph product $G \boxtimes H$ on $V \times W$: two distinct pairs $(x_1, x_2)$ and
$(y_1, y_2)$ are adjacent iff each coordinate is equal or adjacent in its respective graph. -/
def strongProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm.symm _ _ h :=
    ⟨h.1.symm, h.2.1.imp Eq.symm (G.symm.symm _ _), h.2.2.imp Eq.symm (H.symm.symm _ _)⟩
  loopless.irrefl _ h := h.1 rfl

local infixl:70 " ⊠ " => strongProd

/-- The $k$-th strong graph power $G^{\boxtimes k}$ on `Fin k → V`: two distinct tuples are
adjacent iff every coordinate is equal or adjacent in $G$. -/
def strongPow {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm.symm _ _ h := ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm (G.symm.symm _ _)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Existence of an entanglement-assisted zero-error code of size $M$ for a finite simple graph
$G = (V, E)$: a finite-dimensional complex density matrix $\rho \in \mathbb{C}^{d \times d}$
($\rho \succeq 0$, $\operatorname{Tr}(\rho) = 1$) and, for each message $m \in \operatorname{Fin} M$,
a POVM $\{Q_{m,x}\}_{x \in V}$ on $\mathbb{C}^d$ ($Q_{m,x} \succeq 0$, $\sum_{x \in V} Q_{m,x} = I_d$)
such that $Q_{m,x} \rho Q_{m',y} = 0$ whenever $m \neq m'$ and $x, y$ are equal or adjacent in $G$.

By purification, Schmidt decomposition, and Naimark dilation, this characterization is equivalent
to projective measurements on a shared finite-dimensional pure entangled state [CLMW10, DSW13]. -/
def HasEACode {V : Type*} [Fintype V] (G : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (Q : Fin M → V → Matrix (Fin d) (Fin d) ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ m x, (Q m x).PosSemidef) ∧
    (∀ m, ∑ x, Q m x = 1) ∧
    (∀ m m' x y, m ≠ m' → (x = y ∨ G.Adj x y) → Q m x * ρ * Q m' y = 0)

/-- The one-shot entanglement-assisted independence number $\alpha_*(G)$ of a finite simple
graph $G$. For any nonempty finite graph $G$, $1 \le \alpha_*(G) \le |V|$. -/
noncomputable def eaIndependenceNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {M : ℕ | HasEACode G M}

/-- The regularized entanglement-assisted Shannon capacity
$\Theta_*(G) = \sup_{k \ge 1} \alpha_*(G^{\boxtimes k})^{1/k}$ of a finite simple graph $G$. -/
noncomputable def eaShannonCapacity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, (eaIndependenceNumber (strongPow G (k + 1)) : ℝ) ^ (((k + 1 : ℕ) : ℝ)⁻¹)

/-- The Lovász theta number $\vartheta(G)$ of a finite simple graph $G$, given by Lovász's
semidefinite characterization [Lo79, Theorem 3]:
$$\vartheta(G) = \inf \bigl\{ t \in \mathbb{R} \;\big|\; \exists M \in \mathbb{R}^{V \times V},\;
  M - J \succeq 0,\; (\forall x,\, M_{x,x} = t),\;
  (\forall x \neq y,\, \neg G.\mathrm{Adj}\; x\; y \to M_{x,y} = 0) \bigr\},$$
where $J$ is the all-ones matrix. -/
noncomputable def lovaszTheta {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ M : Matrix V V ℝ,
    (M - Matrix.of (fun _ _ => (1 : ℝ))).PosSemidef ∧
    (∀ x, M x x = t) ∧
    (∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0)}

/-- Does the regularized entanglement-assisted Shannon capacity $\Theta_*(G)$ equal the Lovász
theta number $\vartheta(G)$ for every nonempty finite simple graph $G$?
(Duan–Severini–Winter [DSW13].) -/
@[category research open, question, AMS 5 81]
theorem entanglement_assisted_shannon_eq_lovasz_theta :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      eaShannonCapacity G = lovaszTheta G := by
  sorry

/-- Is the regularized entanglement-assisted Shannon capacity $\Theta_*$ multiplicative under the
strong graph product — equivalently, is the regularized entanglement-assisted zero-error classical
capacity $C_{0E} = \log_2 \Theta_*$ additive on pairs of classical confusability graphs? -/
@[category research open, question, AMS 5 81]
theorem entanglement_assisted_zero_error_capacity_additive :
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      eaShannonCapacity (G ⊠ H) = eaShannonCapacity G * eaShannonCapacity H := by
  sorry

end ZeroErrorCapacityNonAdditivity
