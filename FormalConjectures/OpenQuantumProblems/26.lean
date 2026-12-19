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
# Open Quantum Problem 26: Bell inequalities holding for all quantum states

## Mathematical problem

In an $(N, M, K)$ Bell scenario, $N$ parties each choose one of $M$ measurements and obtain one
of $K$ outcomes. A *behavior* is a family of conditional probabilities $p(a \mid x)$ with
$x \in [M]^N$ and $a \in [K]^N$. One compares three nested convex sets
$$C_{N,M,K} \subseteq Q_{N,M,K} \subseteq P_{N,M,K}:$$
the *local polytope* $C$ (convex hull of deterministic local strategies), the *quantum set* $Q$
(behaviors $p(a \mid x) = \operatorname{Tr}[\rho \, (E^{(1)}_{x_1}(a_1) \otimes \cdots \otimes
E^{(N)}_{x_N}(a_N))]$ for a state $\rho$ and local POVMs), and the *no-signalling polytope* $P$.

A *Bell inequality* $\sum_{x,a} \beta(x, a) \, p(a \mid x) \le L$ is *tight* if it defines a facet
of $C$, and *proper* (nontrivial) if this facet is not already a face of $P$; since $C$ and $P$
have the same affine hull and the facets of $P$ are positivity facets shared with $C$, the latter
is equivalent to the inequality being violated by some no-signalling behavior.

- **Problem 26.A.** Can every boundary point of $Q$ that is not on the boundary of $P$ be
  realized with pure states on local $K$-dimensional Hilbert spaces and complete projective
  (von Neumann) measurements?
- **Problem 26.B.** Is every proper tight Bell inequality violated by some quantum behavior?
  Equivalently: can $C$ and $Q$ share a facet that is not inherited from $P$?

## Status

- **26.A** is answered negatively by Vértesi and Pál (2008): there are bipartite two-outcome
  Bell functionals whose maximal quantum value is not attained by two-qubit systems.
  In the scenario $(N, 2, 2)$ the answer is positive by Masanes (2005).
- **26.B** is answered negatively for $N \ge 3$ parties: the *guess your neighbour's input*
  (GYNI) inequality of Almeida et al. (2010) is a proper tight Bell inequality with no quantum
  violation. For two parties the question remains open in general; Escolà, Calsamiglia and
  Winter (2019) settle the case of correlation (XOR) Bell inequalities positively.

## Formalization notes

- The quantum set uses finite-dimensional local Hilbert spaces $\mathbb{C}^{d_i}$ and the
  tensor product of local operators is written entrywise via `piTensor`. Since Bell values are
  linear, a strict violation by a point of the closure of $Q$ is equivalent to a strict
  violation by a finite-dimensional quantum behavior, so 26.B is insensitive to this choice.
- Facets are expressed through affine dimensions: the face cut out by the inequality has
  `Module.finrank` of its `vectorSpan` exactly one less than that of the local polytope.
- Problem 26.A defines `pureProjectiveSet` using pure states, local dimension $K$, and complete
  projective measurements with nonzero outcome projectors (so on $\mathbb{C}^K$ every projector
  has rank one). The theorem `oqp26a` states the negative answer for a quantum behavior on the
  relative boundary of $Q$ (`intrinsicFrontier`) and in the relative interior of $P$
  (`intrinsicInterior`), while `oqp26a.variants.bell_functional` records the related
  support-function separation by a Bell functional.

*References:*
- Open Quantum Problems, Problem 26:
  <https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states>
- Formal Conjectures issue #3442:
  <https://github.com/google-deepmind/formal-conjectures/issues/3442>
- O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- Ll. Masanes, *Extremal quantum correlations for N parties with two dichotomic observables per
  site*, [arXiv:quant-ph/0512100](https://arxiv.org/abs/quant-ph/0512100) (2005).
- T. Vértesi and K. F. Pál, *Generalized Clauser–Horne–Shimony–Holt inequalities maximally
  violated by higher-dimensional systems*, Phys. Rev. A 77, 042106 (2008),
  [arXiv:0712.4225](https://arxiv.org/abs/0712.4225).
- M. L. Almeida, J.-D. Bancal, N. Brunner, A. Acín, N. Gisin and S. Pironio, *Guess your
  neighbor's input: a multipartite nonlocal game with no quantum advantage*,
  Phys. Rev. Lett. 104, 230404 (2010), [arXiv:1003.3844](https://arxiv.org/abs/1003.3844).
- Ll. Escolà, J. Calsamiglia and A. Winter, *All tight correlation Bell inequalities have
  quantum violations*, Phys. Rev. Research 2, 012044 (2020),
  [arXiv:1908.06669](https://arxiv.org/abs/1908.06669).
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder

namespace OpenQuantumProblem26

/-- A behavior in the $(N, M, K)$ scenario: `p x a` is the probability of outputs `a` given
inputs `x`. -/
abbrev Behavior (N M K : ℕ) : Type := (Fin N → Fin M) → (Fin N → Fin K) → ℝ

variable {N M K : ℕ}

/-- `p` is a family of probability distributions, one for each input. -/
def IsBehavior (p : Behavior N M K) : Prop :=
  (∀ x a, 0 ≤ p x a) ∧ ∀ x, ∑ a, p x a = 1

/-- No-signalling: for every party `i`, the marginal of the other parties does not depend on
the input of party `i`. -/
def IsNoSignalling (p : Behavior N M K) : Prop :=
  IsBehavior p ∧ ∀ (i : Fin N) (x x' : Fin N → Fin M) (a : Fin N → Fin K),
    (∀ j, j ≠ i → x j = x' j) →
      ∑ b : Fin K, p x (Function.update a i b) = ∑ b : Fin K, p x' (Function.update a i b)

/-- The no-signalling polytope $P_{N,M,K}$. -/
def noSignallingSet (N M K : ℕ) : Set (Behavior N M K) := {p | IsNoSignalling p}

/-- The deterministic local strategy in which party `i` answers `s i (x i)`. -/
def deterministic (s : Fin N → Fin M → Fin K) : Behavior N M K :=
  fun x a => if ∀ i, a i = s i (x i) then 1 else 0

/-- The local polytope $C_{N,M,K}$: the convex hull of the deterministic strategies. -/
def localSet (N M K : ℕ) : Set (Behavior N M K) :=
  convexHull ℝ (Set.range (deterministic (N := N) (M := M) (K := K)))

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A `K`-outcome POVM on $\mathbb{C}^D$. -/
def IsPOVM {D : ℕ} (E : Fin K → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- The tensor product $E_1 \otimes \cdots \otimes E_N$ of local operators, written entrywise on
the product basis. -/
def piTensor {d : Fin N → ℕ} (E : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix ((i : Fin N) → Fin (d i)) ((i : Fin N) → Fin (d i)) ℂ :=
  fun α β => ∏ i, E i (α i) (β i)

/-- The behavior $p(a \mid x) = \operatorname{Re} \operatorname{Tr}[\rho \bigotimes_i
E^{(i)}_{x_i}(a_i)]$. -/
noncomputable def quantumBehavior {d : Fin N → ℕ}
    (ρ : Matrix ((i : Fin N) → Fin (d i)) ((i : Fin N) → Fin (d i)) ℂ)
    (E : (i : Fin N) → Fin M → Fin K → Matrix (Fin (d i)) (Fin (d i)) ℂ) : Behavior N M K :=
  fun x a => (ρ * piTensor (fun i => E i (x i) (a i))).trace.re

/-- The quantum set $Q_{N,M,K}$ (finite-dimensional realizations). -/
def quantumSet (N M K : ℕ) : Set (Behavior N M K) :=
  {p | ∃ (d : Fin N → ℕ) (ρ : Matrix ((i : Fin N) → Fin (d i)) ((i : Fin N) → Fin (d i)) ℂ)
    (E : (i : Fin N) → Fin M → Fin K → Matrix (Fin (d i)) (Fin (d i)) ℂ),
    IsDensityMatrix ρ ∧ (∀ i x, IsPOVM (E i x)) ∧ p = quantumBehavior ρ E}

/-- Behaviors realized with pure states on local Hilbert spaces of dimension `K` and complete
projective (von Neumann) measurements with nonzero outcome projectors, as in Problem 26.A. -/
def pureProjectiveSet (N M K : ℕ) : Set (Behavior N M K) :=
  {p | ∃ (ψ : ((i : Fin N) → Fin K) → ℂ)
    (E : (i : Fin N) → Fin M → Fin K → Matrix (Fin K) (Fin K) ℂ),
    ∑ α, star (ψ α) * ψ α = 1 ∧ (∀ i x, IsPOVM (E i x)) ∧
    (∀ i x a, E i x a * E i x a = E i x a) ∧ (∀ i x a, E i x a ≠ 0) ∧
    p = quantumBehavior (d := fun _ => K) (vecMulVec ψ (star ψ)) E}

/-- The value $\sum_{x,a} \beta(x, a) \, p(a \mid x)$ of a Bell functional on a behavior. -/
def bellValue (β p : Behavior N M K) : ℝ :=
  ∑ x, ∑ a, β x a * p x a

/-- The inequality $\langle \beta, p \rangle \le L$ holds on the local polytope. -/
def IsLocalBound (β : Behavior N M K) (L : ℝ) : Prop :=
  ∀ p ∈ localSet N M K, bellValue β p ≤ L

/-- The inequality $\langle \beta, p \rangle \le L$ defines a facet of the local polytope. -/
def IsFacet (β : Behavior N M K) (L : ℝ) : Prop :=
  IsLocalBound β L ∧
    Module.finrank ℝ (vectorSpan ℝ {p ∈ localSet N M K | bellValue β p = L}) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (localSet N M K))

/-- A *proper tight Bell inequality*: a facet of the local polytope that is violated by some
no-signalling behavior, i.e. that is not inherited from the no-signalling polytope. -/
def IsProperTight (β : Behavior N M K) (L : ℝ) : Prop :=
  IsFacet β L ∧ ∃ p ∈ noSignallingSet N M K, L < bellValue β p

/-! ### Basic API -/

/-- Deterministic strategies belong to the local polytope. -/
@[category API, AMS 52 81]
theorem deterministic_mem_localSet (s : Fin N → Fin M → Fin K) :
    deterministic s ∈ localSet N M K :=
  subset_convexHull ℝ _ ⟨s, rfl⟩

/-- The no-signalling polytope is convex. -/
@[category API, AMS 52 81]
theorem convex_noSignallingSet : Convex ℝ (noSignallingSet N M K) := by
  intro p hp q hq s t hs ht hst
  obtain ⟨⟨hp0, hp1⟩, hpns⟩ := hp
  obtain ⟨⟨hq0, hq1⟩, hqns⟩ := hq
  refine ⟨⟨fun x a => ?_, fun x => ?_⟩, fun i x x' a hxx' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hp0 x a)) (mul_nonneg ht (hq0 x a))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1 x, hq1 x, mul_one, hst]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpns i x x' a hxx', hqns i x x' a hxx']

/-- The value of a Bell functional on a deterministic strategy. -/
@[category API, AMS 52 81]
theorem bellValue_deterministic (β : Behavior N M K) (s : Fin N → Fin M → Fin K) :
    bellValue β (deterministic s) = ∑ x, β x (fun i => s i (x i)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : ∀ a : Fin N → Fin K, (∀ i, a i = s i (x i)) ↔ a = fun i => s i (x i) :=
    fun a => funext_iff.symm
  simp only [deterministic, hiff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- A Bell functional bounded by `L` on all deterministic strategies is bounded by `L` on the
whole local polytope. -/
@[category API, AMS 52 81]
theorem isLocalBound_of_deterministic (β : Behavior N M K) (L : ℝ)
    (h : ∀ s : Fin N → Fin M → Fin K, bellValue β (deterministic s) ≤ L) :
    IsLocalBound β L := by
  have hlin : IsLinearMap ℝ (bellValue β) := by
    refine ⟨fun p q => ?_, fun c p => ?_⟩
    · simp only [bellValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [bellValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  intro p hp
  have hsub : Set.range (deterministic (N := N) (M := M) (K := K)) ⊆
      {w | bellValue β w ≤ L} := by
    rintro _ ⟨s, rfl⟩
    exact h s
  exact convexHull_min hsub (convex_halfSpace_le hlin L) hp

/-! ### Sanity checks: the CHSH inequality -/

/-- The CHSH functional $\sum_{x} (-1)^{x_0 x_1} \langle A_{x_0} B_{x_1} \rangle$ as integer
coefficients: $\beta(x, a) = (-1)^{a_0 + a_1 + x_0 x_1}$. -/
def chshInt (x a : Fin 2 → Fin 2) : ℤ :=
  (if a 0 = a 1 then 1 else -1) * (if x 0 = 1 ∧ x 1 = 1 then -1 else 1)

/-- The CHSH functional as a real Bell functional. -/
def chsh : Behavior 2 2 2 := fun x a => (chshInt x a : ℝ)

/-- Every deterministic strategy has CHSH value at most `2` (checked by enumeration). -/
@[category test, AMS 81]
theorem chshInt_deterministic_le (s : Fin 2 → Fin 2 → Fin 2) :
    ∑ x : Fin 2 → Fin 2, chshInt x (fun i => s i (x i)) ≤ 2 := by
  revert s
  decide

/-- **The CHSH inequality.** The CHSH value of every local behavior is at most `2`. -/
@[category test, AMS 81]
theorem chsh_isLocalBound : IsLocalBound chsh 2 := by
  refine isLocalBound_of_deterministic chsh 2 fun s => ?_
  rw [bellValue_deterministic]
  have h := chshInt_deterministic_le s
  have hcast : (∑ x : Fin 2 → Fin 2, chsh x (fun i => s i (x i))) =
      ((∑ x : Fin 2 → Fin 2, chshInt x (fun i => s i (x i)) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    rfl
  rw [hcast]
  exact_mod_cast h

/-! ### Main statements -/

/-- **Problem 26.A, negative answer** (Vértesi–Pál 2008). There is a bipartite two-outcome
quantum behavior on the relative boundary of the quantum set and in the relative interior of
the no-signalling polytope that cannot be realized with a pure two-qubit state and complete
projective measurements. -/
@[category research solved, AMS 52 81]
theorem oqp26a : ∃ (M : ℕ) (q : Behavior 2 M 2),
    q ∈ quantumSet 2 M 2 ∧
    q ∈ intrinsicFrontier ℝ (quantumSet 2 M 2) ∧
    q ∈ intrinsicInterior ℝ (noSignallingSet 2 M 2) ∧
    q ∉ pureProjectiveSet 2 M 2 := by
  sorry

/-- **Support-function separation for Problem 26.A** (Vértesi–Pál 2008). There is a bipartite
two-outcome Bell functional whose quantum value exceeds its value on every behavior realized
with pure two-qubit states and complete projective measurements. -/
@[category research solved, AMS 81]
theorem oqp26a.variants.bell_functional : ∃ (M : ℕ) (β : Behavior 2 M 2),
    ∃ q ∈ quantumSet 2 M 2,
      ∀ q' ∈ pureProjectiveSet 2 M 2, bellValue β q' < bellValue β q := by
  sorry

/-- **Problem 26.A for two dichotomic observables per site** (Masanes 2005). In the
$(N, 2, 2)$ scenario, pure states of qubits with projective measurements reach the quantum value
of every Bell functional. -/
@[category research solved, AMS 81]
theorem oqp26a_two_two (N : ℕ) (β : Behavior N 2 2) (q : Behavior N 2 2)
    (hq : q ∈ quantumSet N 2 2) :
    ∃ q' ∈ pureProjectiveSet N 2 2, bellValue β q ≤ bellValue β q' := by
  sorry

/-- **Problem 26.B for three parties, negative answer** (Almeida et al. 2010). The tripartite
"guess your neighbour's input" inequality is a proper tight Bell inequality without quantum
violation. -/
@[category research solved, AMS 52 81]
theorem oqp26b_tripartite : ∃ (β : Behavior 3 2 2) (L : ℝ), IsProperTight β L ∧
    ∀ q ∈ quantumSet 3 2 2, bellValue β q ≤ L := by
  sorry

/-- **Problem 26.B, bipartite case (open).** Is every proper tight Bell inequality of a
bipartite scenario violated by some quantum behavior? -/
@[category research open, question, AMS 52 81]
theorem oqp26b_bipartite :
    ∀ (M K : ℕ), 2 ≤ M → 2 ≤ K → ∀ (β : Behavior 2 M K) (L : ℝ),
      IsProperTight β L → ∃ q ∈ quantumSet 2 M K, L < bellValue β q := by
  sorry

end OpenQuantumProblem26
