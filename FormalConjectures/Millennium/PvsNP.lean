/-
Copyright 2025 The Formal Conjectures Authors.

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
# P versus NP

Since $\mathsf{P} \subseteq \mathsf{NP}$, separating the classes requires a binary language in
$\mathsf{NP}$ that no deterministic polynomial-time machine decides. For such a language,
a polynomial-time verifier accepts exactly the positive instances given a suitable certificate
of polynomially bounded length.

The verifier takes a pair of binary strings. For an input of length $n$ and a certificate of
length $m$, the encoded pair has length $6n + 3m + 1$
(`BitstringEncoding.length_bitEncode_prod_bitstring`).

*References:*
- Stephen Cook,
  [The P versus NP Problem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf), §1.
- [Wikipedia](https://en.wikipedia.org/wiki/P_versus_NP_problem)
- [The Clay Institute](https://www.claymath.org/millennium/p-vs-np/)
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, Chapter 6 (§6.1–6.2, Definition 6.5, Theorem 6.6, and
  Theorem 6.19).
- Richard M. Karp and Richard J. Lipton, "Turing machines that take advice",
  *L'Enseignement Mathématique* 28 (1982), 191–209.
- Scott Aaronson, ["P =? NP"](https://www.scottaaronson.com/papers/pnp.pdf),
  in *Open Problems in Mathematics*, Springer, 2016, §5.2.
-/

@[expose] public section

namespace ComplexityTheory

/--
**P ≠ NP**:

The conjecture that the complexity classes P and NP are not equal.
-/
@[category research open, AMS 68]
theorem P_ne_NP : P ≠ NP := by sorry

/-- If one polynomial-time verifier recognizes all diagonal rejections with witnesses no
longer than the unary input, then the diagonal language separates P and NP.

The existence of this verifier is an assumption, not a conclusion of diagonalization. -/
@[category API, AMS 68]
theorem p_ne_np_of_unary_verifier
    (E : ℕ → DecisionProblem)
    (covers : ∀ L ∈ P, ∃ i, E i = L)
    (R : (List Bool × List Bool) → Bool)
    (poly : IsPolyTime R)
    (spec : ∀ n, E n (List.replicate n false) = false ↔
      ∃ w : List Bool, w.length ≤ n ∧ R (List.replicate n false, w) = true) :
    P ≠ NP := by
  classical
  let L : DecisionProblem := fun x =>
    decide (∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true)
  have hNP : L ∈ NP := by
    refine ⟨Polynomial.X, R, poly, ?_⟩
    intro x
    simp [L]
  intro eqPNP
  have hP : L ∈ P := eqPNP.symm ▸ hNP
  obtain ⟨i, hi⟩ := covers L hP
  have diagonal := spec i
  rw [hi] at diagonal
  have accepted : L (List.replicate i false) = true ↔
      ∃ w : List Bool, w.length ≤ i ∧ R (List.replicate i false, w) = true := by
    simp [L]
  have opposite := diagonal.trans accepted.symm
  cases h : L (List.replicate i false) <;> simp [h] at opposite

/--
**$\mathsf{NP} \not\subseteq \mathsf{P/poly}$**:

The conjecture that not every problem in $\mathsf{NP}$ is decided by a polynomial-size family of
straight-line Boolean circuits.

Since $\mathsf{P} \subseteq \mathsf{P/poly}$ (`P_subset_InPPoly`), this is a stronger conjecture
than $\mathsf{P} \neq \mathsf{NP}$ (`p_ne_np_of_np_not_subset_inPPoly`). By the Karp–Lipton
theorem (1982; Arora–Barak Theorem 6.19), $\mathsf{NP} \subseteq \mathsf{P/poly}$ would collapse
the polynomial hierarchy to its second level $\Sigma_2^{\mathrm{p}}$.
-/
@[category research open, AMS 68]
theorem NP_not_subset_InPPoly : ¬ (NP ⊆ InPPoly) := by
  sorry

/--
**$\mathsf{P} \subseteq \mathsf{P/poly}$**:

Every language in $\mathsf{P}$ is decided by a polynomial-size family of straight-line Boolean
circuits.

A polynomial-time multi-stack machine yields, for each input length, one circuit on the basis
of constants, inputs, negation, conjunction, and disjunction, with size bounded by a polynomial in
the input length. See Arora–Barak, Definition 6.5 and Theorem 6.6, and
[Wikipedia: P/poly](https://en.wikipedia.org/wiki/P/poly).
-/
@[category textbook, AMS 68, formal_proof using lean4 at
  "https://github.com/mcmorrod-web/lean-complexity-theory/blob/a363f2a8a22cd6c554d1ba90d0cb723b3b5c752f/LeanComplexity/PSubsetInPPoly.lean#L3369"]
theorem P_subset_InPPoly : P ⊆ InPPoly := by
  sorry

/-- Separating $\mathsf{NP}$ from $\mathsf{P/poly}$ implies $\mathsf{P} \neq \mathsf{NP}$,
given the standard inclusion $\mathsf{P} \subseteq \mathsf{P/poly}$. -/
@[category API, AMS 68]
theorem p_ne_np_of_np_not_subset_inPPoly
    (hP : P ⊆ InPPoly) (hNP : ¬ (NP ⊆ InPPoly)) : P ≠ NP := by
  intro hEq
  apply hNP
  rw [← hEq]
  exact hP

end ComplexityTheory
