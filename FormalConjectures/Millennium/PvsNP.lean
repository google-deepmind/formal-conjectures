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

end ComplexityTheory
