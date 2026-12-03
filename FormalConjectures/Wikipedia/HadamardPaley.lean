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
public import FormalConjectures.Wikipedia.Hadamard

/-!
# Paley, Sylvester, and Williamson constructions of Hadamard matrices

*References:*
 - [Paley construction](https://en.wikipedia.org/wiki/Paley_construction)
 - [Hadamard matrix](https://en.wikipedia.org/wiki/Hadamard_matrix)
 - [Hadamard's conjecture](https://en.wikipedia.org/wiki/Hadamard_matrix#Hadamard_conjecture)

The Hadamard conjecture (`Hadamard.HadamardConjecture`) asks for a Hadamard matrix of
every order $4k$. The classical constructions below give Hadamard matrices for many
orders. Their formalisations are in
[rhadbangto/hadamard-paley-formal](https://github.com/rhadbangto/hadamard-paley-formal).
-/

@[expose] public section

namespace Hadamard

set_option linter.style.formal_proof_palomar false in
/-- Paley I: for a prime $q \equiv 3 \pmod 4$ there is a Hadamard matrix of order $q+1$. -/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/rhadbangto/hadamard-paley-formal/blob/main/Hadamard/Paley.lean"]
theorem exists_hadamard_paley (q : ℕ) (hq : q.Prime) (h4 : q % 4 = 3) :
    ∃ M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ, IsHadamard' M := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Paley II: for a prime $q \equiv 1 \pmod 4$ there is a Hadamard matrix of order
$2(q+1)$. -/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/rhadbangto/hadamard-paley-formal/blob/main/Hadamard/PaleyII.lean"]
theorem exists_hadamard_paleyII (q : ℕ) (hq : q.Prime) (h4 : q % 4 = 1) :
    ∃ M : Matrix (Fin (2 * (q + 1))) (Fin (2 * (q + 1))) ℝ, IsHadamard' M := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Sylvester: for every $k$ there is a Hadamard matrix of order $2^k$. -/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/rhadbangto/hadamard-paley-formal/blob/main/Hadamard/PaleyFamily.lean"]
theorem exists_hadamard_two_pow (k : ℕ) :
    ∃ M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, IsHadamard' M := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- If Hadamard matrices of orders $m$ and $n$ exist, so does one of order $m n$. -/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/rhadbangto/hadamard-paley-formal/blob/main/Hadamard/PaleyFamily.lean"]
theorem exists_hadamard_mul {m n : ℕ} (hm : ∃ M : Matrix (Fin m) (Fin m) ℝ, IsHadamard' M)
    (hn : ∃ M : Matrix (Fin n) (Fin n) ℝ, IsHadamard' M) :
    ∃ M : Matrix (Fin (m * n)) (Fin (m * n)) ℝ, IsHadamard' M := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Williamson: four symmetric, pairwise-commuting $\pm 1$ matrices of size $n \times n$
with $AA^\top + BB^\top + CC^\top + DD^\top = 4n \cdot 1$ give a Hadamard matrix of order
$4n$. -/
@[category research solved, AMS 15, formal_proof using lean4 at
  "https://github.com/rhadbangto/hadamard-paley-formal/blob/main/Hadamard/Williamson.lean"]
theorem exists_hadamard_williamson {n : ℕ} (hn : 0 < n) (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (hAe : ∀ i j, A i j ∈ ({1, -1} : Finset ℝ)) (hBe : ∀ i j, B i j ∈ ({1, -1} : Finset ℝ))
    (hCe : ∀ i j, C i j ∈ ({1, -1} : Finset ℝ)) (hDe : ∀ i j, D i j ∈ ({1, -1} : Finset ℝ))
    (hA : A.transpose = A) (hB : B.transpose = B) (hC : C.transpose = C) (hD : D.transpose = D)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hAD : A * D = D * A)
    (hBC : B * C = C * B) (hBD : B * D = D * B) (hCD : C * D = D * C)
    (hsum : A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose
      = ((4 * n : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, IsHadamard' M := by
  sorry

end Hadamard
