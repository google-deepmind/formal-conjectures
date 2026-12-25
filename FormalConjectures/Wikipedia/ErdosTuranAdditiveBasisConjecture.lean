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
# Erdős–Turán conjecture on additive bases

The Erdős–Turán conjecture on additive bases is an open problem in additive number theory
posed by Paul Erdős and Pál Turán in 1941. It states that if $A \subseteq \mathbb{N}$ is an
additive basis of order 2 (meaning every sufficiently large natural number can be written as
$a_1 + a_2$ with $a_1, a_2 \in A$), then the representation function
$r_A(n) = |\{(a_1, a_2) \in A \times A : a_1 + a_2 = n\}|$ cannot be bounded; that is,
$\limsup_{n \to \infty} r_A(n) = \infty$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Tur%C3%A1n_conjecture_on_additive_bases)
- Erdős, P.; Turán, P. (1941), "On a problem of Sidon in additive number theory, and on some related problems", *J. London Math. Soc.* 16: 212–215.
-/

@[expose] public section

namespace ErdosTuranAdditiveBasisConjecture

open Finset

/-- The representation function $r_A(n)$ counts the number of pairs $(a_1, a_2) \in A \times A$
such that $a_1 + a_2 = n$. -/
def representationFunction (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun a ↦ a ∈ A ∧ n - a ∈ A)).card

/-- A set $A \subseteq \mathbb{N}$ is an (asymptotic) additive basis of order 2 if every
sufficiently large natural number $n$ can be written as $a_1 + a_2$ for some $a_1, a_2 \in A$. -/
def IsAdditiveBasis2 (A : Set ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a1 ∈ A, ∃ a2 ∈ A, a1 + a2 = n

@[category test, AMS 11]
lemma isAdditiveBasis2_univ : IsAdditiveBasis2 Set.univ := by
  use 0
  intro n _
  exact ⟨0, Set.mem_univ _, n, Set.mem_univ _, zero_add n⟩

@[category test, AMS 11]
lemma representationFunction_univ_zero : representationFunction Set.univ 0 = 1 := rfl

@[category test, AMS 11]
lemma representationFunction_univ_four : representationFunction Set.univ 4 = 5 := rfl

/--
**Erdős–Turán Conjecture on Additive Bases**

If $A \subseteq \mathbb{N}$ is an additive basis of order 2, then its representation function
$r_A(n) = |\{(a_1, a_2) \in A \times A : a_1 + a_2 = n\}|$ is unbounded, i.e.,
$\limsup_{n \to \infty} r_A(n) = \infty$.
-/
@[category research open, AMS 11]
theorem erdos_turan_additive_basis_conjecture (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : IsAdditiveBasis2 A) :
    ∀ M : ℕ, ∃ n : ℕ, representationFunction A n ≥ M := by
  sorry

end ErdosTuranAdditiveBasisConjecture
