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
# The kissing number in dimension five

A *kissing configuration* in $\mathbb{R}^n$ is a finite set of unit vectors whose pairwise
distances are all at least $1$, equivalently whose pairwise angles are all at least $60°$.
The kissing number $\tau_n$ is the largest size of such a configuration.

The kissing number is known to satisfy $40 \le \tau_5 \le 44$. The exact value of $\tau_5$
is open.

*References:*
- [CS99] J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Springer (1999), Chapter 1, Table 1.5.
- [MO18] F. Machado and F. de Oliveira Filho, *Improving the semidefinite programming bound for
  the kissing number by exploiting polynomial symmetry*, Experimental Mathematics (2018).
-/

@[expose] public section

namespace KissingNumber

/-- A kissing configuration in $\mathbb{R}^n$: a finite set of unit vectors with pairwise
distances at least $1$. -/
def IsKissingConfiguration (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖

/-- The kissing number $\tau_n$: the largest size of a kissing configuration in
$\mathbb{R}^n$. -/
noncomputable def kissingNumber (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
    S.card = k ∧ IsKissingConfiguration n S}

/-- The value of the kissing number in dimension five is not known; this placeholder
stands for it. -/
def kissingNumberFive.answer : ℕ := sorry

/-- **The kissing number in dimension five.** Determine $\tau_5$. The known bounds are
$40 \le \tau_5 \le 44$. -/
@[category research open, AMS 52]
theorem kissingNumber_five : kissingNumber 5 = kissingNumberFive.answer := by
  sorry

end KissingNumber
