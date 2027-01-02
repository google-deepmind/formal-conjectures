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
# Kourovka Notebook Problem 21.116

by E. Schesler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.116
(see also Problem 15.12 for the definition of a branch group).
-/

@[expose] public section

namespace Kourovka.«21.116»

/-- A bounded $G$-invariant homogeneous $n$-cochain with trivial real coefficients:
a bounded function $f : G^{n+1} 	o \mathbb{R}$ satisfying
$f(g x_0, \dots, g x_n) = f(x_0, \dots, x_n)$ for all $g \in G$. -/
def BoundedCochain (G : Type*) [Group G] (n : ℕ) : Type _ :=
  { f : (Fin (n + 1) → G) → ℝ //
    (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ (∀ (g : G) (x : Fin (n + 1) → G), f (fun i => g * x i) = f x) }

/-- The homogeneous bar coboundary operator
$(\delta f)(x_0, \dots, x_{n+1}) = \sum_{i=0}^{n+1} (-1)^i f(x_0, \dots, \hat{x}_i, \dots,
x_{n+1})$.
-/
def coboundary {G : Type*} [Group G] {n : ℕ}
    (f : (Fin (n + 1) → G) → ℝ) (x : Fin (n + 2) → G) : ℝ :=
  ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * f (x ∘ i.succAbove)

/-- A group $G$ is *boundedly acyclic* if its bounded cohomology $H_b^n(G; \mathbb{R})$ with
trivial real coefficients vanishes in all positive degrees $n \ge 1$, i.e., every bounded
$G$-invariant $(n+1)$-cocycle is the coboundary of a bounded $G$-invariant $n$-cochain. -/
def IsBoundedlyAcyclic (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ) (f : BoundedCochain G (n + 1)),
    (∀ x, coboundary f.1 x = 0) →
    ∃ h : BoundedCochain G n, ∀ x, coboundary h.1 x = f.1 x

/--
A group is boundedly acyclic if its bounded cohomology with trivial real coefficients vanishes in
all positive degrees. Is every branch group boundedly acyclic?

The answer is negative. Nilradical's [counterexample and proof
record](https://nilradical.ai/results/kourovka-21-116/) gives a branch group with nonzero second
bounded cohomology. Its finite path prefixes give the vertices used by `IsBranchGroup`. An
inhomogeneous cocycle $c$ from the result gives the bounded homogeneous cocycle
$(x_0, x_1, x_2) \mapsto c(x_0^{-1} x_1)(x_1^{-1} x_2)$, and a bounded invariant primitive would
give a bounded primitive for $c$ by evaluation at $(1, g)$. The statement is recorded here in
negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_116 :
    ¬ (∀ (G : Type) [Group G], BranchGroup.IsBranchGroup G → IsBoundedlyAcyclic G
) := by
  sorry

end Kourovka.«21.116»
