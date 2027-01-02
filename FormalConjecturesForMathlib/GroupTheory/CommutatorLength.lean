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

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Commutator length and stable commutator length

The commutator length $\operatorname{cl}(g)$ of an element $g$ of a group $G$ is the least number
of commutators whose product is $g$; it has the junk value $0$ if $g$ does not lie in the
commutator subgroup. The stable commutator length is
$\operatorname{scl}(g) = \lim_{n \to \infty} \operatorname{cl}(g^n) / n$.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 18.40, 18.41
and 21.127.
-/

@[expose] public section

open Filter Topology

/-- The commutator length of `g`: the least number of commutators whose product is `g`. It has the
junk value `0` if `g` does not lie in the commutator subgroup. -/
noncomputable def commutatorLength {G : Type*} [Group G] (g : G) : ℕ :=
  sInf {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ commutatorSet G) ∧ l.prod = g}

/--
The stable commutator length
$\operatorname{scl}(g) = \lim_{n \to \infty} \operatorname{cl}(g^n)/n$.
-/
noncomputable def stableCommutatorLength {G : Type*} [Group G] (g : G) : ℝ :=
  limUnder atTop (fun n : ℕ => (commutatorLength (g ^ n) : ℝ) / n)
