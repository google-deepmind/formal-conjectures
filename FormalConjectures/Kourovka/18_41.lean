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
# Problem 18.41

by D. Calegari

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.41.
-/

@[expose] public section

namespace Kourovka.«18.41»

open scoped commutatorElement
open Filter Topology

/--
The commutator length $\operatorname{cl}(g)$: the least number of commutators in $G$ whose product
is $g$. This is used for elements $g$ of the commutator subgroup.
-/
noncomputable def commutatorLength {G : Type*} [Group G] (g : G) : ℕ :=
  sInf {n : ℕ | ∃ x y : Fin n → G, (List.ofFn fun i => ⁅x i, y i⁆).prod = g}

/--
The stable commutator length
$\operatorname{scl}(g) = \lim_{n \to \infty} \operatorname{cl}(g^n)/n$.
-/
noncomputable def stableCommutatorLength {G : Type*} [Group G] (g : G) : ℝ :=
  limUnder atTop (fun n : ℕ => (commutatorLength (g ^ n) : ℝ) / n)

/-- The set of values of stable commutator length on the commutator subgroup of $G$. -/
noncomputable def sclSpectrum (G : Type*) [Group G] : Set ℝ :=
  stableCommutatorLength '' (commutator G : Set G)

/--
a) Let $F$ be a free group of rank $2$. It is known that $\operatorname{scl}(g) = 0$ only for
$g = 1$, and $\operatorname{scl}(g) \geqslant 1/2$ for all $1 \ne g \in [F, F]$.
Is $1/2$ an isolated value of $\operatorname{scl}$ on $[F, F]$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_41a :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ sclSpectrum (FreeGroup (Fin 2)),
      s ≠ 1 / 2 → ε ≤ |s - 1 / 2| := by
  sorry

/--
b) Let $F$ be a free group of rank $2$. Is there a nondegenerate interval in $\mathbb{R}$ in which
the set of values of $\operatorname{scl}$ on $[F, F]$ is dense?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_41b :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ closure (sclSpectrum (FreeGroup (Fin 2))) := by
  sorry

/--
c) Let $F$ be a free group of rank $2$. Is there some $T \in \mathbb{R}$ such that every rational
number $\geqslant T$ is a value of $\operatorname{scl}(g)$ for some $g \in [F, F]$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_41c :
    ∃ T : ℝ, ∀ q : ℚ, T ≤ (q : ℝ) →
      (q : ℝ) ∈ sclSpectrum (FreeGroup (Fin 2)) := by
  sorry

/-- The identity has commutator length zero. -/
@[category test, AMS 20]
theorem commutatorLength_one (G : Type*) [Group G] : commutatorLength (1 : G) = 0 := by
  apply Nat.sInf_eq_zero.mpr
  left
  exact ⟨Fin.elim0, Fin.elim0, by simp⟩

end Kourovka.«18.41»
