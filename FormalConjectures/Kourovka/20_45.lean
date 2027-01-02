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
# Problem 20.45

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.45.
-/

@[expose] public section

namespace Kourovka.«20.45»

open Filter

/--
The number $e_b$ of elements of $G \leqslant \mathrm{GL}(n, \mathbb{Z})$ all of whose matrix
entries have absolute value at most $b$.
-/
noncomputable def entryCount {n : ℕ} (G : Subgroup (GL (Fin n) ℤ)) (b : ℕ) : ℕ :=
  {g : G | ∀ i j : Fin n, |((g : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i j| ≤ (b : ℤ)}.ncard

/--
(S. Kohl). Let $n$ be a positive integer, and let $G \leqslant \mathrm{GL}(n, \mathbb{Z})$ be
finitely generated. Given a bound $b \in \mathbb{N}$, let $e_b$ be the number of elements of $G$
all of whose matrix entries have absolute value $\leqslant b$. Does the limit
$\lim_{b \to \infty} \ln e_b / \ln b$ always exist?

The limit is taken in the extended real line, so that a limit equal to $+\infty$ counts as
existing.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_45 :
    ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (GL (Fin n) ℤ), G.FG →
      ∃ L : EReal,
        Tendsto (fun b : ℕ => ((Real.log (entryCount G b) / Real.log b : ℝ) : EReal)) atTop
          (nhds L) := by
  sorry

/-- The identity matrix has all entries of absolute value at most $1$. -/
@[category test, AMS 20]
theorem one_mem_entryBound {n : ℕ} (G : Subgroup (GL (Fin n) ℤ)) :
    (1 : G) ∈ {g : G | ∀ i j : Fin n, |((g : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i j| ≤ (1 : ℤ)} := by
  intro i j
  simp only [OneMemClass.coe_one, Units.val_one]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Kourovka.«20.45»
