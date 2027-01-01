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
# Ruzsa numbers and the structure of extremal bases

For $A \subseteq \mathbb{Z}/m\mathbb{Z}$ and $n \in \mathbb{Z}/m\mathbb{Z}$, let $\sigma_A(n)$ be
the number of ordered pairs $(a, a')$ in $A^2$ with $a + a' \equiv n \pmod{m}$. The Ruzsa number
$R_m$ is the least $r$ such that some $A$ has $1 \le \sigma_A(n) \le r$ for all $n$. Ruzsa proved
that $R_m$ is bounded by an absolute constant. Let $\mathcal{A}_m$ be the set of
$A \subseteq [0, m - 1]$ with $1 \le \sigma_A(n) \le R_m$ for all $n$.

The paper disproves the conjecture of Ding and Zhao that $|R_{m+1} - R_m| \le 1$, and poses several
problems on the structure of the sets in $\mathcal{A}_m$. The three problems formalized here ask
whether $\mathcal{A}_m$ contains sets of different sizes, whether the largest cyclic gap of a set in
$\mathcal{A}_m$ is $o(m)$, and whether the proportion of even elements tends to $1 / 2$ for even
$m$.

*Reference:* [arxiv/2606.11069](https://arxiv.org/abs/2606.11069)
**Adjacent comparison bounds and extremal sets for Ruzsa numbers**
-/

@[expose] public section

namespace Arxiv.«2606.11069»

/-- The number of ordered pairs $(a, a')$ in $A^2$ with $a + a' \equiv n \pmod{m}$. -/
def sigma (m : ℕ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => (p.1 + p.2) % m = n).card

/-- $A \subseteq [0, m - 1]$ represents every residue modulo `m` between $1$ and `r` times. -/
def IsBounded (m r : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range m ∧ ∀ n < m, 1 ≤ sigma m A n ∧ sigma m A n ≤ r

/-- The Ruzsa number $R_m$: the least `r` for which some set `A` is `r`-bounded. -/
noncomputable def ruzsaNumber (m : ℕ) : ℕ := sInf {r | ∃ A, IsBounded m r A}

/-- The family $\mathcal{A}_m$ of sets that attain the Ruzsa number $R_m$. -/
def extremalSets (m : ℕ) : Set (Finset ℕ) := {A | IsBounded m (ruzsaNumber m) A}

/-- The distance from $a \in A$ to the next element of `A`, going around modulo `m`. -/
noncomputable def gap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  sInf {d | 0 < d ∧ (a + d) % m ∈ A}

/-- The largest cyclic gap $G(A)$ of $A \subseteq [0, m - 1]$. -/
noncomputable def largestGap (m : ℕ) (A : Finset ℕ) : ℕ := A.sup (gap m A)

/-- The proportion $p_m(A)$ of even elements in `A`. -/
noncomputable def evenProportion (A : Finset ℕ) : ℝ := ((A.filter Even).card : ℝ) / A.card

/--
**Problem 1.** For all sufficiently large $m$, are there two sets in $\mathcal{A}_m$ of different
sizes?
-/
@[category research open, question, AMS 11]
theorem extremalSets_different_card :
    ∃ M, ∀ m ≥ M, ∃ A₁ ∈ extremalSets m, ∃ A₂ ∈ extremalSets m, A₁.card ≠ A₂.card := by
  sorry

/--
**Problem 2.** Is $G(A) / m$ uniformly small over $A \in \mathcal{A}_m$, that is, does
$\sup_{A \in \mathcal{A}_m} G(A) / m$ tend to $0$? The paper shows that its upper limit is at most
$1 / 2$.
-/
@[category research open, question, AMS 11]
theorem extremalSets_largestGap_small :
    ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ A ∈ extremalSets m, (largestGap m A : ℝ) / m ≤ ε := by
  sorry

/--
**Problem 3.** For even $m$, does $\sup_{A \in \mathcal{A}_m} |p_m(A) - 1 / 2|$ tend to $0$?
-/
@[category research open, question, AMS 11]
theorem extremalSets_even_proportion :
    ∀ ε > 0, ∃ M, ∀ m ≥ M, Even m → ∀ A ∈ extremalSets m, |evenProportion A - 1 / 2| ≤ ε := by
  sorry

end Arxiv.«2606.11069»
