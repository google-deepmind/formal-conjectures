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
# Kourovka Notebook Problem 21.121(b)

by C. Shramov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.121(b).
-/

@[expose] public section

namespace Kourovka.«21.121b»

/-- The $p$-part $|G_{(p)}|$ of the order of a finite group $G$, i.e. the order of a Sylow
$p$-subgroup of $G$. -/
noncomputable def pPartOrder (p : ℕ) (G : Type) [Group G] : ℕ :=
  p ^ (Nat.card G).factorization p

/-- A group $\Gamma$ satisfies the *$p$-Jordan bound* with constants $J > 0$ and $e \ge 0$ if
every finite subgroup $G \le \Gamma$ contains a normal abelian subgroup $A \trianglelefteq G$
of order coprime to $p$ and of index at most $J \cdot |G_{(p)}|^e$. -/
def HasPJordanBound (p : ℕ) (Γ : Type) [Group Γ] (J e : ℝ) : Prop :=
  0 < J ∧ 0 ≤ e ∧
  ∀ (G : Subgroup Γ), Finite G →
    ∃ A : Subgroup G,
      A.Normal ∧
      (∀ a b : A, a * b = b * a) ∧
      Nat.Coprime (Nat.card A) p ∧
      (A.index : ℝ) ≤ J * ((pPartOrder p G : ℕ) : ℝ) ^ e

/-- A group $\Gamma$ is *$p$-Jordan* if it satisfies the $p$-Jordan bound for some constants
$J > 0$ and $e \ge 0$. -/
def IsPJordan (p : ℕ) (Γ : Type) [Group Γ] : Prop :=
  ∃ J e : ℝ, HasPJordanBound p Γ J e

/-- The *$p$-Jordan exponent* $e(\Gamma)$ of a $p$-Jordan group $\Gamma$ is the infimum of
all $e \ge 0$ for which $\Gamma$ satisfies the $p$-Jordan bound for some $J = J(e) > 0$. -/
noncomputable def pJordanExponent (p : ℕ) (Γ : Type) [Group Γ] : ℝ :=
  sInf {e : ℝ | ∃ J : ℝ, HasPJordanBound p Γ J e}

/--
Let $p$ be a prime number. A group $\Gamma$ is called $p$-Jordan if there exist constants $J$
and $e$ such that any finite subgroup $G \subset \Gamma$ contains a normal abelian subgroup
of order coprime to $p$ and of index at most $J \cdot |G_{(p)}|^e$. Let the $p$-Jordan exponent
$e(\Gamma)$ be the infimum of all constants $e$ for which this bound holds for some
$J = J(e)$. Is it true that $e(\Gamma) \le 3$ for any $p$-Jordan group $\Gamma$?

Part (a) of Problem 21.121 was answered negatively in September 2026; part (b) remains open.

A December 2026 manuscript claims an affirmative answer to part (b): its Corollary 2 deduces
$e(\Gamma) \le 3$ for every $p$-Jordan group from an index bound with exponent $3$ under a weaker
hypothesis on finite subgroups of order coprime to $p$
([proof record](https://itsdavis.com/solved-conjectures/results/shramov-kourovka-21-121b-p-jordan/proof/)).
The argument is not formalized in Lean, so the status is kept as open.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_121b :
    ∀ (p : ℕ), p.Prime → ∀ (Γ : Type) [Group Γ],
      IsPJordan p Γ → pJordanExponent p Γ ≤ 3 := by
  sorry

end Kourovka.«21.121b»
