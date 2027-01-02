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
# First-row periods of Laver tables

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Laver_table)

The $n$-th Laver table is the unique operation $\star$ on $\{1, \ldots, 2^n\}$ with
$p \star 1 \equiv p + 1 \pmod{2^n}$ and $p \star (q \star r) = (p \star q) \star (p \star r)$.
Here the element $p$ is represented by $p - 1 \in$ `ZMod (2 ^ n)`, so the element $1$ is `0`.
-/

@[expose] public section

namespace LaverTable

/-- `op` is the $n$-th Laver table, with the element $p \in \{1, \ldots, 2^n\}$ represented by
$p - 1$. -/
def IsLaverTable (n : ℕ) (op : ZMod (2 ^ n) → ZMod (2 ^ n) → ZMod (2 ^ n)) : Prop :=
  (∀ p, op p 0 = p + 1) ∧ ∀ p q r, op p (op q r) = op (op p q) (op p r)

/-- The period of the first row $q \mapsto 1 \star q$ of `op`. -/
noncomputable def firstRowPeriod (n : ℕ) (op : ZMod (2 ^ n) → ZMod (2 ^ n) → ZMod (2 ^ n)) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ q : ZMod (2 ^ n), op 0 (q + m) = op 0 q}

/--
Are the periods of the first rows of the Laver tables unbounded? Laver proved this assuming the
existence of a rank-into-rank cardinal. Wikipedia asks whether ZFC alone proves it.
-/
@[category research open, question, AMS 3 8]
theorem laver_first_row_unbounded :
    ∀ M : ℕ, ∃ n, ∀ op, IsLaverTable n op → M ≤ firstRowPeriod n op := by
  sorry

end LaverTable
