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
# Do perfect powers repel partition numbers?

Let $p(n)$ be the number of partitions of `n`. Sun conjectured that $p(n)$ is never a perfect power
for $n > 1$. Merca, Ono and Tsai confirm this in many cases using work of Bennett and Siksek on
Diophantine equations, and conjecture that perfect powers repel the partition numbers in the
following sense: if $\Delta_k(n)$ is the distance from $p(n)$ to the nearest `k`-th power, then for
each $k > 1$ and $d \ge 0$ only finitely many `n` satisfy $\Delta_k(n) \le d$.

*Reference:* [arxiv/2501.03754](https://arxiv.org/abs/2501.03754)
**Do perfect powers repel partition numbers?**
by *Mircea Merca, Ken Ono, Wei-Lun Tsai*
-/

@[expose] public section

namespace Arxiv.«2501.03754»

/-- The distance $\Delta_k(n)$ between the partition number $p(n)$ and the nearest `k`-th power of a
natural number. -/
noncomputable def distToPower (k n : ℕ) : ℕ :=
  sInf {δ : ℕ | ∃ m : ℕ, δ = ((Nat.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k).natAbs}

/-- Conjecture of Sun: if $n > 1$, then $p(n)$ is not a `k`-th power of an integer for any
$k > 1$. -/
@[category research open, AMS 5 11]
theorem partition_not_perfect_power (n : ℕ) (hn : 1 < n) (k : ℕ) (hk : 1 < k) :
    ¬ ∃ m : ℕ, Nat.card (Nat.Partition n) = m ^ k := by
  sorry

/-- Conjecture 1 of Merca–Ono–Tsai: if $k > 1$ and $d \ge 0$, then there are only finitely many `n`
for which $p(n)$ lies within `d` of a `k`-th power. -/
@[category research open, AMS 5 11]
theorem finite_partition_near_perfect_power (k : ℕ) (hk : 1 < k) (d : ℕ) :
    {n : ℕ | distToPower k n ≤ d}.Finite := by
  sorry

end Arxiv.«2501.03754»
