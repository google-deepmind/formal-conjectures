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
# Mathoverflow 468790: Consecutive integers of the form $2^a 3^b 5^c$

Let $\mathcal{N} = \{2^a 3^b 5^c : a, b, c \geq 0\}$ be the set of $5$-smooth numbers, and
order $\mathcal{N} = \{N_0 < N_1 < \dots\}$. The intervals $I_k = [N_k, N_{k+1})$ partition
the positive integers. Call $I_k$ exceptional if $N_k$ is odd, and let $E$ be the union of all
exceptional intervals.

Is it true that $E$ has asymptotic density zero?

The analogous statement for $\{2, 3\}$-smooth numbers follows from the equidistribution of
$n \log_2 3$ modulo $1$. The question is motivated by asymptotically automatic sequences: a
positive answer would give a sequence that is asymptotically automatic in bases $2$, $3$
and $5$. A November 2026 manuscript proving Konieczny's converse conjecture on the sets of
bases of asymptotic automaticity notes that it does not decide whether the exceptional
intervals between consecutive $P$-smooth numbers have density zero for $|P| \geq 3$.

*References:*
- [mathoverflow/468790](https://mathoverflow.net/questions/468790).
- J. Konieczny, *On asymptotically automatic sequences*, Acta Arith. 215 (2024).
-/

@[expose] public section

namespace Mathoverflow468790

/--
The largest $5$-smooth number not exceeding $n$. For $n \geq 1$ this is the left endpoint
$N_k$ of the interval $I_k$ containing $n$.
-/
noncomputable def leftEndpoint (n : ℕ) : ℕ :=
  sSup {m : ℕ | m ∈ Nat.smoothNumbers 6 ∧ m ≤ n}

/--
The union $E$ of the exceptional intervals: the positive integers $n$ whose interval
$I_k \ni n$ starts at an odd $5$-smooth number $N_k$.
-/
def exceptionalUnion : Set ℕ :=
  {n : ℕ | 0 < n ∧ Odd (leftEndpoint n)}

/-- Does the union $E$ of the exceptional intervals have asymptotic density zero? -/
@[category research open, question, AMS 11]
theorem mathoverflow_468790 : exceptionalUnion.HasDensity 0 := by
  sorry

end Mathoverflow468790
