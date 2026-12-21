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
# Erdős Problem 1216

*References:*
- [erdosproblems.com/1216](https://www.erdosproblems.com/1216)
- [St59] Stearns, R., *The voting problem*. Amer. Math. Monthly (1959), 761-763.
- [ErMo64] Erdős, P. and Moser, L., *On the representation of directed graphs as unions of
  orderings*. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1964), 125-132.
- [RePa70] Reid, K. B. and Parker, E. T., *Disproof of a conjecture of Erdős and Moser on
  tournaments*. J. Combinatorial Theory (1970), 225-238.
- [Sa94] Sanchez-Flores, A., *On tournaments and their largest transitive subtournaments*.
  Graphs Combin. (1994), 367-376.
- [Sa98b] Sanchez-Flores, A., *On tournaments free of large transitive subtournaments*.
  Graphs Combin. (1998), 181-200.

A tournament is a digraph in which every two distinct vertices are joined by exactly one
directed edge. Let $f(n)$ be the largest $k$ such that every tournament on $n$ vertices
contains a transitive subtournament on $k$ vertices. Erdős and Moser [ErMo64] asked whether
$f(n) = \lfloor \log_2 n \rfloor + 1$. Reid and Parker [RePa70] disproved this, proving
that $f(n) \geq \lfloor \log_2 n + 4 - \log_2 7 \rfloor$ for all $n \geq 14$; in particular
every tournament on fourteen vertices contains a transitive subtournament on five vertices,
while $\lfloor \log_2 14 \rfloor + 1 = 4$.
-/

@[expose] public section

namespace Erdos1216

/-- A list `l` of vertices spans a transitive tournament in `G`: the vertices are distinct
and every earlier vertex has an arc to every later vertex. -/
def IsTransTournament {V : Type*} (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- `G` contains a transitive subtournament on `k` vertices. -/
def HasTransitiveTournament {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ l : List V, l.length = k ∧ IsTransTournament G l

/-- Every tournament on `n` vertices contains a transitive subtournament on `k` vertices. -/
def Guaranteed (n k : ℕ) : Prop :=
  k ≤ n ∧ ∀ G : Digraph (Fin n), G.IsTournament → HasTransitiveTournament G k

open Classical in
/-- $f(n)$: the largest $k$ such that every tournament on $n$ vertices contains a transitive
subtournament on $k$ vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  Nat.findGreatest (Guaranteed n) n

/-- Erdős and Moser [ErMo64] asked whether $f(n) = \lfloor \log_2 n \rfloor + 1$. The answer
is no: Reid and Parker [RePa70] showed that $f(14) = 5$, while
$\lfloor \log_2 14 \rfloor + 1 = 4$. -/
@[category research solved, question, AMS 5]
theorem erdos_1216 : ¬ ∀ n : ℕ, 1 ≤ n → f n = Nat.log2 n + 1 := by
  sorry

/-- Stearns [St59] proved the lower bound $f(n) \geq \lfloor \log_2 n \rfloor + 1$. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.stearns (n : ℕ) (hn : 1 ≤ n) :
    Nat.log2 n + 1 ≤ f n := by
  sorry

/-- Erdős and Moser [ErMo64] proved the upper bound
$f(n) \leq 2 \lfloor \log_2 n \rfloor + 1$, and note that $f(7) = 3$. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.erdos_moser_upper (n : ℕ) (hn : 1 ≤ n) :
    f n ≤ 2 * Nat.log2 n + 1 := by
  sorry

/-- Erdős and Moser [ErMo64] note that $f(7) = 3$: no tournament on $7$ vertices forces a
transitive subtournament on $4$ vertices. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.f_seven : f 7 = 3 := by
  sorry

/-- Reid and Parker [RePa70] proved the lower bound
$f(n) \geq \lfloor \log_2 n + 4 - \log_2 7 \rfloor$ for all $n \geq 14$. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.reid_parker (n : ℕ) (hn : 14 ≤ n) :
    Nat.floor (Real.logb 2 n + 4 - Real.logb 2 7) ≤ f n := by
  sorry

/-- Sanchez-Flores [Sa94] improved the bound to
$f(n) \geq \lfloor \log_2 n - \log_2 55 \rfloor + 7$ for all $n \geq 55$. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.sanchez_flores_94 (n : ℕ) (hn : 55 ≤ n) :
    Nat.floor (Real.logb 2 n - Real.logb 2 55) + 7 ≤ f n := by
  sorry

/-- Sanchez-Flores [Sa98b] improved the bound to
$f(n) \geq \lfloor \log_2 n - \log_2 54 \rfloor + 7$ for all $n \geq 32$. -/
@[category research solved, AMS 5]
theorem erdos_1216.variants.sanchez_flores_98 (n : ℕ) (hn : 32 ≤ n) :
    Nat.floor (Real.logb 2 n - Real.logb 2 54) + 7 ≤ f n := by
  sorry

end Erdos1216
