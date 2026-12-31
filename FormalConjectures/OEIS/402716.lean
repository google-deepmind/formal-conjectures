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
# Minimum support of a reduced edge polynomial on connected graphs

For each connected simple graph $G$ on $n$ vertices, reduce
$1 - \prod_{uv \in E(G)} (1 - x_u x_v)$ using $x_i^2 = x_i$ and collect like terms.
The sequence $a(n)$ is the minimum number of nonzero terms over all such graphs.

*References:*
- [A402716](https://oeis.org/A402716)
-/

@[expose] public section

namespace OeisA402716

/-- Order vertices so each vertex after the first has an earlier neighbour.
Such an order exists by growing a connected set one vertex at a time. Conversely
every such order gives a connected graph. Store pairs of the vertex bit and
the mask of its earlier neighbours, in reverse order. -/
def graphs : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (graphs n).flatMap fun g ↦
    ((List.range (2 ^ n)).filter fun m ↦ n == 0 || m != 0).map fun m ↦ (2 ^ n, m) :: g

/-- Alternating sum over independent subsets of the mask $S$. Split according
to whether the last vertex belongs to the subset. Including it deletes all
its neighbours among the remaining vertices and reverses the sign. -/
def alternating : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (b, m) :: g, s =>
    if s &&& b = 0 then alternating g s
    else alternating g s - alternating g (s - (s &&& m))

/-- On a Boolean input the edge polynomial is one minus the indicator of
independence. By inclusion-exclusion, the coefficient for a nonempty support
$S$ is $(-1)^{|S|+1}$ times the alternating sum. Its constant term is zero. -/
def terms (n : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun s ↦ s != 0 && alternating g s != 0).length

/-- Minimise over connected graphs up to relabelling. -/
def a (n : ℕ) : ℕ :=
  (graphs n).foldl (fun best g ↦ min best (terms n g)) (2 ^ n)

@[category test, AMS 5]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 5]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 5]
theorem a_4 : a 4 = 5 := by decide +kernel

@[category test, AMS 5]
theorem a_5 : a 5 = 9 := by decide +kernel

/--
"Conjecture: $a(n)$ is the minimum of $2^k - k - 1 + 2^{k-1} \sum_{i=1}^k (2^{l_i} - 1)$
over all $1 \le k \le n$ and all weak compositions $l_1 + \dots + l_k = n - k$
(achieved by a clique $K_k$ with $l_i$ leaves attached to vertex $i$; verified for $n \le 16$)."
-/
@[category research open, AMS 5]
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  sorry

end OeisA402716
