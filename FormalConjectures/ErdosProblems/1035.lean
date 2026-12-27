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
# Erdős Problem 1035

*References:*
- [erdosproblems.com/1035](https://www.erdosproblems.com/1035)
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [HHKK26] Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
  [*Spanning hypercubes in graphs of high minimum degree*](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf)
  (2026).
-/

@[expose] public section

namespace Erdos1035

/--
Is there a constant $c > 0$ such that every graph on $2^n$ vertices with minimum degree
$> (1-c) \cdot 2^n$ contains the $n$-dimensional hypercube $Q_n$?

Howe, Huffman, Kohlmeyer and Kruer [HHKK26, Theorem 1] answered this question of Erdős
[Er93, p. 345] affirmatively with $c = 1/(2 \cdot 10^{250})$. Their
[Lean proof](https://github.com/Ghuffy1/erdos-1035/blob/c57dc858acc3aa88cf3f04f3a9c6166065d920a5/Erdos1035.lean#L5994-L6025)
proves the statement for all $n$.

See also [576] for the extremal number of edges that guarantee a $Q_n$.
-/
@[category research solved, question, AMS 5]
theorem erdos_1035 :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  sorry

end Erdos1035
