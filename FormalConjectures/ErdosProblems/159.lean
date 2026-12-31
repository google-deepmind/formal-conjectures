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
# Erdős Problem 159

*References:*
- [erdosproblems.com/159](https://www.erdosproblems.com/159)
- [Er78] Erdős, P., Problems and results in combinatorial analysis and combinatorial number
  theory. Proc. Ninth Southeastern Conf. Combinatorics, Graph Theory and Computing (1978), 29-40.
- [Sp77] Spencer, J., Asymptotic lower bounds for Ramsey functions. Discrete Math. (1977), 69-76.
- [EFRS78] Erdős, P., Faudree, R. J., Rousseau, C. C., Schelp, R. H., On cycle-complete
  graph Ramsey numbers. J. Graph Theory (1978), 53-64.
-/

@[expose] public section

namespace Erdos159

/--
There exists some constant $c>0$ such that
$$R(C_4,K_n) \ll n^{2-c}.$$

The prize of $100 is offered in [Er78] for a proof or disproof.

This problem is #17 in Ramsey Theory in the graphs problem collection.
-/
@[category research open, AMS 5]
theorem erdos_159 :
    ∃ (c : ℝ) (_ : 0 < c) (C : ℝ),
      ∀ (n : ℕ), 1 ≤ n →
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - c) := by
  sorry

open Filter

/--
Szemerédi's upper bound: $R(C_4, K_n) = O(n^2 / (\log n)^2)$.
The result is mentioned in [EFRS78].
-/
@[category research solved, AMS 5]
theorem erdos_159.variants.upper_bound :
    (fun n : ℕ => (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (SimpleGraph.completeGraph (Fin n)) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) := by
  sorry

/--
Spencer's lower bound: $R(C_4, K_n) = \Omega(n^{3/2} / (\log n)^{3/2})$,
i.e. $n^{3/2}/(\log n)^{3/2} = O(R(C_4,K_n))$ [Sp77].
-/
@[category research solved, AMS 5]
theorem erdos_159.variants.lower_bound :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) / (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (SimpleGraph.completeGraph (Fin n)) : ℝ)) := by
  sorry

end Erdos159
