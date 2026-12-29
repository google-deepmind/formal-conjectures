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
# Erdős Problem 837

*References:*
- [erdosproblems.com/837](https://www.erdosproblems.com/837)
- [JoLu14] Johnston, T. and Lu, L., *Strong Jumps and Lagrangians of Non-Uniform Hypergraphs*.
  [arXiv:1403.1220](https://arxiv.org/abs/1403.1220) (2014).
-/

@[expose] public section

namespace Erdos837

open Filter Asymptotics

def erdos_837.answer : Set ℝ := sorry

/--
Let $k\geq 2$ and $A_k\subseteq [0,1]$ be the set of $\alpha$ such that there exists some
$\beta(\alpha)>\alpha$ with the property that, if $G_1,G_2,\ldots$ is a sequence of $k$-uniform
hypergraphs with
$$\liminf \frac{e(G_n)}{\binom{\lvert G_n\rvert}{k}} >\alpha$$
then there exist subgraphs $H_n\subseteq G_n$ such that $\lvert H_n\rvert \to \infty$ and
$$\liminf \frac{e(H_n)}{\binom{\lvert H_n\rvert}{k}} >\beta,$$
and further that this property does not necessarily hold if $>\alpha$ is replaced by $\geq \alpha$.
What is $A_3$?

Read literally, $\alpha = 1$ belongs to every $A_k$: no edge density exceeds $1$, so the property
holds vacuously, and complete hypergraphs show that it fails once $>\alpha$ is replaced by
$\geq \alpha$. So `erdos_837.answer` must contain $1$. Johnston and Lu [JoLu14] also count $1$ as
a degenerate weak jump (their weak jumps for graphs are $0, \frac{1}{2}, \frac{2}{3}, \ldots$ and
$1$), although the value $A_2 = \{1 - \frac{1}{k} : k \geq 1\}$ quoted on erdosproblems.com
omits it.
-/
@[category research open, question value, AMS 5]
theorem erdos_837 :
    {α : ℝ | α ∈ Set.Icc 0 1 ∧ ∃ β : ℝ, α < β ∧
    Hypergraph.HasDensityJump 3 α β true ∧ ¬ Hypergraph.HasDensityJump 3 α β false}
      = erdos_837.answer := by
  sorry

end Erdos837
