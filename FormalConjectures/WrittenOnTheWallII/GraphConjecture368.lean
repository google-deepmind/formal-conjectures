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
# Written on the Wall II - Conjecture 368

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture368

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 368](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge 1 + k,$$
where $\gamma_t(T)$ is the total domination number and $k$ is the first step of the Havel–Hakimi
process at which a zero appears: start from the degree sequence in non-increasing order, and at each
step remove the largest entry $d$ and subtract one from each of the next $d$ entries.

The claim is false. Take a path $b_1 b_2 b_3$ and attach to each $b_i$ a path $b_i c_i t_i$. Give
$c_1$ two leaves, $c_2$ and $c_3$ three leaves each, and each $t_i$ four leaves ($29$ vertices).
Here $\gamma_t = 6$, attained by $\{c_1, t_1, c_2, t_2, c_3, t_3\}$, and the first zero appears at
step $k = 6$, so the right side is $7$. The register's own counterexample has the same shape.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000290&version=1"]
theorem conjecture368 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.IsTree → 2 < Fintype.card α →
      let s : List ℕ := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
      let k := sInf {i | 0 ∈ havelHakimiStep^[i] s ∨ havelHakimiStep^[i] s = []}
      1 + k ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture368
