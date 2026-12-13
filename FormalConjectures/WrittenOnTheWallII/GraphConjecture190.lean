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
# Written on the Wall II - Conjecture 190

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. It notes related results of
Mafuta (2-connected hBcfree graphs with $\delta \ge L_s/2$ are Hamiltonian) and Mukwembi (claw-free
graphs with $\delta > (L_s + 1)/2$ are Hamiltonian).
*Status update:* Proved unconditionally by Xiqiu Yan and Youming Liu (2026); preprint and
deterministic replay certificates archived at
[Zenodo DOI 10.5281/zenodo.25140112](https://doi.org/10.5281/zenodo.25140112).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture190

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 190](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices. If
$$\frac{L_s(G) + 1}{2} \le \sigma(G),$$
then $G$ has a Hamiltonian path. Here $L_s(G)$ is the largest number of leaves of a spanning tree
of $G$ and $\sigma(G)$ is the second smallest degree.

Proved unconditionally by Xiqiu Yan (Shanghai Pinghe School) and Youming Liu
(Chongqing University of Technology), 2026:
[https://doi.org/10.5281/zenodo.25140112](https://doi.org/10.5281/zenodo.25140112).
The proof establishes the contrapositive $L_s(G) \ge 2\sigma(G)$ for every connected
non-traceable simple graph $G$ on $n > 1$ vertices via three cases ($\delta(G) \ge \sigma(G)$,
$\delta(G) < \sigma(G)$ with $\sigma(G) \ge 6$, and $\delta(G) < \sigma(G)$ with
$\sigma(G) \in \{3, 4, 5\}$).
-/
@[category research solved, AMS 5]
theorem conjecture190 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture190
