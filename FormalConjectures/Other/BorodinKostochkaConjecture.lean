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
# The Borodin–Kostochka conjecture

Brooks' theorem gives $\chi(G) \le \Delta(G)$ for every graph with $\Delta(G) \ge 3$ that contains
no $K_{\Delta(G) + 1}$. Borodin and Kostochka conjectured that, for $\Delta(G) \ge 9$, the bound
drops to $\Delta(G) - 1$ unless $G$ contains $K_{\Delta(G)}$ [BK77]. The value $9$ is best
possible: the lexicographic product $C_5[K_3]$ has $\Delta = 8$, $\omega = 6$ and $\chi = 8$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/the_borodin_kostochka_conjecture)
* [BK77] Borodin, O. V., Kostochka, A. V. (1977). "On an upper bound of a graph's chromatic
  number, depending on the graph's degree and density." *J. Combin. Theory Ser. B* 23,
  pp. 247--250.
* [Re99] Reed, B. (1999). "A strengthening of Brooks' theorem." *J. Combin. Theory Ser. B* 76,
  pp. 136--149.
* [CR13] Cranston, D. W., Rabern, L. (2013). "Coloring claw-free graphs with $\Delta - 1$ colors."
  *SIAM J. Discrete Math.* 27, pp. 534--549. [arXiv:1206.1269](https://arxiv.org/abs/1206.1269)
* [CR15] Cranston, D. W., Rabern, L. (2015). "Graphs with $\chi = \Delta$ have big cliques."
  *SIAM J. Discrete Math.* 29, pp. 1792--1814. [arXiv:1305.3526](https://arxiv.org/abs/1305.3526)
* [LSWZ26] Liu, F., Sun, S., Wang, Y., Zeng, J. (2026). "On the Borodin–Kostochka conjecture for
  graphs with large maximum degree." arXiv preprint.
  [arXiv:2603.16670](https://arxiv.org/abs/2603.16670)
* [Wa26] Wang, H. (2026). "A proof of the Borodin–Kostochka conjecture." Preprint, not yet
  refereed. [arXiv:2612.33470](https://arxiv.org/abs/2612.33470)
* [RV26] Rabern, B., Vlessis, C. (2026). "A partition proof of the Borodin–Kostochka conjecture."
  Preprint, not yet refereed. [arXiv:2612.39535](https://arxiv.org/abs/2612.39535)
-/

@[expose] public section

open SimpleGraph

namespace BorodinKostochkaConjecture

/--
**The Borodin–Kostochka conjecture.** Every finite graph $G$ with maximum degree
$\Delta(G) \ge 9$ satisfies $\chi(G) \le \max\{\omega(G), \Delta(G) - 1\}$ [BK77].

Wang [Wa26] and, with another proof, Rabern and Vlessis [RV26] claim proofs, both with a Lean
formalization. The preprints have not yet been refereed and no Palomar entry was found, so the
problem is kept open here.
-/
@[category research open, AMS 5]
theorem borodin_kostochka_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      9 ≤ G.maxDegree →
      G.chromaticNumber ≤ (max G.cliqueNum (G.maxDegree - 1) : ℕ) := by
  sorry

/-- Reed proved the conjecture for graphs with maximum degree at least $10^{14}$ [Re99]. -/
@[category research solved, AMS 5]
theorem borodin_kostochka_conjecture.variants.reed :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      10 ^ 14 ≤ G.maxDegree →
      G.chromaticNumber ≤ (max G.cliqueNum (G.maxDegree - 1) : ℕ) := by
  sorry

/-- Liu, Sun, Wang and Zeng lowered Reed's threshold: every graph with
$\Delta(G) \ge 5.3 \cdot 10^6$ and $\omega(G) < \Delta(G)$ satisfies $\chi(G) \le \Delta(G) - 1$
[LSWZ26] (arXiv preprint). -/
@[category research solved, AMS 5]
theorem borodin_kostochka_conjecture.variants.large_degree :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      5300000 ≤ G.maxDegree → G.cliqueNum < G.maxDegree →
      G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := by
  sorry

/-- The conjecture holds for claw-free graphs: a claw-free graph with $\Delta(G) \ge 9$ and no
clique on $\Delta(G)$ vertices is $(\Delta(G) - 1)$-colourable [CR13]. -/
@[category research solved, AMS 5]
theorem borodin_kostochka_conjecture.variants.claw_free :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G →
      9 ≤ G.maxDegree → G.cliqueNum < G.maxDegree →
      G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := by
  sorry

/-- If $\Delta(G) \ge 13$ and $\omega(G) \le \Delta(G) - 4$, then $\chi(G) \le \Delta(G) - 1$
[CR15]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000197"]
theorem borodin_kostochka_conjecture.variants.big_cliques :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      13 ≤ G.maxDegree → G.cliqueNum + 4 ≤ G.maxDegree →
      G.chromaticNumber ≤ (G.maxDegree - 1 : ℕ) := by
  sorry

end BorodinKostochkaConjecture
