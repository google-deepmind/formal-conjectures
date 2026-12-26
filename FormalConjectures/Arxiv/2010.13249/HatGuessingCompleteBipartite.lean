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
# Hat guessing on complete bipartite graphs

In the hat guessing game on a graph $G$, an adversary gives every vertex a hat colour from $q$
colours. Each vertex sees the colours of its neighbours, but not its own, and guesses its own
colour. The players choose their strategy in advance and win if, for every colouring, at least one
vertex guesses correctly. The hat guessing number $\mathrm{HG}(G)$ is the largest $q$ for which the
players have a winning strategy.

Gadouleau and Georgiou proved $\mathrm{HG}(K_{n,n}) \le n + 1$, which is tight for $n = 1, 2$.
He, Ido and Przybocki proved $\mathrm{HG}(K_{3,3}) = 3$ and conjectured
$\mathrm{HG}(K_{n,n}) \le n$ for all $n \ge 3$. Ranđelović proved the conjecture for all
sufficiently large $n$. The case $n = 4$, $\mathrm{HG}(K_{4,4}) = 4$, has a Lean proof [K44].

*References:*
* [HIP20] [arxiv/2010.13249](https://arxiv.org/abs/2010.13249)
  **Hat Guessing on Books and Windmills**
  by *Xiaoyu He, Yuzu Ido and Benjamin Przybocki*
* [GG15] M. Gadouleau and N. Georgiou, *New constructions and bounds for Winkler's hat game*,
  SIAM J. Discrete Math. 29 (2015), 823–834,
  [doi:10.1137/130944680](https://doi.org/10.1137/130944680).
* [Ra26] [arxiv/2611.38352](https://arxiv.org/abs/2611.38352)
  **Sublinear Bounds for Hat Guessing Numbers on Bipartite Graphs and Directed Blow-ups**
  by *Žarko Ranđelović*
* [K44] [recurshawn/hat-guessing-k44](https://github.com/recurshawn/hat-guessing-k44/tree/983c3dede09825dd64d6f421896d148e02f6583c),
  a Lean 4 proof that $\mathrm{HG}(K_{4,4}) = 4$. The upper bound relies on `native_decide`.
-/

@[expose] public section

namespace Arxiv.«2010.13249»

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, ∃ v, s v (fun u => c u) = c v

/-- The hat guessing number of `G`: the largest `q` such that the players have a winning strategy
with `q` colours. -/
noncomputable def hatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- **Conjecture 5.1** of [HIP20]. For $n \ge 3$, $\mathrm{HG}(K_{n,n}) \le n$. -/
@[category research open, AMS 5 91]
theorem hatGuessingNumber_completeBipartiteGraph_le {n : ℕ} (hn : 3 ≤ n) :
    hatGuessingNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ n := by
  sorry

/-- Gadouleau and Georgiou [GG15]: $\mathrm{HG}(K_{n,n}) \le n + 1$. -/
@[category research solved, AMS 5 91]
theorem hatGuessingNumber_completeBipartiteGraph_le_add_one (n : ℕ) :
    hatGuessingNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ n + 1 := by
  sorry

/-- **Theorem 1.3** of [HIP20]. $\mathrm{HG}(K_{3,3}) = 3$. -/
@[category research solved, AMS 5 91]
theorem hatGuessingNumber_completeBipartiteGraph_three :
    hatGuessingNumber (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 := by
  sorry

/-- Ranđelović [Ra26]: the conjecture holds for all sufficiently large $n$. In fact
$\mathrm{HG}(K_{n,n}) \le (1 + o(1)) n / \log \log n$. -/
@[category research solved, AMS 5 91]
theorem hatGuessingNumber_completeBipartiteGraph_le_of_large :
    ∃ N, ∀ n ≥ N, hatGuessingNumber (completeBipartiteGraph (Fin n) (Fin n)) ≤ n := by
  sorry

/-- The case $n = 4$ of the conjecture, with equality: $\mathrm{HG}(K_{4,4}) = 4$ [K44]. The
winning strategy with $4$ colours is checked by the kernel; the bound $\le 4$ relies on four
`native_decide` checks, so there is no Palomar entry yet. -/
@[category research solved, AMS 5 91]
theorem hatGuessingNumber_completeBipartiteGraph_four :
    hatGuessingNumber (completeBipartiteGraph (Fin 4) (Fin 4)) = 4 := by
  sorry

end Arxiv.«2010.13249»
