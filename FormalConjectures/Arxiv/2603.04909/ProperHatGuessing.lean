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
# The proper hat guessing number

In the hat guessing game on a graph $G$, an adversary gives every vertex a hat colour from $q$
colours. Each vertex sees the colours of its neighbours and guesses its own colour. The players
choose their strategy in advance and win if at least one vertex guesses correctly. In the proper
version the adversary may only use proper colourings, so adjacent vertices get different colours.
The proper hat guessing number $\mathrm{HG}_P(G)$ is the largest $q$ for which the players have a
winning strategy.

The paper shows $\mathrm{HG}_P(K_n) = 2n - 1$ for $n \ge 2$. For $K_n - e$, the complete graph minus
an edge, it shows that $\mathrm{HG}_P$ is $2n - 3$ or $2n - 2$, and asks which.

This problem is solved: $\mathrm{HG}_P(K_n - e) = 2n - 2$ for every $n \ge 3$. A complete Lean
proof of the statement below is in
[lean-proofs/hat-guessing](https://github.com/TomaszHoogendijk/lean-proofs/tree/8eeaf343c1e22f9caa0dbb8af83230982ceef493/hat-guessing).
It has been submitted to the Palomar registry; the `formal_proof` link will be added
once it is registered.

*Reference:* [arxiv/2603.04909](https://arxiv.org/abs/2603.04909)
**Hat guessing with proper colorings**
by *Sam Adriaensen, Peter Bentley, Anurag Bishnoi, Wouter Cames van Batenburg, Michael Kreiger,
Lars van der Kuil, Saptarshi Mandal, Anurag Ramachandran and James Tuite*
-/

@[expose] public section

namespace Arxiv.«2603.04909»

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- The complete graph on `n` vertices minus the edge between vertices $0$ and $1$. Two distinct
vertices are adjacent unless their labels add up to $1$. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a.val + b.val ≠ 1

/-- The answer is $2n - 2$. The paper shows that it is $2n - 3$ or $2n - 2$. -/
def properHatGuessingNumber_completeGraphMinusEdge.answer : ℕ → ℕ := fun n => 2 * n - 2

/-- **Problem 7.4.** What is the proper hat guessing number of $K_n - e$, the complete graph minus
an edge? The paper shows that it is either $2n - 3$ or $2n - 2$. -/
@[category research solved, question value, AMS 5 91]
theorem properHatGuessingNumber_completeGraphMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    properHatGuessingNumber (completeGraphMinusEdge n) =
      properHatGuessingNumber_completeGraphMinusEdge.answer n := by
  sorry

end Arxiv.«2603.04909»
