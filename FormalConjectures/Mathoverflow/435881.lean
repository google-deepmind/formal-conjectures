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
# Mathoverflow 435881: Unimodality of the number of triangle-free graphs by edges

Let $f(n, e)$ be the number of labelled triangle-free graphs on $n$ vertices and $e$ edges.
The question asks whether $f(n, e)$ is unimodal in $e$: for each $n$ there is a mode $m$
such that $f(n, e) \leq f(n, e + 1)$ for $e < m$ and $f(n, e) \geq f(n, e + 1)$ for $e \geq m$.

Equivalently, if $G$ is the $3$-uniform linear hypergraph with vertex set $\binom{[n]}{2}$
and edges $\{\{i,j\},\{j,k\},\{k,i\}\}$ for distinct $i,j,k$, is the independence polynomial
of $G$ unimodal?

The same question on Mathematics Stack Exchange received a comment that a container theorem
makes $f(n, e)$ asymptotically unimodal for $m \geq C n^{3/2}$, which does not settle
unimodality for every $n$ and every $e$.

*References:*
- [mathoverflow/435881](https://mathoverflow.net/questions/435881).
- [math.stackexchange/4590911](https://math.stackexchange.com/questions/4590911).
-/

@[expose] public section

namespace Mathoverflow435881

open SimpleGraph

/-- The number of labelled triangle-free graphs on $n$ vertices with exactly $e$ edges. -/
noncomputable def triangleFreeCount (n e : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) | G.CliqueFree 3 ∧ G.edgeSet.ncard = e}.ncard

/--
Is the number $f(n, e)$ of labelled triangle-free graphs on $n$ vertices and $e$ edges
unimodal in $e$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_435881 :
    ∀ n : ℕ, ∃ m : ℕ,
      (∀ e : ℕ, e < m → triangleFreeCount n e ≤ triangleFreeCount n (e + 1)) ∧
      (∀ e : ℕ, m ≤ e → triangleFreeCount n (e + 1) ≤ triangleFreeCount n e) := by
  sorry

end Mathoverflow435881
