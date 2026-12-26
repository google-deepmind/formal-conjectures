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
# Proper $h$-conflict-free colourings

A proper colouring of a graph is $h$-conflict-free if every vertex $v$ has at least
$\min\{h, \deg v\}$ colours that appear exactly once in its neighbourhood. The authors show that
for each fixed $h \ge 1$, $\chi_{\mathrm{pcf}}^h(G) \le h\Delta + O(\log \Delta)$, and
conjecture that
$\chi_{\mathrm{pcf}}^h(G) \le h\Delta + 1$ once the maximum degree $\Delta$ is large enough, which
would be tight.

*Reference:* [arxiv/2505.04543](https://arxiv.org/abs/2505.04543)
**New bounds for proper $h$-conflict-free colourings**
by *Quentin Chuet, Tianjiao Dai, Qiancheng Ouyang, François Pirot*
-/

@[expose] public section

namespace Arxiv.«2505.04543»

open SimpleGraph

/-- A colouring `c` of the vertices of `G` is proper and `h`-conflict-free: adjacent vertices get
different colours, and every vertex `v` sees at least $\min(h, \deg v)$ colours that appear exactly
once in its neighbourhood. -/
def IsProperConflictFree {V κ : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : ℕ) (c : V → κ) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ v, min h (G.degree v) ≤ {a : κ | ∃! w, G.Adj v w ∧ c w = a}.ncard

/-- Conjecture of Chuet, Dai, Ouyang and Pirot: for every $h \ge 1$, every graph of sufficiently
large maximum degree $\Delta$ has a proper $h$-conflict-free colouring with at most $h\Delta + 1$
colours. The large-degree hypothesis is necessary: for $h = 1$ the bound fails for some graphs with
$\Delta = 2$. -/
@[category research open, AMS 5]
theorem proper_conflict_free_colouring_le (h : ℕ) (hh : 1 ≤ h) :
    ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Δ₀ ≤ G.maxDegree →
      ∃ c : Fin n → Fin (h * G.maxDegree + 1), IsProperConflictFree G h c := by
  sorry

end Arxiv.«2505.04543»
