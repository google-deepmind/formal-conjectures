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
# Induced subgraphs with prescribed degree parity

Jiangdong Ai, Qiwen Guo, Gregory Gutin, Yiming Hao and Anders Yeo,
*Large induced subgraphs with prescribed degree parity*.

*References:*
- [arXiv:2509.01428v2, Conjecture 4.1](https://arxiv.org/pdf/2509.01428v2#page=8)
-/

@[expose] public section

namespace Arxiv.«2509.01428»

/--
Conjecture 4.1: in any finite simple graph the worst, over all vertex parity
labellings, of the largest sizes of induced subgraphs respecting the labels is at
least half the maximum size of an induced subgraph with all degrees odd.
Equivalently, for every set $S$ inducing only odd degrees and every labelling,
some set $T$ of size at least $|S|/2$ induces the prescribed degree parities on $T$.
The label true means odd. There is no containment requirement between $S$ and $T$.
-/
@[category research open, AMS 5]
theorem prescribed_parity {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ v ∈ S, Odd (G.neighborSet v ∩ (S : Set V)).ncard) (l : V → Bool) :
    ∃ T : Finset V, S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, (G.neighborSet v ∩ (T : Set V)).ncard % 2 = (l v).toNat := by
  sorry

end Arxiv.«2509.01428»
