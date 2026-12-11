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
# The clique number of the Paley graph

Problem 25 of Randomstrasse 101.

*References:*
- [Randomstrasse 101, Problems 25–29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/).
- [Randomstrasse101: Open Problems of 2025](https://arxiv.org/abs/2603.29571).
-/

@[expose] public section

namespace PaleyGraph

/--
**Paley graph clique number conjecture** (Randomstrasse 101, Conjecture 25)

For primes $p \equiv 1 \pmod 4$, the clique number of the Paley graph satisfies
$\omega(G_p) = O(\operatorname{polylog}(p))$: there are constants $C$ and $k$ with
$\omega(G_p) \le C (\log p)^k$ for every such prime.
-/
@[category research open, AMS 5 11]
theorem paley_clique_number :
    ∃ (C : ℝ) (k : ℕ), ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
      ((paleyGraph p).cliqueNum : ℝ) ≤ C * Real.log p ^ k := by
  sorry

end PaleyGraph
