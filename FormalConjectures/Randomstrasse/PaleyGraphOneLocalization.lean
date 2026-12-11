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
# 1-localization of the Paley graph

Problem 26 of Randomstrasse 101.

The upstream `SimpleGraph.lovaszThetaFunction` uses the equivalent maximum-eigenvalue
minimization formulation of the Lovász theta function. It has the convention
$\omega(G) \le \vartheta(\overline{G})$.
The conjecture would recover the leading asymptotic constant of the Hanson–Petridis bound.

*References:*
- [Randomstrasse 101, Problems 25–29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/).
- [Randomstrasse101: Open Problems of 2025](https://arxiv.org/abs/2603.29571).
- [D. Kunisky, *Spectral pseudorandomness and the road to improved clique number bounds for
  Paley graphs*](https://arxiv.org/abs/2303.16475).
-/

@[expose] public section

namespace PaleyGraph

open scoped Classical in
/-- $\vartheta(\overline{G_{p,1}})$: the Lovász theta function of the complement of the
$1$-localization of the Paley graph, the subgraph induced on the neighbours of $0$. -/
noncomputable def oneLocalizationTheta (p : ℕ) [NeZero p] : ℝ :=
  SimpleGraph.lovaszThetaFunction ((paleyGraph p).induce {v | (paleyGraph p).Adj 0 v})ᶜ

/--
**$1$-localization of the Paley graph** (Randomstrasse 101, Conjecture 26)

For primes $p \equiv 1 \pmod 4$, $\vartheta(\overline{G_{p,1}}) \sim \sqrt{p/2}$ as
$p \to \infty$.
-/
@[category research open, AMS 5 11 90]
theorem paley_one_localization_theta :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → p₀ ≤ p →
      |oneLocalizationTheta p / Real.sqrt (p / 2) - 1| ≤ ε := by
  sorry

end PaleyGraph
