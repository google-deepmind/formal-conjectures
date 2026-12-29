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
# Mathoverflow 500021

Let $R(s, t)$ be the Ramsey number for $K_s$ and $K_t$, the minimum integer $n$ such that every
(red, blue)-edge-coloring of $K_n$ contains either a red $K_s$ or a blue $K_t$. The question asks
if the sequence of differences $R(a, t) - R(a-1, t)$ is non-decreasing with respect to $a$
for $3 \leq a \leq t-1$.

*References:*
- [mathoverflow/500021](https://mathoverflow.net/questions/500021)
-/

@[expose] public section

namespace Mathoverflow500021

/--
The Ramsey number $R(s, t)$ defined as the least $n$ such that every graph $G$ on $\text{Fin } n$
contains a clique of size $s$ or an independent set of size $t$.
-/
noncomputable def R (s t : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ G : SimpleGraph (Fin n), ¬G.CliqueFree s ∨ ¬Gᶜ.CliqueFree t}

/--
Does it hold that $R(a, t) - R(a-1, t) \leq R(b+1, t) - R(b, t)$ for $3 \leq a \leq b \leq t-1$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_500021 :
    ∀ a b t : ℕ, 3 ≤ a → a ≤ b → b ≤ t - 1 →
      R a t - R (a - 1) t ≤ R (b + 1) t - R b t := by
  sorry

end Mathoverflow500021
