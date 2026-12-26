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
# Mathoverflow 519876: Distance between survivors under random leaf removal in trees

Let $T$ be a tree. Repeatedly delete a uniformly random leaf of the remaining tree until one
vertex remains. This is the election process studied by Métivier and Saheb. The conjecture is
that, for two independent survivors, the path uniquely and strictly maximizes the probability
that their distance is at least $k$, for every $1\le k\le n-1$ and $n\ge4$.

*References:*
- [mathoverflow/519876](https://mathoverflow.net/questions/519876).
- Asked by [*Evan Drake*](https://mathoverflow.net/users/606580/evan-drake).
- Y. Métivier and N. Saheb, *Probabilistic analysis of an election algorithm in a tree*,
  CAAP 1994.
-/

@[expose] public section

namespace Mathoverflow519876

open Classical in
/-- The leaves of the subtree induced by the remaining vertices $S$. -/
noncomputable def leaves {n : ℕ} (T : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S.filter fun u => (S.filter fun w => T.Adj u w).card = 1

open Classical in
/-- The probability that $v$ survives when leaves are repeatedly deleted uniformly at random
from the subtree induced by $S$, using $m$ deletion steps. -/
noncomputable def survivalAux {n : ℕ} (T : SimpleGraph (Fin n)) :
    ℕ → Finset (Fin n) → Fin n → ℝ
  | 0, S, v => if v ∈ S then 1 else 0
  | m + 1, S, v =>
      ∑ u ∈ leaves T S, survivalAux T m (S.erase u) v / ((leaves T S).card : ℝ)

/-- The probability $\pi_T(v)$ that $v$ is the last remaining vertex of $T$. -/
noncomputable def survival {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  survivalAux T (n - 1) Finset.univ v

open Classical in
/-- The probability that two independent survivors are at distance at least $k$ in $T$. -/
noncomputable def tail {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n, if k ≤ T.dist x y then survival T x * survival T y else 0

/-- For every $n\ge4$, every tree on $n$ vertices that is not a path, and every
$1\le k\le n-1$, the probability that two independent survivors are at distance at least $k$
is strictly smaller than for the path. -/
@[category research open, AMS 5 60]
theorem mathoverflow_519876 :
    ∀ n : ℕ, 4 ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
      IsEmpty (T ≃g SimpleGraph.pathGraph n) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        tail T k < tail (SimpleGraph.pathGraph n) k := by
  sorry

end Mathoverflow519876
