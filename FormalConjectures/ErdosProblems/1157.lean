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
# Erdős Problem 1157

*References:*
- [erdosproblems.com/1157](https://www.erdosproblems.com/1157)
- [BES73] Brown, W. G. and Erdős, P. and S\'os, V. T., Some extremal problems on {$r$}-graphs.
  (1973), 53--63.
-/

@[expose] public section

namespace Erdos1157

open Filter Asymptotics

def erdos_1157.answer : ℕ → ℕ → ℕ → ℕ → ℕ := sorry

/--
Let $s,k,r\geq 2$. Let $\mathcal{F}$ be the family of all $r$-uniform hypergraphs with $k$ vertices
and $s$ edges. Determine
$$\mathrm{ex}_r(n,\mathcal{F}).$$
-/
@[category research open, question value, AMS 5]
theorem erdos_1157 :
    ∀ r k s : ℕ, 2 ≤ r → 2 ≤ k → 2 ≤ s → ∀ n : ℕ,
      Hypergraph.configurationExtremalNumber n r k s = erdos_1157.answer n r k s := by
  sorry

/--
The Brown–Erdős–Sós conjecture. For $r>t\geq 2$ and $s\geq 3$, if
$k\geq (r-t)s+t+1$ then $\mathrm{ex}_r(n,\mathcal{F})=o(n^t)$.
Here $r$ is the uniformity and $t$ is the exponent.
-/
@[category research open, AMS 5]
theorem erdos_1157.variants.brown_erdos_sos (r t k s : ℕ) (ht : 2 ≤ t) (hr : t < r)
    (hs : 3 ≤ s) (hk : (r - t) * s + t + 1 ≤ k) :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n r k s : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ t) := by
  sorry

/--
Brown, Erdős and Sós [BES73] proved that for $k>r\geq 2$ and $s>1$,
$$\mathrm{ex}_r(n,\mathcal{F})\gg_{k,s} n^{(rs-k)/(s-1)}.$$
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000211"]
theorem erdos_1157.lower_bound (r k s : ℕ) (hr : 2 ≤ r) (hk : r < k) (hs : 1 < s) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (((r : ℝ) * s - k) / (s - 1 : ℝ)) ≤
        (Hypergraph.configurationExtremalNumber n r k s : ℝ) := by
  sorry

end Erdos1157
