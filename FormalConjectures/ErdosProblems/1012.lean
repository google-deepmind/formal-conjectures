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
# Erdős Problem 1012

*References:*
- [erdosproblems.com/1012](https://www.erdosproblems.com/1012)
- [Or61] Ore, Oystein, *Arc coverings of graphs*. Ann. Mat. Pura Appl. (4) 55
  (1961), 315--321.
- [Er62e] Erdős, Paul, *Remarks on a paper of Pósa*. Magyar Tud. Akad. Mat.
  Kutató Int. Közl. 7 (1962), 227--229.
- [Bo71b] Bondy, J. A., *Large cycles in graphs*. Discrete Math. 1 (1971/72),
  121--132.
- [Wo72] Woodall, D. R., *Sufficient conditions for circuits in graphs*. Proc.
  London Math. Soc. (3) 24 (1972), 739--755.
- [Palomar proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115)
-/

@[expose] public section

namespace Erdos1012

/-- The Erdős–Ore–Bondy–Woodall extremal edge threshold
$\binom{n - k - 1}{2} + \binom{k + 2}{2} + 1$. -/
def edgeThreshold (n k : ℕ) : ℕ :=
  (n - k - 1).choose 2 + (k + 2).choose 2 + 1

/--
Let $k \ge 0$ and let $f(k)$ be minimal such that every graph on $n \ge f(k)$
vertices with at least $\binom{n - k - 1}{2} + \binom{k + 2}{2} + 1$ edges
contains a cycle on $n - k$ vertices. Erdős [Er62e] proved that $f(k)$ exists;
Ore [Or61] proved $f(0) = 1$ and Bondy [Bo71b] proved $f(1) = 1$ (for positive
vertex-count thresholds).

Woodall [Wo72] proved that for every $k \ge 0$ and every $n \ge 2k + 3$, this
edge threshold forces cycles of all lengths $3 \le l \le n - k$, directly
giving $f(k) \le 2k + 3$ under this convention.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115"]
theorem erdos_1012.variants.woodall_pancyclic :
    ∀ (k n : ℕ), 2 * k + 3 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        ∀ l : ℕ, 3 ≤ l → l ≤ n - k → l ∈ G.cycleLengths := by
  sorry

/--
Let $k \ge 0$ and let $f(k)$ be minimal among positive vertex-count thresholds
such that every simple graph on $n \ge f(k)$ vertices with at least
$\binom{n - k - 1}{2} + \binom{k + 2}{2} + 1$ edges contains a cycle on $n - k$
vertices. This theorem establishes $f(k) = 1$ for all $k \ge 0$: the edge
threshold forces an $(n - k)$-cycle for every $n \ge 1$ (vacuously for
$1 \le n \le k + 2$, by $k' = n - k - 3$ symmetry of `edgeThreshold` together
with Woodall [Wo72] for $k + 3 \le n \le 2k + 2$, and directly by Woodall
[Wo72] for $n \ge 2k + 3$).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115"]
theorem erdos_1012 :
    ∀ (k n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        edgeThreshold n k ≤ G.edgeFinset.card →
        n - k ∈ G.cycleLengths := by
  sorry

/-- Ore's theorem [Or61] ($k = 0$): every simple graph on $n \ge 1$ vertices
with at least $\binom{n - 1}{2} + 2$ edges contains a Hamiltonian cycle of
length $n$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115"]
theorem erdos_1012.variants.ore :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (n - 1).choose 2 + 2 ≤ G.edgeFinset.card →
        n ∈ G.cycleLengths := by
  sorry

/-- Bondy's theorem [Bo71b] ($k = 1$): every simple graph on $n \ge 1$ vertices
with at least $\binom{n - 2}{2} + 4$ edges contains a cycle of length
$n - 1$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115"]
theorem erdos_1012.variants.bondy :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (n - 2).choose 2 + 4 ≤ G.edgeFinset.card →
        n - 1 ∈ G.cycleLengths := by
  sorry

/-- Extremal sharpness ($K_{n-k-1}$ and $K_{k+2}$ sharing one cut-vertex): for
every $k \ge 0$ and $n \ge 2k + 3$, there exists a simple graph on $n$ vertices
with $\binom{n - k - 1}{2} + \binom{k + 2}{2}$ edges and no cycle of length
$n - k$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000115"]
theorem erdos_1012.variants.sharpness :
    ∀ (k n : ℕ), 2 * k + 3 ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.edgeFinset.card = (n - k - 1).choose 2 + (k + 2).choose 2 ∧
        n - k ∉ G.cycleLengths := by
  sorry

end Erdos1012
