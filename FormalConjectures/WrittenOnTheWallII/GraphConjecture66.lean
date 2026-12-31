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
# Written on the Wall II - Conjecture 66

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [D. Bhattacharjee, A counterexample to a conjecture of Graffiti.pc on the forest number](https://hexagonmath.org/pdf/2610.00501v1)

The conjecture bounds the forest number $f(G)$ of a connected graph from below by
$2\lceil \mathrm{em}(\overline G)/\deg_{\mathrm{avg}}(G)\rceil$, where $\mathrm{em}$ is the
even mode. Its definition admits two readings: the smallest even degree among the even
degrees of greatest frequency, or the smallest even degree among the degrees of greatest
frequency overall. The ceiling in the statement may also have been meant as a floor.
All four combinations are false.

Bhattacharjee refutes them with chains of $K_4$'s (56 vertices for all four readings).
The counterexample in the linked Palomar proof is smaller: twelve disjoint triangles and a hub joined by
one edge to one vertex of each triangle. It has $37$ vertices and $48$ edges, and its forest
number is $25$ (at most two vertices of each triangle, plus the hub). Its complement has
the even degree $34$ as the unique most frequent degree, and
$34\cdot 37/96$ gives right-hand sides $28$ (ceiling) and $26$ (floor), both above $25$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture66

open SimpleGraph Finset

/-- The number of vertices of `H` of degree `d`. -/
def freq {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : ℕ :=
  #{v | H.degree v = d}

/-- `d` is the even mode of `H` in the first reading: the smallest most frequent
degree among the even degrees that occur. -/
def IsEvenMode {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → Even k → freq H k ≤ freq H d ∧ (freq H k = freq H d → d ≤ k)

/-- `d` is the even mode of `H` in the second reading: the smallest even degree among the
degrees of greatest frequency overall. -/
def IsEvenModeGlobal {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (d : ℕ) : Prop :=
  0 < freq H d ∧ Even d ∧
    ∀ k, 0 < freq H k → freq H k ≤ freq H d ∧ (Even k → freq H k = freq H d → d ≤ k)

/-- The conjectured bound at degree `d`, as a real number:
$d / \deg_{\mathrm{avg}}(G)$ with $\deg_{\mathrm{avg}}(G)=2|E|/|V|$. -/
noncomputable def ratio {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (d : ℕ) : ℝ :=
  (d : ℝ) / ((2 * #G.edgeFinset : ℕ) / (Fintype.card α : ℝ))

/-- Graffiti.pc Conjecture 66 as printed (ceiling, first reading of the even mode) is false. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The ceiling version with the second reading of the even mode is false. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the first reading of the even mode is false. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

/-- The floor version with the second reading of the even mode is false. All four readings
fail simultaneously at one 37-vertex graph. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_floor_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture66
