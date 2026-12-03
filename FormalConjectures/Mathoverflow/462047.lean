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
# Mathoverflow 462047

If a connected, simply connected finite-dimensional real Lie group $G$ is the derived (commutator)
subgroup $[H, H]$ of some (possibly disconnected) real Lie group $H$, must $G$ also be the derived
subgroup $[K, K]$ of some connected real Lie group $K$?

The answer is no: a $9$-dimensional connected, simply connected nilpotent real Lie group $G$ of
class $7$ with a $\mathbb{Z}/2\mathbb{Z}$-graded characteristically nilpotent Lie algebra (inspired
by Dyer 1970) equals the clopen index-$2$ derived subgroup of the $2$-component Lie group
$H = G \rtimes (\mathbb{Z}/2\mathbb{Z})$, yet admits no connected Lie integral (not even as an
immersed subgroup, and not even continuously inside any connected locally compact Hausdorff group).
This also answers Problem 10.20 of Araújo, Cameron, Casolo, and Matucci (2019) in the negative.

*References:*
- [mathoverflow/462047](https://mathoverflow.net/questions/462047) asked by
  [*David Towers*](https://mathoverflow.net/users/72934/david-towers)
- [ACCM19] J. Araújo, P. J. Cameron, C. Casolo, and F. Matucci, *Integrals of groups*,
  Bull. Math. Sci. 9 (2019), no. 3, 1950008, Problem 10.20.
-/

@[expose] public section

namespace Mathoverflow462047

open scoped ContDiff Manifold

/-- Standard `d`-dimensional real Euclidean space `ℝ^d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Trivial boundaryless smooth model with corners on `ℝ^d`. -/
noncomputable abbrev model (d : ℕ) := 𝓘(ℝ, Euclidean d)

/-- A finite-dimensional real Lie group `G` admits a Lie integral (connected when
`connected = true`) if there exist a Hausdorff, second-countable real Lie group `H` (connected when
`connected = true`) and a smooth injective group homomorphism `f : G →* H` with
`f.range = commutator H` (allowing the derived subgroup to be an immersed Lie subgroup). -/
def AdmitsIntegral {d : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (Euclidean d) G] (connected : Bool) : Prop :=
  ∃ (e : ℕ) (H : Type) (_ : Group H) (_ : TopologicalSpace H)
    (_ : ChartedSpace (Euclidean e) H),
    T2Space H ∧ SecondCountableTopology H ∧
    LieGroup (model e) ∞ H ∧
    (connected = true → ConnectedSpace H) ∧
    ∃ f : G →* H, Function.Injective f ∧ f.range = commutator H ∧
      ContMDiff (model d) (model e) ∞ f

set_option linter.style.formal_proof_palomar false in
/--
A connected, simply connected finite-dimensional real Lie group admitting a (disconnected) Lie
integral need not admit any connected Lie integral, answering
[mathoverflow/462047](https://mathoverflow.net/questions/462047) in the negative.
-/
@[category research solved, question, AMS 17 20 22, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-462047/blob/2cd9e7d5aa35c8d926490bd96e40a0d68cb35e10/Mathoverflow462047.lean#L1528"]
theorem mathoverflow_462047 :
    ¬ (∀ (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace (Euclidean d) G]
      [T2Space G] [SecondCountableTopology G]
      [LieGroup (model d) ∞ G],
      SimplyConnectedSpace G →
      AdmitsIntegral (d := d) G false → AdmitsIntegral (d := d) G true) := by
  sorry

end Mathoverflow462047
