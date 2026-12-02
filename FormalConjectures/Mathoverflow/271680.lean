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
# Mathoverflow 271680

A topological group $G$ is called *Bohr-compact* if it admits an injective continuous homomorphism
into a compact Hausdorff topological group and every continuous homomorphism from $G$ into a
compact Hausdorff topological group has compact image. Is every complete Bohr-compact Abelian
topological group compact?

The answer is no (in every universe `Type u`): the countable Boolean product group
$G = \prod_{n \ge 0} (\mathbb{Z}/2\mathbb{Z})^{n+1}$, endowed with the translation-invariant
supremum normalized block-Hamming metric
$d(x, y) = \sup_{n \ge 0} |\{i \le n : x_{n, i} \neq y_{n, i}\}| / (n + 1)$, is a complete,
metrizable, non-compact, Bohr-compact Abelian topological group of exponent $2$.

*Reference:* [mathoverflow/271680](https://mathoverflow.net/questions/271680) asked by
[*Taras Banakh*](https://mathoverflow.net/users/61536/taras-banakh)
-/

@[expose] public section

namespace Mathoverflow271680

universe u v

/-- `G` is Bohr-compact: it has an injective continuous homomorphism into a compact Hausdorff
group, and every continuous homomorphism from `G` into a compact Hausdorff group has compact
image. -/
def BohrCompact (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  (∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (h : G →* H),
      Continuous h ∧ Function.Injective h) ∧
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h)

/-- `G` is complete: every Cauchy filter of the group uniformity converges. -/
def IsCompleteGroup (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ nhds (1 : G), ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U) →
    ∃ x : G, F ≤ nhds x

set_option linter.style.formal_proof_palomar false in
/--
Not every complete, Bohr-compact Abelian topological group `G : Type u` is compact, answering
[mathoverflow/271680](https://mathoverflow.net/questions/271680) in the negative in every universe
level `u`.
-/
@[category research solved, question, AMS 22 54, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-271680/blob/b6b188e229230fe592813b04527c2d0f3e767f39/Mathoverflow271680.lean#L1847"]
theorem mathoverflow_271680 :
    ¬ (∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G],
        IsCompleteGroup G → BohrCompact G → CompactSpace G) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In every universe `Type u`, there exists a complete, metrizable, Bohr-compact, non-compact Abelian
topological group of exponent `2` whose continuous homomorphisms into any compact Hausdorff
topological group `K : Type v` (in any universe `v`) have compact range.
-/
@[category research solved, AMS 22 54, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-271680/blob/b6b188e229230fe592813b04527c2d0f3e767f39/Mathoverflow271680.lean#L1858"]
theorem mathoverflow_271680.variants.metrizable_boolean :
    ∃ (G : Type u) (_ : CommGroup G) (_ : MetricSpace G),
      IsTopologicalGroup G ∧ (∀ x : G, x * x = 1) ∧
      IsCompleteGroup G ∧ BohrCompact G ∧ ¬ CompactSpace G ∧
      ∀ (K : Type v) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
        [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h) := by
  sorry

end Mathoverflow271680
