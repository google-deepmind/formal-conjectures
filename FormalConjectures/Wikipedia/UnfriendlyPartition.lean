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
# The unfriendly partition conjecture

A partition of the vertices of a graph is *unfriendly* if every vertex has at least as many
neighbours in other parts as in its own part. Neighbours are counted as cardinals, so vertices of
infinite degree are allowed.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Unfriendly_partition)
- [ShMi90] Shelah, S. and Milner, E. C., *Graphs with no unfriendly partitions*. In: A tribute to
  Paul Erdős, Cambridge Univ. Press (1990), 373-384.
- [AMP90] Aharoni, R., Milner, E. C. and Prikry, K., *Unfriendly partitions of a graph*.
  J. Combin. Theory Ser. B 50 (1990), 1-10.
- [BDGS10] Bruhn, H., Diestel, R., Georgakopoulos, A. and Sprüssel, P., *Every rayless graph has
  an unfriendly partition*. Combinatorica 30 (2010), 521-532.
-/

@[expose] public section

open SimpleGraph Cardinal

namespace UnfriendlyPartition

universe u

/-- The partition of the vertices of `G` given by `c : V → ι` is *unfriendly*: each vertex has
at least as many neighbours in other parts as in its own part, counted as cardinals. -/
def IsUnfriendly {V ι : Type u} (G : SimpleGraph V) (c : V → ι) : Prop :=
  ∀ v, #{w // G.Adj v w ∧ c w = c v} ≤ #{w // G.Adj v w ∧ c w ≠ c v}

/-- A *ray* in `G`: an injective sequence of vertices in which consecutive vertices are
adjacent. -/
def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

/-- Sanity check: in a graph with no edges, every partition is unfriendly. -/
@[category test, AMS 5]
theorem isUnfriendly_bot {V ι : Type u} (c : V → ι) : IsUnfriendly (⊥ : SimpleGraph V) c := by
  intro v
  simp

/--
**The unfriendly partition conjecture.** Every countable graph has an unfriendly partition into
two parts.
-/
@[category research open, AMS 5]
theorem unfriendly_partition_conjecture :
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), ∃ c : V → Bool, IsUnfriendly G c := by
  sorry

/--
Every finite graph has an unfriendly partition into two parts: a maximum cut is unfriendly.
-/
@[category research solved, AMS 5]
theorem unfriendly_partition_conjecture.variants.finite :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), ∃ c : V → Bool, IsUnfriendly G c := by
  sorry

/--
Cowan and Emerson conjectured that every infinite graph has an unfriendly partition into two
parts. Shelah and Milner [ShMi90] disproved this with an uncountable graph.
-/
@[category research solved, AMS 3 5]
theorem unfriendly_partition_conjecture.variants.shelah_milner_counterexample :
    ∃ (V : Type) (G : SimpleGraph V), ∀ c : V → Bool, ¬ IsUnfriendly G c := by
  sorry

/--
Shelah and Milner [ShMi90] showed that every graph has an unfriendly partition into three parts.
-/
@[category research solved, AMS 3 5]
theorem unfriendly_partition_conjecture.variants.three_parts :
    ∀ (V : Type) (G : SimpleGraph V), ∃ c : V → Fin 3, IsUnfriendly G c := by
  sorry

/--
A countable graph with only finitely many vertices of infinite degree has an unfriendly partition
into two parts [AMP90].
-/
@[category research solved, AMS 5]
theorem unfriendly_partition_conjecture.variants.finitely_many_infinite_degree :
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), {v | (G.neighborSet v).Infinite}.Finite →
      ∃ c : V → Bool, IsUnfriendly G c := by
  sorry

/--
A countable graph in which every vertex has infinite degree has an unfriendly partition into two
parts, by a back-and-forth argument.
-/
@[category research solved, AMS 5]
theorem unfriendly_partition_conjecture.variants.all_infinite_degree :
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).Infinite) →
      ∃ c : V → Bool, IsUnfriendly G c := by
  sorry

/--
Every rayless graph has an unfriendly partition into two parts [BDGS10].
-/
@[category research solved, AMS 5]
theorem unfriendly_partition_conjecture.variants.rayless :
    ∀ (V : Type) (G : SimpleGraph V), ¬ HasRay G → ∃ c : V → Bool, IsUnfriendly G c := by
  sorry

end UnfriendlyPartition
