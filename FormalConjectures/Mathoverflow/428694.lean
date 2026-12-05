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
# Mathoverflow 428694

A semigroup $X$ endowed with a topology is called *polytopological* if for every $n \ge 1$ and
$a_0, a_1, \dots, a_n \in X^1 = X \sqcup \{1\}$, the unary semigroup polynomial
$x \mapsto a_0 x a_1 x \cdots x a_n$ is continuous on $X$. Must the minimal two-sided ideal of every
nonempty compact Hausdorff polytopological semigroup $X$ be closed (equivalently, compact) in $X$?

The answer is no (in every universe `Type u`), witnessed by splitting one accumulation point in the
rectangular profinite semigroup
$\mathbb{N}_\infty \times (\prod_{m=0}^{\infty} \mathbb{Z}/(m + 2)!\,\mathbb{Z}) \times
\mathbb{N}_\infty$; conversely, if the minimal ideal $K$ contains an idempotent $e$ with finite
corner $e X e$ (in particular when every element of $K$ is idempotent), then $K$ is closed in $X$.

*Reference:* [mathoverflow/428694](https://mathoverflow.net/questions/428694) asked by
[*Taras Banakh*](https://mathoverflow.net/users/61536/taras-banakh)
-/

@[expose] public section

namespace Mathoverflow428694

universe u

/-- Left multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptLeft {X : Type*} [Semigroup X] : Option X → X → X
  | none, x => x
  | some a, x => a * x

/-- Right multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptRight {X : Type*} [Semigroup X] : X → Option X → X
  | x, none => x
  | x, some a => x * a

/-- The unary semigroup polynomial `x ↦ a₀ x a₁ x ⋯ x aₙ` on `X` for `a₀, a₁, …, aₙ ∈ X¹`
(`n ≥ 1`). -/
def polyMap {X : Type*} [Semigroup X] (a₀ a₁ : Option X) : List (Option X) → X → X
  | [], x => mulOptRight (mulOptLeft a₀ x) a₁
  | a :: as, x => polyMap (some (mulOptRight (mulOptLeft a₀ x) a₁)) a as x

/-- A semigroup with a topology is polytopological if every unary semigroup polynomial
`x ↦ a₀ x a₁ x ⋯ x aₙ` (`n ≥ 1`, `aᵢ ∈ X¹`) is continuous. -/
def IsPolytopologicalSemigroup (X : Type*) [Semigroup X] [TopologicalSpace X] : Prop :=
  ∀ (a₀ a₁ : Option X) (as : List (Option X)), Continuous (polyMap a₀ a₁ as)

/-- A nonempty two-sided ideal of a semigroup `X`. -/
def IsTwoSidedIdeal {X : Type*} [Semigroup X] (I : Set X) : Prop :=
  I.Nonempty ∧ ∀ x ∈ I, ∀ y : X, x * y ∈ I ∧ y * x ∈ I

/-- `K` is the minimal (least) nonempty two-sided ideal of `X`. -/
def IsMinimalIdeal {X : Type*} [Semigroup X] (K : Set X) : Prop :=
  IsTwoSidedIdeal K ∧ ∀ I : Set X, IsTwoSidedIdeal I → K ⊆ I

set_option linter.style.formal_proof_palomar false in
/--
There exists a nonempty compact Hausdorff polytopological semigroup `X : Type u` whose minimal
two-sided ideal is not closed in `X`, answering
[mathoverflow/428694](https://mathoverflow.net/questions/428694) in the negative.
-/
@[category research solved, question, AMS 20 22 54, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-428694/blob/a5490560b48bf311e0d1306dba82680aac653fcf/Mathoverflow428694.lean#L705"]
theorem mathoverflow_428694 :
    ¬ (∀ (X : Type u) [Semigroup X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [Nonempty X],
        IsPolytopologicalSemigroup X →
        ∀ K : Set X, IsMinimalIdeal K → IsClosed K) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Finite-corner dichotomy for [mathoverflow/428694](https://mathoverflow.net/questions/428694): if
the minimal two-sided ideal `K` of a nonempty compact Hausdorff polytopological semigroup `X`
contains an idempotent `e` with finite corner `{e * x * e | x ∈ X}` (in particular whenever every
element of `K` is idempotent), then `K` is closed in `X`.
-/
@[category research solved, AMS 20 22 54, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-428694/blob/a5490560b48bf311e0d1306dba82680aac653fcf/Mathoverflow428694.lean#L806"]
theorem mathoverflow_428694.variants.finite_corner (X : Type u) [Semigroup X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (hpoly : IsPolytopologicalSemigroup X)
    (K : Set X) (hK : IsMinimalIdeal K) {e : X} (heK : e ∈ K) (he : e * e = e)
    (hfin : (Set.range fun x : X => e * x * e).Finite) :
    IsClosed K := by
  sorry

end Mathoverflow428694
