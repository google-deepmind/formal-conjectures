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
# Stratifiable spaces and the $M_1$ problem

*References:*
- G. Gruenhage, [Are stratifiable spaces $M_1$?](https://doi.org/10.1016/B978-044452208-5/50015-6),
  in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, Chapter 15, pp. 143–150.
- K. Tamano, [A base, a quasi-base, and a monotone normality operator for $C_k(P)$](
  https://topology.nipissingu.ca/tp/reprints/v32/tp32023.pdf), Topology Proc. 32 (2008),
  277–290, Theorem 1.
- E. Reznichenko, [Stratifiability of $C_k(X)$ for a class of separable metrizable $X$](
  https://doi.org/10.1016/j.topol.2007.04.030), Topology Appl. 155 (2008), 2060–2062.

We use the book's marginal numbers. The function spaces have the compact-open topology.
-/

@[expose] public section

namespace OpenProblemsInTopologyII.Chapter15

open Topology TopologicalSpace Set

/-- Borges's stratification by open sets, monotone in the closed set and decreasing in $n$. -/
def Stratifiable (X : Type) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∃ U : Set X → ℕ → Set X,
    (∀ H, IsClosed H → (∀ n, IsOpen (U H n)) ∧ Antitone (U H) ∧
      H = (⋂ n, U H n) ∧ H = (⋂ n, closure (U H n))) ∧
    ∀ H K, IsClosed H → IsClosed K → H ⊆ K → ∀ n, U H n ⊆ U K n

/-- A basis split into countably many closure-preserving families, all of whose
members satisfy the extra condition $P$. -/
def HasCPBasis (X : Type) [TopologicalSpace X] (P : Set X → Prop) : Prop :=
  ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
    (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
    ∀ n, ∀ U ∈ B n, P U

/-- A regular space with a $\sigma$-closure-preserving basis. -/
def IsM1 (X : Type) [TopologicalSpace X] : Prop :=
  T3Space X ∧ HasCPBasis X (fun _ ↦ True)

/-- An $M_0$-space has a $\sigma$-closure-preserving basis of clopen sets. -/
def IsM0 (X : Type) [TopologicalSpace X] : Prop :=
  T3Space X ∧ HasCPBasis X IsClopen

/-- Problem 353 (Ceder). Is every stratifiable space an $M_1$-space? -/
@[category research open, question, AMS 54]
theorem problem_353 :
    ∀ (X : Type) (_ : TopologicalSpace X), Stratifiable X → IsM1 X := by
  sorry

/-- Nagami's $\mu$-spaces embed in countable products of paracompact Hausdorff spaces
that are countable unions of closed metrizable subspaces. -/
def IsMuSpace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (Y : ℕ → Type) (_ : ∀ n, TopologicalSpace (Y n)),
    (∀ n, T2Space (Y n) ∧ ParacompactSpace (Y n) ∧
      ∃ F : ℕ → Set (Y n), (⋃ k, F k) = univ ∧ ∀ k, IsClosed (F k) ∧ MetrizableSpace (F k)) ∧
    ∃ f : X → ∀ n, Y n, IsEmbedding f

/-- Problem 354. Is every stratifiable space a $\mu$-space? -/
@[category research open, question, AMS 54]
theorem problem_354 :
    ∀ (X : Type) (_ : TopologicalSpace X), Stratifiable X → IsMuSpace X := by
  sorry

/-- Problem 355. Does a perfect surjection preserve the class of $\mu$-spaces? -/
@[category research open, question, AMS 54]
theorem problem_355 :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y), T2Space Y →
      IsMuSpace X → ∀ f : X → Y, IsProperMap f → f.Surjective → IsMuSpace Y := by
  sorry

/-- Problem 356 (4.1). Is every strongly zero-dimensional $M_1$-space an $M_0$-space?
For normal spaces strong zero-dimensionality is covering dimension at most zero. -/
@[category research open, question, AMS 54]
theorem problem_356 :
    ∀ (X : Type) (_ : TopologicalSpace X), HasLebesgueCoveringDimensionLE X 0 →
      IsM1 X → IsM0 X := by
  sorry

/-- Problem 356 (4.1), second question. What if the space is a perfect image
of an $M_0$-space? -/
@[category research open, question, AMS 54]
theorem problem_356_perfect :
    ∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y), T2Space X →
      HasLebesgueCoveringDimensionLE X 0 → IsM0 Y →
      ∀ f : Y → X, IsProperMap f → f.Surjective → IsM0 X := by
  sorry

/-- Problem 357 (4.2). Is every $M_1$-space a perfect image of a strongly
zero-dimensional $M_1$-space? -/
@[category research open, question, AMS 54]
theorem problem_357 :
    ∀ (X : Type) (_ : TopologicalSpace X), IsM1 X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), IsM1 Y ∧ HasLebesgueCoveringDimensionLE Y 0 ∧
        ∃ f : Y → X, IsProperMap f ∧ f.Surjective := by
  sorry

/-- Problem 357 (4.2), closed map variant. Can one use a closed continuous
surjection from a strongly zero-dimensional $M_1$-space? -/
@[category research open, question, AMS 54]
theorem problem_357_closed :
    ∀ (X : Type) (_ : TopologicalSpace X), IsM1 X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), IsM1 Y ∧ HasLebesgueCoveringDimensionLE Y 0 ∧
        ∃ f : Y → X, Continuous f ∧ IsClosedMap f ∧ f.Surjective := by
  sorry

/-- $\operatorname{Ind} X < n$ for the large inductive dimension. The shift by one
keeps the empty space at dimension $-1$ in the recursion. -/
def indLT : ℕ → (X : Type) → [TopologicalSpace X] → Prop
  | 0, X, _ => IsEmpty X
  | n + 1, X, _ => ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U ∧ indLT n (frontier V)

/-- Problem 358 (4.3). In an $M_1$-space, is $\operatorname{Ind} X \le n$ equivalent
to having a $\sigma$-closure-preserving basis with boundaries of large inductive
dimension at most $n-1$? -/
@[category research open, question, AMS 54]
theorem problem_358 :
    ∀ (X : Type) (_ : TopologicalSpace X), IsM1 X → ∀ n : ℕ,
      (indLT (n + 1) X ↔ HasCPBasis X (fun U ↦ indLT n (frontier U))) := by
  sorry

/-- Problem 359 (4.4). Do covering dimension and large inductive dimension agree
on stratifiable spaces? Equality is tested at all finite upper bounds. -/
@[category research open, question, AMS 54]
theorem problem_359 :
    ∀ (X : Type) (_ : TopologicalSpace X), Stratifiable X → ∀ n : ℕ,
      (HasLebesgueCoveringDimensionLE X n ↔ indLT (n + 1) X) := by
  sorry

/-- Problem 359 (4.4), separable case. Do the two dimensions agree for separable
stratifiable spaces? -/
@[category research open, question, AMS 54]
theorem problem_359_separable :
    ∀ (X : Type) (_ : TopologicalSpace X), SeparableSpace X → Stratifiable X → ∀ n : ℕ,
      (HasLebesgueCoveringDimensionLE X n ↔ indLT (n + 1) X) := by
  sorry

/-- Problem 360. Is the space of continuous real-valued functions on the irrationals
with the compact-open topology an $M_1$-space? Tamano proved this for every Polish domain. -/
@[category research solved, question, AMS 46 54]
theorem problem_360 : IsM1 C({x : ℝ // Irrational x}, ℝ) := by
  sorry

/-- Problem 361. Does $C_k(X)$ have weak approximation by points for every Polish $X$?
For every nonclosed set $A$, some subset of $A$ must have exactly one closure point
outside $A$. -/
@[category research open, question, AMS 46 54]
theorem problem_361 :
    ∀ (X : Type) (_ : TopologicalSpace X), PolishSpace X →
      ∀ A : Set C(X, ℝ), ¬ IsClosed A → ∃ B ⊆ A, ∃ f, closure B \ A = {f} := by
  sorry

/-- Problem 362. Must a separable metrizable space $X$ be Polish if $C_k(X)$
is stratifiable? Reznichenko proved this in 2008. -/
@[category research solved, question, AMS 46 54]
theorem problem_362 :
    ∀ (X : Type) (_ : TopologicalSpace X), SeparableSpace X → MetrizableSpace X →
      Stratifiable C(X, ℝ) → PolishSpace X := by
  sorry

end OpenProblemsInTopologyII.Chapter15
