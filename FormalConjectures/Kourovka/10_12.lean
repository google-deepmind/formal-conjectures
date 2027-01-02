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
# Problem 10.12

by R. I. Grigorchuk

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.12.
-/

@[expose] public section

namespace Kourovka.«10.12»

/-- The product $x_0 x_1 \cdots x_r$ of a nonempty sequence in a semigroup. -/
def wordProduct {S : Type*} [Semigroup S] (x : S) (l : List S) : S :=
  l.foldl (· * ·) x

/-- The set of products of between $1$ and $n$ elements of a generating set $X$ of a semigroup. -/
def semigroupBall {S : Type*} [Semigroup S] (X : Set S) (n : ℕ) : Set S :=
  {s | ∃ (x : S) (l : List S), x ∈ X ∧ l.length + 1 ≤ n ∧ (∀ y ∈ l, y ∈ X) ∧
    wordProduct x l = s}

/-- A counting function has exponential growth if its $n$-th root is bounded below by a constant
greater than $1$ for arbitrarily large $n$, that is, if
$\limsup_{n \to \infty} \gamma(n)^{1/n} > 1$. -/
def IsExponential (γ : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ^ n ≤ (γ n : ℝ)

/-- A semigroup has exponential growth if it has a finite generating set whose growth function
is exponential. -/
def SemigroupExponentialGrowth (S : Type*) [Semigroup S] : Prop :=
  ∃ X : Set S, X.Finite ∧ Subsemigroup.closure X = ⊤ ∧
    IsExponential (fun n => (semigroupBall X n).ncard)

/-- A group has exponential growth if it has a finite generating set whose growth function
is exponential. -/
def GroupExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ X : Set G, X.Finite ∧ Subgroup.closure X = ⊤ ∧
    IsExponential (GromovPolynomialGrowth.GrowthFunction X)

/--
Does there exist a finitely generated cancellative semigroup $S$ of non-exponential growth whose
group of left quotients $G = S^{-1}S$ exists and has exponential growth?

The group of left quotients is expressed by an injective semigroup homomorphism $f : S \to G$
such that every element of $G$ is $f(a)^{-1} f(b)$ for some $a, b \in S$.

The answer is yes. A Lean proof constructs a finitely generated cancellative semigroup of
subexponential growth whose group of left quotients has exponential growth, with every element of
the group a left fraction from the semigroup
([Nilradical, result record for Kourovka 10.12](https://nilradical.ai/results/kourovka-10-12/);
pinned theorem
[K1012.kourovka_10_12](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1)).
The recorded checks report a clean build, a statement comparison, an axiom audit and kernel
checks.
-/
@[category research solved, question, AMS 20]
theorem kourovka_10_12 :
    ∃ (S : Type) (_ : Semigroup S) (_ : IsCancelMul S) (X : Set S),
      X.Finite ∧ X.Nonempty ∧ Subsemigroup.closure X = ⊤ ∧
      ¬ SemigroupExponentialGrowth S ∧
      ∃ (G : Type) (_ : Group G) (f : S →ₙ* G),
        Function.Injective f ∧
        (∀ g : G, ∃ a b : S, g = (f a)⁻¹ * f b) ∧
        GroupExponentialGrowth G := by
  sorry

/-- Every generator lies in the semigroup ball of radius $1$. -/
@[category test, AMS 20]
theorem subset_semigroupBall_one {S : Type*} [Semigroup S] (X : Set S) :
    X ⊆ semigroupBall X 1 := by
  intro x hx
  exact ⟨x, [], hx, by simp, by simp, rfl⟩

end Kourovka.«10.12»
