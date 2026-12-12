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
# Ben Green's Open Problem 8

How many elements must be removed from a subset of $\{1,\dots,N\}$ with few solutions to
$x+y=z$ to obtain a sum-free set?

*References:*
- [Gr26] [Ben Green's Open Problem 8](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.8)
- [Gr05] B. Green, [A Szemerédi-type regularity lemma in abelian groups, with applications](https://arxiv.org/abs/math/0310476).
  Geom. Funct. Anal. 15 (2005), 340–376.
- [KSV09] D. Král', O. Serra and L. Vena,
  [A combinatorial proof of the Removal Lemma for Groups](https://arxiv.org/abs/0804.4847).
  J. Combin. Theory Ser. A 116 (2009), 971–978.
- [Fo11] J. Fox, [A new proof of the graph removal lemma](https://arxiv.org/abs/1006.1300).
  Ann. of Math. 174 (2011), 561–579.
- [Be46] F. A. Behrend,
  [On sets of integers which contain no three terms in arithmetical progression](https://doi.org/10.1073/pnas.32.12.331).
  Proc. Nat. Acad. Sci. U.S.A. 32 (1946), 331–332.
- [Aa16] J. Aaronson, [A connection between matchings and removal in abelian groups](https://arxiv.org/abs/1612.04172)
  (2016), Corollary 1.3.
-/

@[expose] public section

namespace Green8

/-- The number of ordered triples $(x,y,z) \in A^3$ with $x+y=z$, including $x=y$. -/
def schurCount (A : Finset ℕ) : ℕ :=
  ((A.product A).filter (fun p ↦ p.1 + p.2 ∈ A)).card

/-- The minimum number of elements to delete from $A$ to leave a sum-free subset. -/
def minDeletions (A : Finset ℕ) : ℕ :=
  A.card - (A.powerset.filter (fun B ↦ schurCount B = 0)).sup Finset.card

/-- Every subset of $\{1,\dots,N\}$ with at most $\varepsilon N^2$ Schur triples can be made
sum-free by deleting at most $\eta N$ elements. -/
def RemovalBound (ε η : ℝ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (schurCount A : ℝ) ≤ ε * (N : ℝ) ^ 2 → (minDeletions A : ℝ) ≤ η * N

/-- The tower of twos of height $h$, with value $1$ at height zero. -/
def twoTower (h : ℕ) : ℕ := hyperoperation 4 2 h

@[category API, AMS 5 11]
theorem schurCount_eq_zero_iff (A : Finset ℕ) : schurCount A = 0 ↔ IsSumFree (A : Set ℕ) := by
  rw [schurCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, isSumFree_iff]
  constructor
  · intro h x hx y hy
    exact h (Finset.mem_product.mpr ⟨hx, hy⟩ : (x, y) ∈ A.product A)
  · intro h ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    exact h x hx y hy

/-- The unique solution in $\{1,2\}$ is $1+1=2$. -/
@[category test, AMS 5 11]
theorem one_two : schurCount {1, 2} = 1 ∧ minDeletions {1, 2} = 1 := by
  decide

/-- The interval $\{1,2,3,4\}$ has six ordered solutions and needs two deletions. -/
@[category test, AMS 5 11]
theorem one_to_four : schurCount {1, 2, 3, 4} = 6 ∧ minDeletions {1, 2, 3, 4} = 2 := by
  decide

/-- Green asks for a reasonable dependence of the deletion bound on the density of solutions.
One precise version asks whether an inverse power of $\log(1/\varepsilon)$ suffices.
[Aa16, Corollary 1.3] obtains this rate under a bound on additive matchings in cyclic groups. -/
@[category research open, question, AMS 5 11]
theorem green_8 :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ε ∈ Set.Ioc 0 (1 / 2 : ℝ),
      RemovalBound ε (K / (Real.log ε⁻¹) ^ c) := by
  sorry

/-- For every positive deletion tolerance, a sufficiently small density of Schur triples
suffices [Gr05, Corollary 1.6]. -/
@[category research solved, AMS 5 11]
theorem green_8.variants.qualitative :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), RemovalBound ε η := by
  sorry

/-- For deletion tolerance $2^{-k}$, one can take the solution density threshold to be the
reciprocal of a tower of twos of height $O(k+1)$. Apply the group removal bound of [KSV09]
and [Fo11] to $A,A,-A$ in $\mathbb Z/(2N)\mathbb Z$ as in [Gr05, Corollary 1.6]. -/
@[category research solved, AMS 5 11]
theorem green_8.variants.fox_tower :
    ∃ K > (0 : ℕ), ∀ k : ℕ,
      RemovalBound (1 / (twoTower (K * (k + 1)) : ℝ)) (1 / (2 : ℝ) ^ k) := by
  sorry

/-- For arbitrarily large $N$, a subset with at most $N$ solutions can require at least
$N \exp(-C\sqrt{\log N})$ deletions. Behrend's construction rules out a deletion bound that
decays as any positive power of the solution density [Be46], [Gr05, Section 7]. -/
@[category research solved, AMS 5 11]
theorem green_8.variants.behrend_lower :
    ∃ C > (0 : ℝ), ∀ M : ℕ, ∃ N ≥ max M 2, ∃ A ⊆ Finset.Icc 1 N,
      schurCount A ≤ N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (minDeletions A : ℝ) := by
  sorry

end Green8
