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
# Problem 18.102

by A. Turull

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.102.
-/

@[expose] public section

namespace Kourovka.«18.102»

/-- A Carter subgroup is a nilpotent subgroup equal to its own normalizer. -/
def IsCarter {G : Type*} [Group G] (C : Subgroup G) : Prop :=
  Group.IsNilpotent C ∧ Subgroup.normalizer (C : Set G) = C

/--
The group $G$ has a subnormal series of length $n$ with nilpotent factors.
-/
def HasNilpotentSeries (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ S : Fin (n + 1) → Subgroup G,
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
        ∃ _ : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          Group.IsNilpotent ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- The nilpotent length of $G$: the least length of a subnormal series with nilpotent factors. -/
noncomputable def nilpotentLength (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | HasNilpotentSeries G n}

/--
(E. C. Dade). Let $C$ be a Carter subgroup of a finite solvable group $G$, and let $\ell(C)$ be
the number of prime factors of $|C|$ counted with multiplicity. Dade proved that the nilpotent
length of $G$ is bounded by an exponential function of $\ell(C)$. Is there a polynomial function
with this property?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_102 :
    ∃ f : Polynomial ℝ, ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∀ C : Subgroup G, IsCarter C →
        (nilpotentLength G : ℝ) ≤ f.eval ((Nat.card C).primeFactorsList.length : ℝ) := by
  sorry

/--
Is there a linear function bounding the nilpotent length of a finite solvable group in terms of
the number of prime factors, counted with multiplicity, of the order of a Carter subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_102.variants.linear :
    ∃ A B : ℝ, ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∀ C : Subgroup G, IsCarter C →
        (nilpotentLength G : ℝ) ≤ A * ((Nat.card C).primeFactorsList.length : ℝ) + B := by
  sorry

end Kourovka.«18.102»
