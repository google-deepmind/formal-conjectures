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
# Problem 19.99

by A. F. Vasil'ev and T. I. Vasil'eva

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.99.
-/

@[expose] public section

namespace Kourovka.«19.99»

/-- Two subgroups $H$ and $K$ of $G$ are conjugate if $K = gHg^{-1}$ for some $g \in G$. -/
def AreConjugate {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

/-- $G$ has at least $n$ conjugacy classes of soluble maximal subgroups of Fitting height at
most $t$ if it has $n$ pairwise non-conjugate soluble maximal subgroups of Fitting height at
most $t$. -/
def HasManySolubleMaximal (t n : ℕ) (G : Type) [Group G] : Prop :=
  ∃ M : Fin n → Subgroup G,
    (∀ i, IsCoatom (M i) ∧ Group.IsSolvable (M i) ∧ fittingHeight (M i) ≤ t) ∧
    ∀ i j, i ≠ j → ¬ AreConjugate (M i) (M j)

/--
Is it true that for any positive integer $t$ there is a positive integer $n(t)$ such that any
finite group with at least $n(t)$ conjugate classes of soluble maximal subgroups of Fitting
height at most $t$ is itself a soluble group of Fitting height at most $t$?

An affirmative answer is claimed in Corollary 1.2 of
[B. G. Di Siena, *Soluble maximal subgroups and the Fitting height of finite groups*,
ProofForum PF:2026.000048](https://www.proofforum.org/abs/PF:2026.000048/v1/COR-1.2).
That manuscript is marked as unreviewed, so the status is kept as open.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_99 :
    ∀ t : ℕ, 0 < t → ∃ n : ℕ, 0 < n ∧
      ∀ (G : Type) [Group G] [Finite G], HasManySolubleMaximal t n G →
        Group.IsSolvable G ∧ fittingHeight G ≤ t := by
  sorry

end Kourovka.«19.99»
