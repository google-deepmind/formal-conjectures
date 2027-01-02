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
# Problem 21.74

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.74.
-/

@[expose] public section

namespace Kourovka.«21.74»

open ClassTransposition

/--
A partition of $\mathbb{Z}$ into residue classes is given by a finite set of pairs $(r, m)$
whose residue classes $r(m)$ are pairwise disjoint and cover $\mathbb{Z}$. It is nontrivial if
it has more than one part, that is, if it is not the partition $\{0(1)\} = \{\mathbb{Z}\}$.

The finiteness is not a restriction: every residue class is clopen in the profinite topology on
$\mathbb{Z}$, and $\mathbb{Z}$ is dense in the compact group of profinite integers, so a cover of
$\mathbb{Z}$ by pairwise disjoint residue classes is finite.
-/
def IsResidueClassPartition (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ q ∈ P, q.1 < q.2) ∧
    (∀ q ∈ P, ∀ q' ∈ P, q ≠ q' →
      Disjoint (residueClass q.1 q.2) (residueClass q'.1 q'.2)) ∧
      ∀ z : ℤ, ∃ q ∈ P, z ∈ residueClass q.1 q.2

/-- A permutation $g$ of $\mathbb{Z}$ permutes a partition if it maps every part onto a part. -/
def PermutesPartition (g : Equiv.Perm ℤ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ q ∈ P, ∃ q' ∈ P, g '' residueClass q.1 q.2 = residueClass q'.1 q'.2

/--
Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
(a) permutes a nontrivial partition of $\mathbb{Z}$ into residue classes?

See the definition of $\mathrm{CT}(\mathbb{Z})$ in 17.57. Elements are given as finite products
of class transpositions, coded by lists of quadruples $(r_1, m_1, r_2, m_2)$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74a :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∃ P : Finset (ℕ × ℕ), IsResidueClassPartition P ∧ 1 < P.card ∧
        PermutesPartition (evalCodes l) P := by
  sorry

/--
(b) Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
has only finite cycles?

An element has only finite cycles if every orbit of $g$ on $\mathbb{Z}$ is finite, that is, if
every integer is periodic under $g$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74b :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∀ z : ℤ, ∃ n : ℕ, 0 < n ∧ (evalCodes l ^ n) z = z := by
  sorry

/--
(c) Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
has no finite cycles?

An element has no finite cycles if no orbit of $g$ on $\mathbb{Z}$ is finite, that is, if no
integer is periodic under $g$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74c :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∀ z : ℤ, ∀ n : ℕ, 0 < n → (evalCodes l ^ n) z ≠ z := by
  sorry

/-- The partition $\{0(1)\}$ of $\mathbb{Z}$ into the single residue class $\mathbb{Z}$ is a
partition into residue classes. -/
@[category test, AMS 20]
theorem isResidueClassPartition_singleton : IsResidueClassPartition {(0, 1)} := by
  refine ⟨by simp, by simp, fun z => ⟨(0, 1), by simp, ⟨z, by simp⟩⟩⟩

end Kourovka.«21.74»
