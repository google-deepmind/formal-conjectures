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
# Problem 3.16

by M. I. Kargapolov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 3.16.
-/

@[expose] public section

namespace Kourovka.«3.16»

/-- The set of relations defining a group with the single relation $r = 1$ in the variety of
soluble groups of derived length at most $n$, on $k$ generators. -/
def relators (n k : ℕ) (r : FreeGroup (Fin k)) : Set (FreeGroup (Fin k)) :=
  (Subgroup.derivedSeries (FreeGroup (Fin k)) n : Set (FreeGroup (Fin k))) ∪ {r}

/-- The one-relator soluble group defined by $r$ has decidable word problem if there is an
algorithm deciding whether a signed word represents the identity. -/
def HasDecidableWordProblem (n k : ℕ) (r : FreeGroup (Fin k)) : Prop :=
  ComputablePred fun w : List (Fin k × Bool) =>
    PresentedGroup.mk (relators n k r) (FreeGroup.mk w) = 1

/--
Does every finitely generated group admitting a single defining relation in the variety of
soluble groups of derived length at most $n$, where $n \ge 3$, have decidable word problem?

The original problem asks for the word problem for such groups. Here each individual group is
considered; the uniform version is stated separately below.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_3_16 :
    ∀ n k : ℕ, 3 ≤ n → ∀ r : FreeGroup (Fin k), HasDecidableWordProblem n k r := by
  sorry

/-- Evaluate a signed word on generators indexed by natural numbers in the group on $k$
generators, sending the index $i$ to $i \bmod k$ when $k > 0$. -/
def decodeWord (k : ℕ) (w : List (ℕ × Bool)) : FreeGroup (Fin k) :=
  if h : 0 < k then
    FreeGroup.mk (w.map fun p => (⟨p.1 % k, Nat.mod_lt _ h⟩, p.2))
  else 1

/--
Is there a single algorithm which, given $n \ge 3$, a finite number $k$ of generators, a defining
relation $r$, and a word $w$, decides whether $w = 1$ in the group defined by $r = 1$ in the
variety of soluble groups of derived length at most $n$?

Inputs with $n < 3$ are regarded as accepted, so that the predicate only constrains the cases
$n \ge 3$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_3_16.variants.uniform :
    ComputablePred fun p : ℕ × ℕ × List (ℕ × Bool) × List (ℕ × Bool) =>
      3 ≤ p.1 →
        PresentedGroup.mk (relators p.1 p.2.1 (decodeWord p.2.1 p.2.2.1))
          (decodeWord p.2.1 p.2.2.2) = 1 := by
  sorry

/-- The defining relation holds in the one-relator soluble group. -/
@[category test, AMS 20]
theorem relation_eq_one (n k : ℕ) (r : FreeGroup (Fin k)) :
    PresentedGroup.mk (relators n k r) r = 1 :=
  PresentedGroup.one_of_mem (Set.mem_union_right _ (Set.mem_singleton r))

end Kourovka.«3.16»
