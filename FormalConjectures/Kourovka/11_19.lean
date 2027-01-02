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
# Problem 11.19

by A. Gaglione, D. Spellman

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.19.
-/

@[expose] public section

namespace Kourovka.«11.19»

/-- Formal fully bracketed commutators in the generators $X$. -/
inductive Commutator (X : Type*) where
  | gen : X → Commutator X
  | bracket : Commutator X → Commutator X → Commutator X

namespace Commutator

/-- The weight of a formal commutator: the number of generator occurrences. -/
def weight {X : Type*} : Commutator X → ℕ
  | .gen _ => 1
  | .bracket u v => weight u + weight v

/-- Evaluation of a formal commutator in the free group, using $[u,v]=u^{-1}v^{-1}uv$. -/
def eval {X : Type*} : Commutator X → FreeGroup X
  | .gen x => FreeGroup.of x
  | .bracket u v => (eval u)⁻¹ * (eval v)⁻¹ * eval u * eval v

/-- Hall's basic commutators with respect to an ordering $o$. The generators are basic.
A commutator $[u,v]$ of basic commutators is basic if $u > v$ and, whenever $u=[u_1,u_2]$,
also $u_2 \le v$. -/
inductive IsBasic {X : Type*} (o : LinearOrder (Commutator X)) : Commutator X → Prop
  | gen (x : X) : IsBasic o (.gen x)
  | bracket (u v : Commutator X) : IsBasic o u → IsBasic o v →
      o.lt v u →
      (∀ u₁ u₂ : Commutator X, u = .bracket u₁ u₂ → o.le u₂ v) →
      IsBasic o (.bracket u v)

/-- An ordering of formal commutators is admissible if commutators of smaller weight precede
commutators of larger weight. -/
def IsAdmissible {X : Type*} (o : LinearOrder (Commutator X)) : Prop :=
  ∀ u v : Commutator X, weight u < weight v → o.lt u v

end Commutator

/--
(C. Sims). Let $F$ be a free group on a fixed set of free generators $X$, and let $n \ge 1$.
Is the $n$th term of the lower central series of $F$ the normal closure of the set of basic
commutators of weight exactly $n$?

The question is asked for every admissible ordering of the basic commutators. Mathlib's lower
central series is indexed from zero, so its term of index $n-1$ is the $n$th term.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_19 :
    ∀ (X : Type) (o : LinearOrder (Commutator X)), Commutator.IsAdmissible o →
      ∀ n : ℕ, 1 ≤ n →
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (n - 1) =
          Subgroup.normalClosure
            {g | ∃ c : Commutator X, Commutator.IsBasic o c ∧ c.weight = n ∧ c.eval = g} := by
  sorry

/-- The basic commutators of weight one are exactly the free generators. -/
@[category test, AMS 20]
theorem basic_weight_one {X : Type*} (o : LinearOrder (Commutator X)) (c : Commutator X)
    (hc : Commutator.IsBasic o c) (hw : c.weight = 1) :
    ∃ x : X, c = .gen x := by
  cases hc with
  | gen x => exact ⟨x, rfl⟩
  | bracket u v hu hv _ _ =>
    have pos : ∀ w : Commutator X, 1 ≤ w.weight := by
      intro w
      induction w with
      | gen x => exact le_rfl
      | bracket a b ha hb =>
        change 1 ≤ a.weight + b.weight
        omega
    have := pos u
    have := pos v
    change u.weight + v.weight = 1 at hw
    omega

end Kourovka.«11.19»
