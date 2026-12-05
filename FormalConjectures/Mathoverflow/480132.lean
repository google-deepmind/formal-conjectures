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
# Mathoverflow 480132

In the signature of a single binary operation $*$, order equations and quasi-equations by $p < q$
when $q$ semantically implies $p$ (over all magmas) but $p$ does not imply $q$. Do there exist two
equations $e < e'$ such that no single equation $e''$ satisfies $e < e'' < e'$, yet there exists a
quasi-equation $q$ satisfying $e < q < e'$?

The answer is yes (uniformly in every universe `Type u`), as witnessed by
$e : (x_0 * x_1) * x_2 = x_3 * (x_4 * x_5)$, $e' : x_0 * x_1 = x_2 * x_3$, and
$q : (x_0 * x_1 = x_2 * x_3 \wedge x_0 * x_2 = x_7 * (x_8 * x_9)) \to
x_0 * x_1 = x_4 * (x_5 * x_6)$; moreover, $q$ is not semantically equivalent to any (finite or
infinite) set of equations.

*Reference:* [mathoverflow/480132](https://mathoverflow.net/questions/480132) asked by
[*user107952*](https://mathoverflow.net/users/43439/user107952)
-/

@[expose] public section

namespace Mathoverflow480132

universe u

/-- Algebraic terms in the signature of a single binary operation over `ℕ`-indexed variables. -/
inductive Term
  | var (index : ℕ)
  | op (left right : Term)

/-- Evaluation of a term in a magma `(α, op)` under a variable assignment `assign : ℕ → α`. -/
def Term.eval {α : Type u} (op : α → α → α) (assign : ℕ → α) : Term → α
  | .var i => assign i
  | .op t s => op (t.eval op assign) (s.eval op assign)

/-- A single equation `t = s` in the signature of one binary operation. -/
abbrev Equation := Term × Term

/-- Satisfaction of an equation `e` in `(α, op)` under `assign`. -/
def Equation.holds {α : Type u} (op : α → α → α) (assign : ℕ → α) (e : Equation) : Prop :=
  e.1.eval op assign = e.2.eval op assign

/-- A quasi-equation `(p₁ ∧ ⋯ ∧ pₘ) → c` with finitely many (possibly zero) equation premises. -/
structure QuasiEquation where
  /-- Finite list of antecedent equations. -/
  premises : List Equation
  /-- Single consequent equation. -/
  conclusion : Equation

/-- Validity (universal satisfaction) of a quasi-equation `q` in a magma `(α, op)`. -/
def QuasiEquation.valid (q : QuasiEquation) (α : Type u) (op : α → α → α) : Prop :=
  ∀ assign : ℕ → α, (∀ e ∈ q.premises, e.holds op assign) → q.conclusion.holds op assign

/-- Embedding of a single equation `e` as the zero-premise quasi-equation `⟨[], e⟩`. -/
def asQuasi (e : Equation) : QuasiEquation := ⟨[], e⟩

/-- Semantic implication `p ⊨ q` across all magmas `(α, op)` with carrier `α : Type u`. -/
def implies (p q : QuasiEquation) : Prop :=
  ∀ (α : Type u) (op : α → α → α), p.valid α op → q.valid α op

/-- Strict implication order `p < q`: `q` semantically implies `p`, and `p` does not imply `q`. -/
def strictlyBelow (p q : QuasiEquation) : Prop :=
  implies.{u} q p ∧ ¬ implies.{u} p q

set_option linter.style.formal_proof_palomar false in
/--
In the signature of a single binary operation, there exist equations `e < e'` under semantic
implication (over magmas in `Type u`) with no single equation strictly between them, yet with a
quasi-equation `q` satisfying `e < q < e'`.
-/
@[category research solved, question, AMS 8 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-480132/blob/406eb5381244f59a18461877945f8745a9e627d1/Mathoverflow480132.lean#L752"]
theorem mathoverflow_480132 :
    ∃ e e' : Equation,
      strictlyBelow.{u} (asQuasi e) (asQuasi e') ∧
      (¬ ∃ mid : Equation,
        strictlyBelow.{u} (asQuasi e) (asQuasi mid) ∧
        strictlyBelow.{u} (asQuasi mid) (asQuasi e')) ∧
      ∃ q : QuasiEquation,
        strictlyBelow.{u} (asQuasi e) q ∧ strictlyBelow.{u} q (asQuasi e') := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strengthened form of [mathoverflow/480132](https://mathoverflow.net/questions/480132): there exist
adjacent single equations `e < e'` and an interpolating quasi-equation `e < q < e'` whose model
class in `Type u` is not axiomatized by any (finite or infinite) set of equations.
-/
@[category research solved, AMS 8 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-480132/blob/406eb5381244f59a18461877945f8745a9e627d1/Mathoverflow480132.lean#L780"]
theorem mathoverflow_480132.variants.not_equational :
    ∃ e e' : Equation,
      strictlyBelow.{u} (asQuasi e) (asQuasi e') ∧
      (¬ ∃ mid : Equation,
        strictlyBelow.{u} (asQuasi e) (asQuasi mid) ∧
        strictlyBelow.{u} (asQuasi mid) (asQuasi e')) ∧
      ∃ q : QuasiEquation,
        strictlyBelow.{u} (asQuasi e) q ∧
        strictlyBelow.{u} q (asQuasi e') ∧
        ¬ ∃ T : Equation → Prop,
          ∀ (α : Type u) (op : α → α → α),
            q.valid α op ↔ ∀ d : Equation, T d → (asQuasi d).valid α op := by
  sorry

end Mathoverflow480132
