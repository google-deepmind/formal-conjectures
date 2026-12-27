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
# Problem 21.7

by A. Ballester-Bolinches

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.7.
-/

@[expose] public section

namespace Kourovka.«21.7»

/--
A *left brace* is an abelian group $(B, +)$ together with a group operation $\circ$ such that
$a \circ (b + c) + a = a \circ b + a \circ c$ for all $a, b, c$.
-/
class LeftBrace (B : Type*) extends AddCommGroup B where
  /-- The multiplicative group operation $\circ$ of the brace. -/
  circ : B → B → B
  circ_assoc : ∀ a b c : B, circ (circ a b) c = circ a (circ b c)
  circ_one : ∃ e : B, ∀ a : B, circ e a = a ∧ circ a e = a
  circ_inv : ∀ a : B, ∃ b : B, ∃ e : B,
    (∀ x : B, circ e x = x ∧ circ x e = x) ∧ circ a b = e ∧ circ b a = e
  mul_add : ∀ a b c : B, circ a (b + c) + a = circ a b + circ a c

/--
A finite group $G$ is an *IYB-group* if it is isomorphic to the multiplicative group of a finite
left brace.
-/
def IsIYBGroup (G : Type*) [Group G] : Prop :=
  ∃ (B : Type) (_ : LeftBrace B), Finite B ∧
    ∃ e : G ≃ B, ∀ x y : G, e (x * y) = LeftBrace.circ (e x) (e y)

/--
(Well-known problem). A finite group $G$ is called an IYB-group if it is isomorphic to the
permutation group of a finite involutive non-degenerate set-theoretic solution of the Yang–Baxter
equation, or equivalently, $G$ is isomorphic to the multiplicative group of a finite left brace.
Assume that the Sylow subgroups of a finite soluble group $G$ are IYB-groups. Is $G$ an
IYB-group?

The answer is negative: [Gong's counterexample](https://arxiv.org/abs/2611.13792) gives a finite
supersoluble group whose Sylow subgroups are IYB-groups but which is not an IYB-group, and [A note
on IYB groups](https://arxiv.org/abs/2612.11565) gives a counterexample of order $384$. The
statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_7 :
    ¬ (∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
        (∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), IsIYBGroup P) → IsIYBGroup G) := by
  sorry

/-- Every group isomorphic to an IYB-group is an IYB-group. -/
@[category test, AMS 20]
theorem isIYBGroup_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsIYBGroup H) : IsIYBGroup G := by
  obtain ⟨B, _, hB, f, hf⟩ := h
  exact ⟨B, ‹_›, hB, e.toEquiv.trans f, fun x y => by simpa using hf (e x) (e y)⟩

end Kourovka.«21.7»
