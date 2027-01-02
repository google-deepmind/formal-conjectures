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
# Problem 18.24

by M. Burger, D. Calegari

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.24.
-/

@[expose] public section

namespace Kourovka.«18.24»

/--
The real number $D$ is the defect of $f : G \to \mathbb{R}$ if it is the least nonnegative number
such that $|f(gh) - f(g) - f(h)| \leqslant D$ for all $g, h \in G$.
-/
def HasDefect {G : Type*} [Group G] (f : G → ℝ) (D : ℝ) : Prop :=
  IsLeast {C : ℝ | 0 ≤ C ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ C} D

/-- A function $f : G \to \mathbb{R}$ is homogeneous if $f(g^n) = n f(g)$ for all $g \in G$ and
$n \in \mathbb{Z}$. -/
def IsHomogeneous {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  ∀ (g : G) (n : ℤ), f (g ^ n) = (n : ℝ) * f g

/--
Let $\varphi$ be a homogeneous quasimorphism of a free group $F$. Every quasimorphism $\psi$ of
$F$ at bounded distance from $\varphi$ satisfies $D(\psi) \geqslant D(\varphi)/2$.
Is there such a quasimorphism $\psi$, not necessarily homogeneous, with
$D(\psi) = D(\varphi)/2$?

The free group may have arbitrary rank.

This was answered affirmatively by Theorem A of Danny Calegari's [*The Half-Defect
Theorem*](https://hexagonmath.org/pdf/2612.06772v1#page=3), which gives a quasimorphism at bounded
distance with defect exactly half the original defect for every group, including the free groups in
this statement.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_24 :
    ∀ (X : Type) (φ : FreeGroup X → ℝ) (D : ℝ), HasDefect φ D → IsHomogeneous φ →
      ∃ ψ : FreeGroup X → ℝ,
        (∃ C : ℝ, ∀ g : FreeGroup X, |φ g - ψ g| < C) ∧ HasDefect ψ (D / 2) := by
  sorry

/-- The zero function has defect zero. -/
@[category test, AMS 20]
theorem hasDefect_zero (G : Type*) [Group G] : HasDefect (fun _ : G => (0 : ℝ)) 0 := by
  constructor
  · simp
  · intro C hC
    exact hC.1

end Kourovka.«18.24»
