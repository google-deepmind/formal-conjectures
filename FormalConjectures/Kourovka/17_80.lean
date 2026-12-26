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
# Problem 17.80

by O. Macedońska

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.80.
-/

@[expose] public section

namespace Kourovka.«17.80»

/--
The left-normed commutator $[u,{}_{n}v] = [u,v,\ldots,v]$ with $n$ copies of $v$, where
$[u,{}_{0}v] = u$ and $[u,v] = u^{-1}v^{-1}uv$, as in the Notebook.
-/
def engelComm {G : Type*} [Group G] (u v : G) : ℕ → G
  | 0 => u
  | n + 1 => (engelComm u v n)⁻¹ * v⁻¹ * engelComm u v n * v

/-- The first free generator $x$. -/
def x : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The second free generator $y$. -/
def y : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The group $M_n = \langle x, y \mid x = [x,{}_{n}y],\ y = [y,{}_{n}x] \rangle$. -/
abbrev M (n : ℕ) : Type :=
  PresentedGroup ({x * (engelComm x y n)⁻¹, y * (engelComm y x n)⁻¹} :
    Set (FreeGroup (Fin 2)))

/--
Is the group $M_n = \langle x, y \mid x = [x,{}_{n}y],\ y = [y,{}_{n}x] \rangle$ infinite for
every $n > 2$?

For $n = 1$ and $n = 2$ the group is trivial; see Problem 11.18 of the Notebook.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_80 :
    ∀ n : ℕ, 2 < n → Infinite (M n) := by
  sorry

/-- Iterated commutators starting with the identity element are trivial. -/
@[category test, AMS 20]
theorem engelComm_one {G : Type*} [Group G] (v : G) (n : ℕ) :
    engelComm (1 : G) v n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelComm, ih]

end Kourovka.«17.80»
