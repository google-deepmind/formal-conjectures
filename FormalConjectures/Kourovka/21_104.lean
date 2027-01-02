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
# Kourovka Notebook Problem 21.104

by M. Petschick

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.104
(see also Problem 15.12 for the definition of a branch group).

- [FAT20] G. Fernández-Alcober, M. Noce, and G. Tracey, *Engel elements in branch groups*,
  J. Algebra 554 (2020), 54–77.
-/

@[expose] public section

namespace Kourovka.«21.104»

/-- For a group word $w(x_1, \dots, x_{n+1})$ on $n + 1$ letters, the iterated words $e_k$ are
defined recursively by $e_0(x_1, \dots, x_{n+1}) = x_1$ and
$e_{k+1}(x_1, \dots, x_{n+1}) = w(e_k(x_1, \dots, x_{n+1}), x_2, \dots, x_{n+1})$. -/
def iteratedWord {G : Type*} [Group G] {n : ℕ} (w : FreeGroup (Fin (n + 1))) :
    ℕ → (Fin (n + 1) → G) → G
  | 0, x => x 0
  | k + 1, x => FreeGroup.lift (Fin.cons (iteratedWord w k x) (fun i => x i.succ)) w

/-- A group $G$ satisfies the *Engel type iterated identity* $w$ if for all
$x_1, \dots, x_{n+1} \in G$ there exists $m \in \mathbb{N}$ such that
$e_m(x_1, \dots, x_{n+1}) = 1$. -/
def SatisfiesIteratedIdentity (G : Type*) [Group G] {n : ℕ}
    (w : FreeGroup (Fin (n + 1))) : Prop :=
  ∀ x : Fin (n + 1) → G, ∃ m : ℕ, iteratedWord w m x = 1

/--
Conjecture (M. Petschick): For every non-trivial group word $w$, if a finitely generated branch
group $G$ satisfies the Engel type iterated identity $w$, then $G$ is a torsion group.

This is true in the case of the commutator word $w = [x_1, x_2]$ [FAT20].
-/
@[category research open, AMS 20]
theorem kourovka_21_104 :
    ∀ (n : ℕ) (w : FreeGroup (Fin (n + 1))), w ≠ 1 →
      ∀ (G : Type) [Group G],
        Group.FG G → BranchGroup.IsBranchGroup G → SatisfiesIteratedIdentity G w →
          IsMulTorsion G := by
  sorry

end Kourovka.«21.104»
