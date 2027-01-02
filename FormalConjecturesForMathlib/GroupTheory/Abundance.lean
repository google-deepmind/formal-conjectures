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

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Conj

@[expose] public section

/-!
# Abundance of finite $p$-groups

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 14.89 and 14.91.
-/

/-- A finite $p$-group $P$ of order $p^m$, with $m = 2n + e$ and $e \in \{0, 1\}$, has
*abundance* $a$ if its number of conjugacy classes is
$n(p^2 - 1) + p^e + a(p^2 - 1)(p - 1)$. This is the definition given in Problem 14.89. -/
def HasAbundance (p : ℕ) (P : Type*) [Group P] (a : ℕ) : Prop :=
  ∃ n e : ℕ, e ≤ 1 ∧ Nat.card P = p ^ (2 * n + e) ∧
    Nat.card (ConjClasses P) = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1)
