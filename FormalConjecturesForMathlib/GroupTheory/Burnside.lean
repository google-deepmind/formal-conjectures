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

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Free Burnside groups and outer automorphism groups

* `Burnside X n`: the free Burnside group of exponent `n` on the generating set `X`, i.e. the
  free group on `X` modulo all `n`-th powers. The classical `B(m, n)` is `Burnside (Fin m) n`.
* `innerAutomorphisms G`, `OuterAutomorphisms G`: the inner automorphism subgroup and the outer
  automorphism quotient.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- The free Burnside group of exponent $n$ on the generating set $X$: the free group on $X$
modulo all $n$-th powers. -/
abbrev Burnside (X : Type) (n : ℕ) : Type :=
  PresentedGroup (Set.range fun v : FreeGroup X => v ^ n)

/-- The subgroup of inner automorphisms of $G$. -/
def innerAutomorphisms (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj (G := G)).range

/-- The inner automorphisms form a normal subgroup of the automorphism group. -/
instance innerAutomorphisms_normal (G : Type*) [Group G] : (innerAutomorphisms G).Normal := by
  constructor
  rintro a ⟨g, rfl⟩ φ
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.conj_apply, MulAut.mul_apply]

/-- The group of outer automorphisms of $G$, that is, the automorphism group of $G$ modulo its
inner automorphisms. -/
abbrev OuterAutomorphisms (G : Type*) [Group G] : Type _ :=
  MulAut G ⧸ innerAutomorphisms G
