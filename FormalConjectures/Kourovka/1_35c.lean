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
# Conjecture 1.35(c)

by A. I. Mal'cev and L. Fuchs

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v46)
- [BGKM09] V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev, *Unsolved problems in
  ordered and orderable groups*, [arXiv:0906.2621](https://arxiv.org/abs/0906.2621) (2009).
- [Ba25] V. Bagayoko, *Ordered groups of formal series, and a conjugacy problem*,
  [arXiv:2509.09186](https://arxiv.org/abs/2509.09186) (2025).
- [Lu26] M. Lupini, *Thompson's group F′ is an O\*-group*,
  [doi:10.5281/zenodo.23419996](https://doi.org/10.5281/zenodo.23419996) (2026).
-/

@[expose] public section

namespace Kourovka.«1.35c»

/-- A relation on a group is bi-invariant if it is preserved by both left and
right multiplication. -/
def IsBiInvariant (G : Type*) [Group G] (r : G → G → Prop) : Prop :=
  (∀ g a b, r a b → r (g * a) (g * b)) ∧
  (∀ g a b, r a b → r (a * g) (b * g))

/--
`ProOrderable G` means every bi-invariant partial order extends to a
bi-invariant linear order.
-/
def ProOrderable (G : Type*) [Group G] : Prop :=
  ∀ r : G → G → Prop,
    IsPartialOrder G r →
    IsBiInvariant G r →
    ∃ s : G → G → Prop,
      IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y

/--
Do there exist simple pro-orderable groups?

Yes. [Ba25, Corollary 4.22 and Remark 4.23] constructs a linearly ordered group in which any two
positive elements are conjugate. Such a group is simple and pro-orderable. [BGKM09, comment on
Problem 3.31] notes that it would answer the question. [Lu26] proves that the commutator subgroup
of Thompson's group $F$ is simple and pro-orderable. The linked Lean proof uses a third group: the
commutator subgroup of the group of compactly supported piecewise linear homeomorphisms of
$\mathbb{R}$ with finitely many breakpoints and all slopes in $2^{\mathbb{Z}}$.
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000108"]
theorem kourovka_1_35c :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ProOrderable G := by
  sorry

end Kourovka.«1.35c»
