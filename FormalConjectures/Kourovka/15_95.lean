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
# Conjecture 15.95

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.95.

- [MP96] A. Mann and C. E. Praeger, *Transitive permutation groups of minimal movement*,
  J. Algebra, 181 (1996), 903–911.
- [HKKP99] A. Hassani, M. Khayaty, E. I. Khukhro and C. E. Praeger, *Transitive permutation
  groups with bounded movement having maximal degree*, J. Algebra, 214, no. 1 (1999), 317–337.
-/

@[expose] public section

namespace Kourovka.«15.95»

/--
(A. Mann, Ch. Praeger). Suppose that all fixed-point-free elements of a transitive permutation
group $G$ have prime order $p$. If $G$ is a finite $p$-group, must $G$ have exponent $p$?

A permutation group on a set $\Omega$ is a subgroup of the symmetric group of $\Omega$. The set
$\Omega$ has at least two points. The trivial group acting on one point has no fixed-point-free
elements and its exponent is $1$, so the problem does not include this case.

This is true for $p=2,\,3$ [MP96]; it is also known that the exponent of $G$ is bounded in terms
of $p$ [HKKP99].
-/
@[category research open, question, AMS 20]
theorem kourovka_15_95 :
    ∀ (Ω : Type) (_ : Nontrivial Ω) (G : Subgroup (Equiv.Perm Ω)) (p : ℕ), p.Prime →
      Finite G → IsPGroup p G → MulAction.IsPretransitive G Ω →
      (∀ g : G, (∀ ω : Ω, g • ω ≠ ω) → orderOf g = p) →
      Monoid.exponent G = p := by
  sorry

end Kourovka.«15.95»
