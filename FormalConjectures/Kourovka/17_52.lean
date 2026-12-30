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
# Conjecture 17.52

by L. S. Kazarin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.52.
- [AM26] M. Asgharzadeh and E. Mahdavi, *Eggert's formula*,
  [arXiv:2612.28571](https://arxiv.org/abs/2612.28571) (2026).
-/

@[expose] public section

namespace Kourovka.«17.52»

/--
(N. Eggert). Let $R$ be a commutative associative finite-dimensional nilpotent algebra over a finite
field $F$ of characteristic $p$. Let $R^{(p)}$ be the subalgebra of all elements of the form $r^{p}$
($r\in R$). Is it true that $\dim R\geqslant p\,\dim R^{(p)}$? An affirmative answer gives a
solution to 11.44 for the case where the factors $A$ and $B$ are abelian.

A nonzero nilpotent algebra has no identity element, so $R$ is given as an ideal $I$ of a
commutative algebra $A$ with $1$, in which every element of $I$ is nilpotent. Every $R$ arises in
this way, from the algebra $A=F\oplus R$ obtained by adjoining an identity element.

The answer is yes. This is Theorem 1.1 of the preprint [AM26], which holds over every field of
characteristic $p$, with $R^{(p)}$ replaced by the linear span of the $p$-th powers. Over a finite
field the $p$-th powers already form a subspace.
-/
@[category research solved, question, AMS 13 16 20]
theorem kourovka_17_52 :
    ∀ (p : ℕ) (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (A : Type) (_ : CommRing A)
      (_ : Algebra F A) (_ : FiniteDimensional F A) (I : Ideal A), (∀ r ∈ I, IsNilpotent r) →
        p * Module.finrank F (Submodule.span F {s : A | ∃ r ∈ I, r ^ p = s}) ≤
          Module.finrank F I := by
  sorry

end Kourovka.«17.52»
