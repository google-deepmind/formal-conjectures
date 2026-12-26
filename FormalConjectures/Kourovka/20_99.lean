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
# Conjecture 20.99

by Z.-W. Sun

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.99.

- [Zh08] W.-J. Zhu, *On Sun's conjecture concerning disjoint cosets*, Int. J. Mod. Math., 3
  (2008), 197–206, [arXiv:0807.2207](https://arxiv.org/abs/0807.2207).
-/

@[expose] public section

namespace Kourovka.«20.99»

open Pointwise

/--
Conjecture: Let $a_{1}G_{1},\ldots,a_{k}G_{k}$, $k>1$, be finitely many pairwise disjoint left
cosets in a group $G$ with $[G:G_{i}]<\infty$ for all $i=1,\ldots,k$. Then
$\gcd([G:G_{i}],[G:G_{j}])\geqslant k$ for some $1\leqslant i<j\leqslant k$.

The conjecture is known to hold for $k=2,3,4$; the cases $k=3,4$ are proved in [Zh08].
A comment of 2026 in the Notebook mentions an unverified AI manuscript that claims the cases
$k=5,6$.
-/
@[category research open, AMS 20]
theorem kourovka_20_99 :
    ∀ (G : Type) (_ : Group G) (k : ℕ), 1 < k → ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
      (∀ i, (H i).FiniteIndex) →
      (Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
        ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  sorry

end Kourovka.«20.99»
