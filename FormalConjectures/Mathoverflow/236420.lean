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
# Mathoverflow 236420: A conjecture of Blakley and Dixon about odd powers of positive matrices

Let $S$ be a symmetric matrix with nonnegative entries and let $u$ be a unit vector with
nonnegative entries. Blakley and Dixon conjectured that for odd integers $k \geq j \geq 1$,
$$\langle u, S^k u \rangle^j \geq \langle u, S^j u \rangle^k.$$

Blakley and Roy verified the case $j = 1$, which also implies the conjecture whenever $j$
divides $k$. The conjecture holds when $S$ is positive semidefinite, and Blakley and Dixon
verified it when the right-hand side is sufficiently large.

*References:*
- [mathoverflow/236420](https://mathoverflow.net/questions/236420).
- G. R. Blakley and R. D. Dixon, *Hölder type inequalities in cones*, J. Math. Anal. Appl.
  14 (1966).
- G. R. Blakley and P. Roy, *A Hölder type inequality for symmetric matrices with nonnegative
  entries*, Proc. Amer. Math. Soc. 16 (1965), 1244--1245.
-/

@[expose] public section

namespace Mathoverflow236420

open Matrix

/--
Let $S$ be a symmetric matrix with nonnegative entries and let $u$ be a unit vector with
nonnegative entries. For odd integers $k \geq j \geq 1$, is
$\langle u, S^k u \rangle^j \geq \langle u, S^j u \rangle^k$?
-/
@[category research open, question, AMS 15]
theorem mathoverflow_236420 :
    ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), S.IsSymm → (∀ i j, 0 ≤ S i j) →
      ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → u ⬝ᵥ u = 1 →
        ∀ j k : ℕ, Odd j → Odd k → j ≤ k →
          (u ⬝ᵥ ((S ^ k) *ᵥ u)) ^ j ≥ (u ⬝ᵥ ((S ^ j) *ᵥ u)) ^ k := by
  sorry

end Mathoverflow236420
