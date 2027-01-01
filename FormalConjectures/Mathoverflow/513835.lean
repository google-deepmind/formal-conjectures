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
# Mathoverflow 513835 and 513823: Matching invariant of finite commutative magmas

For a finite magma $S$, let $r(S)$ be the largest number $m$ for which there exist distinct $a,b\in
S$ and pairs $(x_1,y_1),\ldots,(x_m,y_m)$ with $x_i\ne b$, $y_i\ne a$ and $ax_i=by_i$, where the
$x_i$ are pairwise distinct and the $y_i$ are pairwise distinct. It is conjectured that
$r(S)\ge\lfloor(n-1)/2\rfloor$ for every commutative medial magma of order $n\ge 1$. This would
imply the union-closed sets conjecture. MathOverflow 513823 conjectures the same bound for
every commutative self-distributive magma of order $n\ge 1$.

*References:*
- [mathoverflow/513835](https://mathoverflow.net/questions/513835).
- Asked by [*Fabius Wiesner*](https://mathoverflow.net/users/136218/fabius-wiesner).
- [mathoverflow/513823](https://mathoverflow.net/questions/513823).
-/

@[expose] public section

namespace Mathoverflow513835

/-- $M$ is a set of pairs $(x,y)$ such that $x\ne b$, $y\ne a$ and $ax=by$, in which the first
coordinates are pairwise distinct and the second coordinates are pairwise distinct. -/
def IsMatching {S : Type*} [Mul S] (a b : S) (M : Finset (S × S)) : Prop :=
  (∀ p ∈ M, p.1 ≠ b ∧ p.2 ≠ a ∧ a * p.1 = b * p.2) ∧
    Set.InjOn Prod.fst (M : Set (S × S)) ∧ Set.InjOn Prod.snd (M : Set (S × S))

/-- The largest cardinality of a matching for the pair $(a,b)$. -/
noncomputable def pairInvariant {S : Type*} [Mul S] (a b : S) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (S × S), M.card = m ∧ IsMatching a b M}

/-- The invariant $r(S)$, the supremum of the matching sizes over pairs of distinct elements
$a,b\in S$. It is $0$ if $S$ has fewer than two elements. -/
noncomputable def invariant (S : Type*) [Mul S] : ℕ :=
  sSup {m : ℕ | ∃ a b : S, a ≠ b ∧ pairInvariant a b = m}

/-- [MathOverflow 513835](https://mathoverflow.net/questions/513835):
every finite nonempty commutative medial magma $S$ of order $n$ satisfies
$r(S)\ge\lfloor(n-1)/2\rfloor$. -/
@[category research open, AMS 5 20]
theorem mathoverflow_513835 :
    ∀ (S : Type) [Mul S] [Fintype S], 1 ≤ Fintype.card S →
      (∀ x y : S, x * y = y * x) →
      (∀ x y u v : S, (x * y) * (u * v) = (x * u) * (y * v)) →
      (Fintype.card S - 1) / 2 ≤ invariant S := by
  sorry

/-- [MathOverflow 513823](https://mathoverflow.net/questions/513823):
every finite nonempty commutative self-distributive magma $S$ of order $n$ satisfies
$r(S)\ge\lfloor(n-1)/2\rfloor$. Self-distributivity is written as $(pq)r=(pr)(qr)$, as in the
source; for a commutative operation this is equivalent to left self-distributivity. -/
@[category research open, AMS 5 20]
theorem mathoverflow_513823 :
    ∀ (S : Type) [Mul S] [Fintype S], 1 ≤ Fintype.card S →
      (∀ x y : S, x * y = y * x) →
      (∀ p q r : S, (p * q) * r = (p * r) * (q * r)) →
      (Fintype.card S - 1) / 2 ≤ invariant S := by
  sorry

end Mathoverflow513835
