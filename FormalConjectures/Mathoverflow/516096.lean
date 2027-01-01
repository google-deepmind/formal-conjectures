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
# Mathoverflow 516096: A recurrence for permutations avoiding a barred pattern

Let $a(n)$ be the number of permutations of $\{1,\ldots,n\}$ in which every occurrence of the
pattern $312$ is contained in an occurrence of the pattern $31542$ (OEIS A137550).
Define an integer triangle by $T(1,1)=1$ and, for $n\ge 2$,
$$T(n,1)=T(n-1,n-1),\qquad T(n,2)=2T(n-1,1),$$
$$T(n,k)=T(n,k-1)+2T(n-1,k-1)-T(n-1,k-2)\qquad(3\le k\le n).$$
The source conjectures that $a(n)=T(n,n)$ for every $n\ge 1$.

*References:*
- [mathoverflow/516096](https://mathoverflow.net/questions/516096).
- [OEIS A137550](https://oeis.org/A137550).
- Asked by *user600777*.
-/

@[expose] public section

namespace Mathoverflow516096

/-- The positions given by $s$ are increasing and the values of $\sigma$ there are ordered as
the given pattern. -/
def Occurs {n r : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin r → Fin n)
    (pat : Fin r → ℕ) : Prop :=
  StrictMono s ∧ ∀ i j, σ (s i) < σ (s j) ↔ pat i < pat j

/-- Every occurrence of $312$ in $\sigma$ is contained in an occurrence of $31542$. -/
def Good {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ s : Fin 3 → Fin n, Occurs σ s ![3, 1, 2] →
    ∃ t : Fin 5 → Fin n, Occurs σ t ![3, 1, 5, 4, 2] ∧ ∀ i, ∃ j, s i = t j

/-- The number of permutations of an $n$-element set in which every occurrence of $312$
is contained in an occurrence of $31542$. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // Good σ}

/-- The relations defining the triangle $T(n,k)$ for $1\le k\le n$. They determine every
such entry uniquely by induction on $n$ and then on $k$. -/
def IsTriangle (T : ℕ → ℕ → ℤ) : Prop :=
  T 1 1 = 1 ∧
  (∀ n : ℕ, 2 ≤ n → T n 1 = T (n - 1) (n - 1)) ∧
  (∀ n : ℕ, 2 ≤ n → T n 2 = 2 * T (n - 1) 1) ∧
  (∀ n k : ℕ, 3 ≤ k → k ≤ n →
    T n k = T n (k - 1) + 2 * T (n - 1) (k - 1) - T (n - 1) (k - 2))

/-- For every $n\ge 1$, the number $a(n)$ equals the diagonal entry $T(n,n)$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_516096 :
    ∀ T : ℕ → ℕ → ℤ, IsTriangle T → ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = T n n := by
  sorry

end Mathoverflow516096
