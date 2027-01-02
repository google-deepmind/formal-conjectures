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
# OEIS A403393

A402740(n) is the minimum value of (number of 1's) - (number of multiplication signs) 
over all expressions for n built from 1's using + and *.
It satisfies a(1) = 1, and for n > 1:
a(n) = min(a(n-1)+1, 
           min_{d|n, 1<d<n} (a(d) + a(n/d) - 1), 
           min_{1<=k<=n/2} (a(k) + a(n-k))).
A403393(n) is the smallest k such that A402740(k) = n.
Conjecture: For n > 1, A403393(n) is either a prime or twice the previous term.

*References:*
- [OEIS A403393](https://oeis.org/A403393)
- [OEIS A402740](https://oeis.org/A402740)
-/

@[expose] public section

namespace OeisA403393

/--
A402740: the minimum of (number of $1$'s) $-$ (number of multiplication signs) over all
expressions for $n$ built from $1$'s using $+$ and $*$. It satisfies $a(1) = 1$ and, for
$n \geq 2$,
$a(n) = \min\bigl(a(n-1) + 1,\ \min_{d \mid n,\ 1 < d < n} (a(d) + a(n/d) - 1),\
\min_{1 \leq k \leq n/2} (a(k) + a(n-k))\bigr)$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun n ih =>
    if h1 : n ≤ 1 then n else
      let dv := ((Nat.divisors n).filter (fun d => 1 < d ∧ d < n)).attach.image
          (fun d => ih d.1 (by
              have h := (Finset.mem_filter.mp d.2).2
              exact h.2) +
            ih (n / d.1) (Nat.div_lt_self (by omega) (by
              have h := (Finset.mem_filter.mp d.2).2
              omega)) - 1)
      let sm := ((Finset.Icc 1 (n / 2)).attach).image
          (fun k => ih k.1 (by
              have h := Finset.mem_Icc.mp k.2
              omega) +
            ih (n - k.1) (by
              have h := Finset.mem_Icc.mp k.2
              omega))
      (insert (ih (n - 1) (by omega) + 1) (dv ∪ sm)).min'
        ⟨_, Finset.mem_insert_self _ _⟩

/-- A403393$(n)$ is the smallest $k$ such that A402740$(k) = n$. -/
noncomputable def b (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ a k = n}

/--
Conjecture: for every $n > 1$, A403393$(n)$ is either prime or twice A403393$(n-1)$.
-/
@[category research open, AMS 11]
theorem oeis_a403393_conjecture :
    ∀ n : ℕ, 1 < n → Nat.Prime (b n) ∨ b n = 2 * b (n - 1) := by
  sorry

end OeisA403393
