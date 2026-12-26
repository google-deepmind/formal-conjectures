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
# Mathoverflow 321392: Irreducibility detected by positive prime values

For an integer-valued polynomial $g$, let $P^+(g)$ be the number of integers $m$ for which
$g(m)$ is a positive prime, as in the paper cited by the source. Let $d$ be the greatest fixed
divisor of $f$, that is, the greatest positive integer dividing $f(m)$ for every integer $m$.
The conjecture states that a nonconstant primitive polynomial $f\in\mathbb{Z}[x]$ of degree $n$
is irreducible if and only if $P^+(f/d)>n$ or $P^+(-f/d)>n$.

*References:*
- [mathoverflow/321392](https://mathoverflow.net/questions/321392).
- Y.-G. Chen, G. Kun, G. Pete, I. Z. Ruzsa and Á. Timár, *Prime values of reducible
  polynomials, II*, Acta Arith. 104 (2002), 117–127.
- Asked by [*Lehs*](https://mathoverflow.net/users/57255/lehs).
-/

@[expose] public section

namespace Mathoverflow321392

open Polynomial

/-- The integers $m$ at which $\varepsilon f(m)/d$ is a positive prime, for
$\varepsilon\in\{1,-1\}$. The equation avoids division. -/
def primeArgs (f : ℤ[X]) (d : ℕ) (ε : ℤ) : Set ℤ :=
  {m : ℤ | ∃ p : ℕ, p.Prime ∧ f.eval m = ε * (d : ℤ) * (p : ℤ)}

/-- $d$ is the greatest fixed divisor of the integer values of $f$. -/
def IsGreatestFixedDivisor (f : ℤ[X]) (d : ℕ) : Prop :=
  0 < d ∧ (∀ m : ℤ, (d : ℤ) ∣ f.eval m) ∧
    ∀ e : ℕ, (∀ m : ℤ, (e : ℤ) ∣ f.eval m) → e ∣ d

/-- A primitive polynomial $f\in\mathbb{Z}[x]$ of degree $n>0$ is irreducible if and only if
$f/d$ or $-f/d$ takes positive prime values at more than $n$ integers, where $d$ is the
greatest fixed divisor of $f$. -/
@[category research open, AMS 11 12]
theorem mathoverflow_321392 :
    ∀ f : ℤ[X], 0 < f.natDegree → f.IsPrimitive →
      ∀ d : ℕ, IsGreatestFixedDivisor f d →
        (Irreducible f ↔
          (f.natDegree : ℕ∞) < (primeArgs f d 1).encard ∨
          (f.natDegree : ℕ∞) < (primeArgs f d (-1)).encard) := by
  sorry

end Mathoverflow321392
