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
# Mathoverflow 498708: Polynomials over $\mathbb{F}_p$ avoiding sets of size $d$

Let $p$ be a prime and $0 \leq d < p$. Is it true that for any sets
$A_1, \dots, A_p \subseteq \mathbb{F}_p$ of size $d$, there is a polynomial
$f \in \mathbb{F}_p[x]$ of degree at most $d$ such that $f(i) \notin A_i$ for all
$i \in \mathbb{F}_p$? If so, is $d$ the lowest possible degree bound?

The cases $d = 0, 1, 2, p - 2, p - 1$ are settled affirmatively in the question, and in those
cases the degree bound $d$ is sharp.

*References:*
- [mathoverflow/498708](https://mathoverflow.net/questions/498708)
-/

@[expose] public section

namespace Mathoverflow498708

open Polynomial

/--
Let $p$ be a prime and $d < p$. Is it true that for any sets $A_i \subseteq \mathbb{F}_p$ of
size $d$, indexed by $i \in \mathbb{F}_p$, there is $f \in \mathbb{F}_p[X]$ of degree at most
$d$ with $f(i) \notin A_i$ for all $i$?
-/
@[category research open, question, AMS 11 12]
theorem mathoverflow_498708 :
    ∀ (p : ℕ), p.Prime → ∀ d : ℕ, d < p →
      ∀ A : ZMod p → Finset (ZMod p), (∀ i, (A i).card = d) →
        ∃ f : (ZMod p)[X], f.degree ≤ d ∧ ∀ i, f.eval i ∉ A i := by
  sorry

/--
Is $d$ the lowest possible degree bound? That is, for every prime $p$ and $1 \leq d < p$, are
there sets $A_i \subseteq \mathbb{F}_p$ of size $d$ such that every polynomial of degree at most
$d - 1$ has $f(i) \in A_i$ for some $i$?
-/
@[category research open, question, AMS 11 12]
theorem mathoverflow_498708.variants.sharp :
    ∀ (p : ℕ), p.Prime → ∀ d : ℕ, 1 ≤ d → d < p →
      ∃ A : ZMod p → Finset (ZMod p), (∀ i, (A i).card = d) ∧
        ∀ f : (ZMod p)[X], f.degree ≤ (d - 1 : ℕ) → ∃ i, f.eval i ∈ A i := by
  sorry

end Mathoverflow498708
