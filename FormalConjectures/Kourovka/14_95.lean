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
# Conjecture 14.95

by A. Jaikin-Zapirain

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.95.

- [LNW69] C. R. Leedham-Green, P. M. Neumann and J. Wiegold, *The breadth and the class of a
  finite $p$-group*, J. London Math. Soc. (2), 1 (1969), 409–420.
- [FNP81] W. Felsch, J. Neubüser and W. Plesken, *Space groups and groups of prime-power order.
  IV. Counterexamples to the class-breadth conjecture*, J. London Math. Soc. (2), 24 (1981),
  113–122.
-/

@[expose] public section

namespace Kourovka.«14.95»

/--
(C. R. Leedham-Green, P. M. Neumann, J. Wiegold). For a finite $p$-group $P$, denote by $c=c(P)$
its nilpotency class and by $b=b(P)$ its breadth, that is, $p^{b}$ is the maximum size of a
conjugacy class in $P$. Class-Breadth Problem: Is it true that $c\leqslant b+1$ if $p\neq 2$?

The statement quantifies over all $b$ such that every conjugacy class of $P$ has size at most
$p^b$. The breadth of $P$ is the smallest such $b$, so this is equivalent to the inequality for
the breadth. A finite $p$-group is nilpotent, so the junk value $0$ that
`Group.nilpotencyClass` takes on groups that are not nilpotent does not occur.

So far, the best known bound is $c<\frac{p}{p-1}b+1$ [LNW69]. For $p=2$ for every
$n\in{\mathbb{N}}$ there exists a $2$-group $T_{n}$ such that $c(T_{n})\geqslant b(T_{n})+n$
[FNP81].
-/
@[category research open, question, AMS 20]
theorem kourovka_14_95 :
    ∀ (P : Type) (_ : Group P), Finite P →
      ∀ p : ℕ, p.Prime → p ≠ 2 → IsPGroup p P →
        ∀ b : ℕ, (∀ x : P, (ConjClasses.mk x).carrier.ncard ≤ p ^ b) →
          Group.nilpotencyClass P ≤ b + 1 := by
  sorry

end Kourovka.«14.95»
