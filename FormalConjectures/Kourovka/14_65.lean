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
# Conjecture 14.65

by A. Moretó

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.65.

- [CD96] C. Casolo and S. Dolfi, *Conjugacy class lengths of metanilpotent groups*, Rend. Sem.
  Mat. Univ. Padova, 96 (1996), 121–130.
- [Mo05] A. Moretó, Int. Math. Res. Not., 2005, no. 54, 3375–3383.
- [CD07] C. Casolo and S. Dolfi, *Prime divisors of irreducible character degrees and of
  conjugacy class sizes in finite groups*, J. Group Theory, 10, no. 5 (2007), 571–583.
-/

@[expose] public section

namespace Kourovka.«14.65»

/--
(Well-known problem). For a finite group $G$ let $\rho(G)$ denote the set of prime numbers
dividing the order of some conjugacy class, and $\sigma(G)$ the maximum number of primes dividing
the order of some conjugacy class. Is it true that $|\rho(G)|\leqslant 3\sigma(G)$?

The order of a conjugacy class is its number of elements. The statement asks for an element $x$
whose conjugacy class has at least $|\rho(G)|/3$ prime divisors of its order. This is the
inequality for $\sigma(G)$, because $\sigma(G)$ is the largest of these numbers of prime
divisors.

A possible linear bound for $|\rho(G)|$ in terms of $\sigma(G)$ cannot be better than
$3\sigma(G)$, since there is a family of groups $\{G_{n}\}$ such that
$\lim_{n\to\infty}|\rho(G_{n})|/\sigma(G_{n})=3$ [CD96]. A quadratic bound was obtained in
[Mo05], and a linear bound in [CD07].
-/
@[category research open, question, AMS 20]
theorem kourovka_14_65 :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ x : G,
        {p : ℕ | p.Prime ∧ ∃ y : G, p ∣ (ConjClasses.mk y).carrier.ncard}.ncard ≤
          3 * (ConjClasses.mk x).carrier.ncard.primeFactors.card := by
  sorry

end Kourovka.«14.65»
