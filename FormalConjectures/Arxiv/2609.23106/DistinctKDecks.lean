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
# The number of distinct $k$-decks

The $k$-deck of a word $w$ is the vector that records, for every word $u$ of length $k$, how many
times $u$ occurs in $w$ as a subsequence. Let $D(q, k, n)$ be the number of distinct $k$-decks of
words of length $n$ over an alphabet of size $q$, and let $L(q, j)$ be the number of Lyndon words of
length $j$ over that alphabet, which is given by the Möbius sum
$L(q, j) = (1 / j) \cdot \sum_{d \mid j} \mu(d) \cdot q^{j / d}$.

Nilforoushan and Parvaresh prove $D(q, k, n) = O(n^{E(q, k)})$ with
$E(q, k) = \sum_{j=1}^{k} j \cdot L(q, j) - 1$, and conjecture that this exponent is the correct one
for every $q \ge 2$ and $k \ge 1$. They prove the matching lower bound when $k = 1$, when $k = 2$,
and when $q = 2$ and $k = 3$.

*Reference:* [arxiv/2609.23106](https://arxiv.org/abs/2609.23106)
**Improved upper bound on the number of distinct k-decks for any k and alphabet size by counting
the independent parameters**
by *Arman Nilforoushan and Farzad Parvaresh*
-/

@[expose] public section

namespace Arxiv.«2609.23106»

open Filter Asymptotics

/-- The `k`-deck of a word `w` over an alphabet of size `q`: for each word `u` of length `k`, the
number of occurrences of `u` in `w` as a subsequence, that is, the number of index sets that read
`u`. -/
def kDeck (q k n : ℕ) (w : Fin n → Fin q) : (Fin k → Fin q) → ℕ :=
  fun u => (List.ofFn w).sublists.count (List.ofFn u)

/-- $D(q, k, n)$ is the number of distinct `k`-decks of words of length `n` over an alphabet of size
`q`. -/
noncomputable def numDecks (q k n : ℕ) : ℕ :=
  Nat.card (Set.range (kDeck q k n))

/-- The number of Lyndon words of length `j` over an alphabet of size `q`, from the Möbius sum
$(1 / j) \cdot \sum_{d \mid j} \mu(d) \cdot q^{j / d}$. -/
def lyndonCount (q j : ℕ) : ℕ :=
  ((∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℤ) * (q : ℤ) ^ (j / d)) / (j : ℤ)).toNat

/-- The conjectured degree $E(q, k) = \sum_{j=1}^{k} j \cdot L(q, j) - 1$ of the growth of
$D(q, k, n)$. -/
def deckExponent (q k : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 k, j * lyndonCount q j) - 1

/--
**Conjecture 8.1.** For every fixed alphabet size $q \ge 2$ and $k \ge 1$, the number of distinct
$k$-decks of words of length $n$ is of order $n^{E(q, k)}$.
-/
@[category research open, AMS 5 68]
theorem numDecks_isTheta (q k : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (fun n : ℕ => (numDecks q k n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ deckExponent q k := by
  sorry

end Arxiv.«2609.23106»
