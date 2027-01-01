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
# Mathoverflow 516565: Four-light generators of even-weight cyclic fields

Let $p>5$ be prime, and let $C_p$ be the set of binary patterns indexed by
$\{0,\ldots,p-1\}$ with an even number of nonzero entries. Addition is entrywise modulo $2$,
and multiplication is cyclic convolution modulo $2$. The multiplicative identity has every entry
except the zeroth equal to $1$.

Sending a pattern to the corresponding polynomial gives a ring isomorphism between $C_p$ and
$\mathbb F_2[X]/(1+X+\cdots+X^{p-1})$. This ring is a field precisely when $2$ generates the
multiplicative group modulo $p$. The question asks whether, in every such case, a pattern with
exactly four nonzero entries generates all nonzero elements by its positive powers. The asker
verified this for all relevant primes up to $269$.

*References:*
- [mathoverflow/516565](https://mathoverflow.net/questions/516565).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow516565

open Polynomial

/-- The ring $\mathbb F_2[X]/(1+X+\cdots+X^{p-1})$, isomorphic to the ring of even-weight
binary patterns under cyclic convolution when $p$ is an odd prime. -/
abbrev LightRing (p : ℕ) :=
  AdjoinRoot (∑ k ∈ Finset.range p, (X : Polynomial (ZMod 2)) ^ k)

/-- The element corresponding to the pattern whose nonzero positions are the elements of $S$. -/
noncomputable def pattern (p : ℕ) (S : Finset ℕ) : LightRing p :=
  ∑ k ∈ S, AdjoinRoot.root (∑ j ∈ Finset.range p, (X : Polynomial (ZMod 2)) ^ j) ^ k

/-- Whenever $p>5$ is prime and the even-weight patterns form a field, is there a pattern with
exactly four nonzero entries whose positive powers include every nonzero even-weight pattern? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_516565 :
    ∀ p : ℕ, p.Prime → 5 < p → IsField (LightRing p) →
      ∃ A : Finset ℕ, A ⊆ Finset.range p ∧ A.card = 4 ∧
        ∀ B : Finset ℕ, B ⊆ Finset.range p → Even B.card → B.Nonempty →
          ∃ k : ℕ, 0 < k ∧ pattern p A ^ k = pattern p B := by
  sorry

end Mathoverflow516565
