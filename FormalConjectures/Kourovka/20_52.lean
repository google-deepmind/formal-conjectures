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
# Conjecture 20.52

by D. MacHale

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.52.
- [Fe26] A. Ferudun, *Groups of Odd Order with Conjugate Deficiency $16m$*,
  [Theorem 1.2 and Table 1](https://doi.org/10.5281/zenodo.23685552).
-/

@[expose] public section

namespace Kourovka.«20.52»

/--
Let $k(G)$ be the number of conjugacy classes of a finite group $G$. Is it true that for every
integer $m > 0$ there exists a finite non-abelian group $G(m)$ of odd order such that
$|G(m)| - k(G(m)) = 16m$?

The answer is no: $m = 16384$ ($16m = 262144$) is impossible. See the linked Lean 4 formal proof.
-/
@[category research solved, question, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000152"]
theorem kourovka_20_52 :
    ¬ ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  sorry

/--
Counterexample to Problem 20.52 at $m = 16384$ ($16m = 262144$): no finite group $G$ of odd order
satisfies $|G| - k(G) = 262144$.
-/
@[category research solved, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000152"]
theorem kourovka_20_52.variants.no_odd_group_diff_262144 :
    ∀ (G : Type) (_ : Group G), Finite G → Odd (Nat.card G) →
      Nat.card G ≠ Nat.card (ConjClasses G) + 262144 := by
  sorry

/--
Burnside's theorem: if $G$ is a finite group of odd order with $k(G)$ conjugacy classes, then
$16$ divides $|G| - k(G)$. The notebook states this result in Problem 20.52.
-/
@[category textbook, AMS 20]
theorem kourovka_20_52.variants.burnside :
    ∀ (G : Type) (_ : Group G), Finite G → Odd (Nat.card G) →
      (16 : ℤ) ∣ Nat.card G - Nat.card (ConjClasses G) := by
  sorry

/--
A partial answer to Problem 20.52: for every $r \ge 0$ there is a finite non-abelian group $G$
of odd order with $|G| - k(G) = 16 \cdot 2^{3^r - 1}$. One can take $G = N \rtimes C_3$, where
$N = \mathbb{Z}[\omega] / (\beta)$ is a quotient of the Eisenstein integers with
$|N| = 3(2^{3^r} + 1)$ and a generator of $C_3$ acts by multiplication by $\omega$.
-/
@[category research solved, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000062"]
theorem kourovka_20_52.variants.two_pow_three_pow :
    ∀ r : ℕ, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * 2 ^ (3 ^ r - 1) := by
  sorry

/--
Every positive integer $m < 16384$ is realized by a finite non-abelian group of odd order with
$|G| - k(G) = 16m$ [Fe26].
-/
@[category research solved, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000126"]
theorem kourovka_20_52.variants.below_16384 :
    ∀ m > 0, m < 16384 → ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m := by
  sorry

end Kourovka.«20.52»
