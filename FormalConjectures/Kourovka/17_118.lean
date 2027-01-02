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
# Conjecture 17.118

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.118.

* [Nak27] H. Nakano, [Sharp characteristic subgroup bounds for Kourovka 17.118 with a class bound](
  https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000170&version=1).
-/

@[expose] public section

namespace Kourovka.«17.118»

/--
Suppose that a finite $p$-group $G$ has a subgroup of exponent $p$ and of index $p$. Must $G$
also have a characteristic subgroup of exponent $p$ and of index bounded in terms of $p$?

A subgroup has exponent $p$ if $x^p = 1$ for all its elements; this also allows the trivial
subgroup, which does not change the question (a nontrivial $G$ has the nontrivial characteristic
subgroup of central elements of order dividing $p$). The bound is a function $f$ of $p$ alone, the
same for all such groups $G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_118 :
    ∃ f : ℕ → ℕ, ∀ (p : ℕ), p.Prime → ∀ (G : Type) (_ : Group G), Finite G → IsPGroup p G →
      (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
        ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ f p := by
  sorry

/--
If the nilpotency class of $G$ is at most $c$, the characteristic subgroup in Problem 17.118
can be chosen with index at most $p^c$ [Nak27]. This bound depends on the class restriction.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000170&version=1"]
theorem kourovka_17_118.variants.bounded_class :
    ∀ (p : ℕ), p.Prime → ∀ (c : ℕ) (G : Type) (_ : Group G), Finite G → IsPGroup p G →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥ →
      (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
        ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ p ^ c := by
  sorry

/--
For each prime $p$, the least uniform index bound in Problem 17.118 for groups of nilpotency
class at most $p$ is $p^p$ [Nak27].
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000170&version=1"]
theorem kourovka_17_118.variants.sharpness :
    ∀ (p : ℕ), p.Prime →
      IsLeast {b : ℕ | ∀ (G : Type) (_ : Group G), Finite G → IsPGroup p G →
        (⊤ : Subgroup G).lowerCentralSeries p = ⊥ →
        (∃ H : Subgroup G, H.index = p ∧ ∀ x ∈ H, x ^ p = 1) →
          ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ p = 1) ∧ K.index ≤ b} (p ^ p) := by
  sorry

end Kourovka.«17.118»
