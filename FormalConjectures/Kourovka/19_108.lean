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
# Conjecture 19.108

by T. Wilde

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.108.
-/

@[expose] public section

namespace Kourovka.«19.108»

/--
Let $P$ be a finite $p$-group, where $p$ is an odd prime. Let $\chi$ be a complex irreducible
character of $P$. If $\chi(x)\neq 0$ for some $x\in P$, is it true that the order of $x$ must divide
$|P|/\chi(1)^{2}$?

An irreducible character is the character of a simple `FDRep ℂ P`; its degree $\chi(1)$ is the
dimension. Since $\chi(1)^2$ divides $|P|$, the natural-number division is exact.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_108 :
    ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P →
      ∀ V : FDRep ℂ P, CategoryTheory.Simple V → ∀ x : P, V.character x ≠ 0 →
        orderOf x ∣ Nat.card P / Module.finrank ℂ V ^ 2 := by
  sorry

end Kourovka.«19.108»
