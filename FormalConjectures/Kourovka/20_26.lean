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
# Conjecture 20.26

by J. González-Sánchez, A. Jaikin-Zapirain

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.26.
- [GOR26] Y. Gan, B. Omirov, J. Ruan, *Lie algebras with only inner derivations and applications
  to finite $p$-groups*, [arXiv:2605.04602](https://arxiv.org/abs/2605.04602) (2026).
-/

@[expose] public section

namespace Kourovka.«20.26»

/--
Let $\phi$ be the Euler totient function. Does there exist a constant $a>0$ such that
$|Aut(G)|\geqslant\phi(|G|)^{a}$ for every finite group $G$?

If such a constant $a$ exists, then $a\leqslant\frac{40}{41}$ (J. González-Sánchez,
A. Jaikin-Zapirain, Forum Math. Sigma, 3, Article ID e7, 11 p., electronic only (2015)).
Also cf. Archive 12.77.

A 2026 preprint [GOR26] claims that for every prime $p\geqslant 7$ and arbitrarily small
$\alpha>0$ there is a finite $p$-group $P$ with $|Aut(P)|<\phi(|P|)^{\alpha}$. This would give a
negative answer to both parts. The authors call it a preliminary version that is still being
revised, so the problem is kept open here.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_26.parts.i :
    ∃ a : ℝ, 0 < a ∧ ∀ (G : Type) (_ : Group G), Finite G →
      (Nat.totient (Nat.card G) : ℝ) ^ a ≤ Nat.card (MulAut G) := by
  sorry

/--
Let $\phi$ be the Euler totient function. Does there exist a constant $a>0$ such that
$|Aut(G)|\geqslant\phi(|G|)^{a}$ for every finite nilpotent group $G$?

The preprint [GOR26] claims a negative answer, see the note on part (a).
-/
@[category research open, question, AMS 20]
theorem kourovka_20_26.parts.ii :
    ∃ a : ℝ, 0 < a ∧ ∀ (G : Type) (_ : Group G), Finite G → Group.IsNilpotent G →
      (Nat.totient (Nat.card G) : ℝ) ^ a ≤ Nat.card (MulAut G) := by
  sorry

end Kourovka.«20.26»
