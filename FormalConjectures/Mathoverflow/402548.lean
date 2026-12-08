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
# Kaplansky's question on height-two primes in Noetherian domains

*References:*
- [mathoverflow/402548](https://mathoverflow.net/questions/402548)
  asked by user [*User 1*](https://mathoverflow.net/users/47763/user-1)
- R. C. Heitmann, *Prime ideal posets in Noetherian rings*, Rocky Mountain J. Math. **7** (1977),
  667–674, [doi:10.1216/RMJ-1977-7-4-667](https://doi.org/10.1216/RMJ-1977-7-4-667), where the
  question is recorded in the form: must two primes of height greater than one in a Noetherian
  domain have a nonzero prime in their intersection?
-/

@[expose] public section

namespace Mathoverflow402548

/--
Kaplansky asked: in a Noetherian domain, must the intersection of two height $2$ primes contain a
nonzero prime?

We state the affirmative answer: for any two prime ideals $P, Q$ of height $2$ in a Noetherian
integral domain $R$, there is a nonzero prime ideal $\mathfrak q \subseteq P \cap Q$.
For $P = Q$ this is the easy fact that a height-two prime contains a height-one prime; the
question concerns $P \neq Q$.
-/
@[category research open, question, AMS 13]
theorem kaplansky_height_two_primes :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (P Q : Ideal R),
      P.IsPrime → Q.IsPrime → P.height = 2 → Q.height = 2 →
        ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≤ P ⊓ Q := by
  sorry

end Mathoverflow402548
