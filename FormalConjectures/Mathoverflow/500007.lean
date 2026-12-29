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
# Mathoverflow 500007: Non-Wieferich primes in general arithmetic progressions

A prime $p$ is Wieferich to base $a$ if $a^{p-1}\equiv 1\pmod{p^2}$. Graves and Murty proved,
assuming the $abc$ conjecture, that for fixed $a\ge2$ and $k$ there are infinitely many
non-Wieferich primes $p\equiv 1\pmod k$. The question asks about general residue classes
coprime to the modulus, and in particular about primes congruent to $3$ modulo $4$.

*References:*
- [mathoverflow/500007](https://mathoverflow.net/questions/500007).
- Asked by [*Firebolt2222*](https://mathoverflow.net/users/527260/firebolt2222).
-/

@[expose] public section

namespace Mathoverflow500007

/-- For every integer $a\ge2$ and all coprime integers $b$ and $k$ with $k\ge1$, are there
infinitely many primes $p\equiv b\pmod k$ that are not Wieferich to base $a$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_500007 :
    ∀ a k b : ℕ, 2 ≤ a → 0 < k → Nat.Coprime b k →
      {p : ℕ | p.Prime ∧ p ≡ b [MOD k] ∧ ¬ IsWieferichPrimeBase a p}.Infinite := by
  sorry

/-- For every integer $a\ge2$, are there infinitely many primes $p\equiv 3\pmod 4$ that are
not Wieferich to base $a$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_500007.variants.three_mod_four :
    ∀ a : ℕ, 2 ≤ a →
      {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 4] ∧ ¬ IsWieferichPrimeBase a p}.Infinite := by
  sorry

end Mathoverflow500007
