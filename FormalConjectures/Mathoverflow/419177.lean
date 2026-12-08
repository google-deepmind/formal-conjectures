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
# The actual size of the least quadratic non-residue

*Reference:* [mathoverflow/419177](https://mathoverflow.net/questions/419177)
asked by user [*Dr. Pi*](https://mathoverflow.net/users/9232/dr-pi)

For an odd prime $p$ let $n(p)$ be the least positive quadratic non-residue modulo $p$. Under GRH,
$n(p) \le (\log p)^2$, and Montgomery showed that $n(p) \gg (\log p)(\log \log p)$ for infinitely
many primes $p$. The question asks for the correct exponent.
-/

@[expose] public section

namespace Mathoverflow419177

/-- $n(p)$: the least positive integer that is not a square modulo $p$ ($0$ if there is none). -/
noncomputable def leastNonResidue (p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ 2 = (n : ZMod p)}

/-- $2$ is the least quadratic non-residue modulo $3$. -/
@[category test, AMS 11]
theorem leastNonResidue_three : leastNonResidue 3 = 2 := by
  have h2 : 2 ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} :=
    ⟨by norm_num, by decide⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro n ⟨hn, hn'⟩
  by_contra! h
  have h1 : n = 1 := by omega
  subst h1
  exact hn' ⟨1, by decide⟩

/--
Is there a constant $1 \le c < 2$ such that $n(p) \ll (\log p)^c$ for all odd primes $p$, and for
every $c' > c$ there are infinitely many primes $p$ with $n(p) > (\log p)^{c'}$?
-/
@[category research open, question, AMS 11]
theorem exists_correct_exponent :
    ∃ c : ℝ, 1 ≤ c ∧ c < 2 ∧
      (∃ C : ℝ, ∀ p : ℕ, p.Prime → 3 ≤ p → (leastNonResidue p : ℝ) ≤ C * Real.log p ^ c) ∧
      ∀ c' > c, {p : ℕ | p.Prime ∧ Real.log p ^ c' < leastNonResidue p}.Infinite := by
  sorry

/--
A comment on the question records the common belief that $n(p) \ll_\varepsilon
(\log p)^{1 + \varepsilon}$ for every $\varepsilon > 0$.
-/
@[category research open, AMS 11]
theorem leastNonResidue_le_log_pow :
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ p : ℕ, p.Prime → 3 ≤ p →
      (leastNonResidue p : ℝ) ≤ C * Real.log p ^ (1 + ε) := by
  sorry

end Mathoverflow419177
