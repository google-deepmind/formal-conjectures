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
# Mathoverflow 515771: Covering residues modulo a prime by small self-powers

It is conjectured that for every prime $p \ge 3$, the values $k^k$ for integers
$2 \le k \le 2.2 p \frac{p-1}{\varphi(p-1)} \ln p$ cover every residue class modulo $p$.
The constant $2.2$ was suggested by computations: the asker reports that the constant $2.1$
fails for $p = 2126249$.

*References:*
- [mathoverflow/515771](https://mathoverflow.net/questions/515771).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
-/

@[expose] public section

namespace Mathoverflow515771

/-- For every prime $p \ge 3$ and every integer $n$, there is an integer
$2 \le k \le 2.2 p \frac{p-1}{\varphi(p-1)} \ln p$ with $k^k \equiv n \pmod p$. -/
@[category research open, AMS 11]
theorem mathoverflow_515771 :
    ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ n : ℤ,
      ∃ k : ℕ, 2 ≤ k ∧
        (k : ℝ) ≤ (11 / 5 : ℝ) * (p : ℝ) * ((p : ℝ) - 1) /
          (Nat.totient (p - 1) : ℝ) * Real.log (p : ℝ) ∧
        ((k ^ k : ℕ) : ℤ) ≡ n [ZMOD p] := by
  sorry

end Mathoverflow515771
