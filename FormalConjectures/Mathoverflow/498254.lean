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
# Mathoverflow 498254

Suppose $d \ge 1$ and an exponential series $f(z) = \sum_{n=1}^{\infty} a_n \exp(i n^{1/d} z)$
($\mathrm{Im} z > 0$) admits a meromorphic continuation to $\mathbb{C}$ whose poles are simple
and lie on finitely many closed half-rays $\mathbb{R}_{\ge 0} \cdot \omega$ ($\omega \neq 0$) from
the origin. Must every pole $z$ satisfy $\mathrm{Im}(z^d) = 0$ (that is, lie on a $d$-th root
of $\mathbb{R}$)?

For $d = 1$ the answer is yes (even for poles of arbitrary order) by $2\pi$-periodicity, whereas for
$d = 2$ the conjecture is false: $\sum_{n=1}^{\infty} n^{-1/2} e^{-s\sqrt{n}} = 2/s + E(s)$ with $E$
entire on $\mathbb{C}$, so taking $a_n = n^{-1/2} e^{-(1+i)\sqrt{n}}$ (or
$a_n = n^{-1/2}(1 + e^{-(1+i)\sqrt{n}})$, which satisfies $|a_n| \le 2/\sqrt{n}$ and has exact open
convergence half-plane $\{\mathrm{Im} z > 0\}$) yields simple poles contained in the single
ray $\mathbb{R}_{\ge 0} (1 - i)$ with $\mathrm{Im}((1 - i)^2) = -2 \neq 0$.

*Reference:* [mathoverflow/498254](https://mathoverflow.net/questions/498254) asked by
[*Ralph Furman*](https://mathoverflow.net/users/9849/ralph-furman)
-/

@[expose] public section

namespace Mathoverflow498254

/-- The $(n + 1)$-st term $a_{n+1} \exp(i (n + 1)^{1/d} z)$ of the exponential series. -/
noncomputable def term (d : ℕ) (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  let frequency := Real.rpow ((n : ℝ) + 1) (1 / (d : ℝ))
  a (n + 1) * Complex.exp (Complex.I * (frequency : ℂ) * z)

set_option linter.style.formal_proof_palomar false in
/--
Furman's conjecture ([mathoverflow/498254](https://mathoverflow.net/questions/498254), meromorphic
simple-pole form) asserted that if $d > 0$ and $f(z) = \sum_{n=1}^{\infty} a_n \exp(i n^{1/d} z)$
($\mathrm{Im} z > 0$) continues meromorphically to $\mathbb{C}$ with simple poles lying on
finitely many rays from $0$, then every pole $z$ satisfies $\mathrm{Im}(z^d) = 0$. This is
false for $d = 2$, as witnessed by $a_n = n^{-1/2} e^{-(1+i)\sqrt{n}}$ (unique simple pole at
$1 - i$) and by $a_n = n^{-1/2}(1 + e^{-(1+i)\sqrt{n}})$ (simple poles at $\{0, 1 - i\}$ on the
single ray $\mathbb{R}_{\ge 0}(1 - i)$ with exact convergence half-plane
$\{\mathrm{Im} z > 0\}$).
-/
@[category research solved, question, AMS 11 30, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-498254/blob/94cb99215d5e3816935c9984ec23dd735f163f2e/Mathoverflow498254.lean#L1235"]
theorem mathoverflow_498254 :
    ¬ ∀ (d : ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
      0 < d →
      (∀ z : ℂ, 0 < z.im → HasSum (term d a z) (f z)) →
      Meromorphic f →
      (∀ z : ℂ, meromorphicOrderAt f z < 0 →
        meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ)) →
      (∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
        ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) →
      ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ d).im = 0 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The positive $d = 1$ case of [mathoverflow/498254](https://mathoverflow.net/questions/498254): if
$f(z) = \sum_{n=1}^{\infty} a_n \exp(i n z)$ ($\mathrm{Im} z > 0$) admits a meromorphic
continuation to $\mathbb{C}$ whose poles (of arbitrary order) lie on finitely many rays from $0$,
then every pole lies on the real axis.
-/
@[category research solved, AMS 11 30, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-498254/blob/94cb99215d5e3816935c9984ec23dd735f163f2e/Mathoverflow498254.lean#L1533"]
theorem mathoverflow_498254.variants.d_eq_one (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hsum : ∀ z : ℂ, 0 < z.im → HasSum (term 1 a z) (f z))
    (hf : Meromorphic f)
    (hrays : ∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
      ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) :
    ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ 1).im = 0 := by
  sorry

end Mathoverflow498254
