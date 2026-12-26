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
# Mathoverflow 518315: A discriminant criterion for polynomial irreducibility

Let $f\in\mathbb Z[x]$ have degree at least $2$ and $f(0)\ne0$. Define
$g(x)=f(|f(0)|x)/f(0)$. The conjecture characterizes irreducibility of $f$ over $\mathbb Q$
by the existence of an integer $a$ for which $|g(a)|$ is prime and
$1<|\Delta(g)|<|g(a)|/|a_n|$, where $\Delta(g)$ is the discriminant and $a_n$ the leading
coefficient of $g$.

*References:*
- [mathoverflow/518315](https://mathoverflow.net/questions/518315).
- Asked by [*MaximkaRpeka123*](https://mathoverflow.net/users/561042/maximkarpeka123).
-/

@[expose] public section

namespace Mathoverflow518315

open Polynomial

/-- The normalized polynomial $g(x)=f(|f(0)|x)/f(0)$, viewed over $\mathbb Q$. -/
noncomputable def normalized (f : ℤ[X]) : ℚ[X] :=
  C (1 / (f.coeff 0 : ℚ)) * (f.map (Int.castRingHom ℚ)).comp (C |(f.coeff 0 : ℚ)| * X)

/-- For every $f\in\mathbb Z[x]$ of degree at least $2$ with $f(0)\ne0$, $f$ is irreducible
over $\mathbb Q$ if and only if some integer $a$ makes $|g(a)|$ prime and satisfies
$1<|\Delta(g)|<|g(a)|/|a_n|$. -/
@[category research open, AMS 11 12]
theorem mathoverflow_518315 :
    ∀ f : ℤ[X], 2 ≤ f.natDegree → f.coeff 0 ≠ 0 →
      (Irreducible (f.map (Int.castRingHom ℚ)) ↔
        ∃ a : ℤ,
          (∃ p : ℕ, p.Prime ∧ |(normalized f).eval (a : ℚ)| = (p : ℚ)) ∧
          1 < |(normalized f).discr| ∧
          |(normalized f).discr| <
            |(normalized f).eval (a : ℚ)| / |(normalized f).leadingCoeff|) := by
  sorry

end Mathoverflow518315
