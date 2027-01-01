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
# Mathoverflow 348741: Sums of representations of primes by binary quadratic forms

Zhi-Wei Sun proposed six conjectures about sums involving the representations
$p=a^2+ab+b^2$ of primes $p\equiv 1\pmod 3$ and $p=x^2+y^2$ of primes $p\equiv 1\pmod 4$.
Each representation below is unique for the relevant primes. The values assigned to other
natural numbers are irrelevant, since all sums run only over the relevant primes.

*References:*
- [mathoverflow/348741](https://mathoverflow.net/questions/348741).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [mathoverflow/348562](https://mathoverflow.net/questions/348562).
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Mathoverflow348741

/-- A pair satisfying the predicate $P$, or $(0,0)$ if no such pair exists. -/
noncomputable def selectPair (P : ℕ × ℕ → Prop) : ℕ × ℕ := by
  classical
  exact if h : ∃ ab, P ab then Classical.choose h else (0, 0)

/-- The primes $p\le N$ with $p\equiv 1\pmod m$. -/
def primes (m N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun p => p.Prime ∧ p % m = 1

/-- The pair $(a_p,b_p)$ with $p=a_p^2+a_pb_p+b_p^2$ and $a_p>b_p>0$. -/
noncomputable def orderedThree (p : ℕ) : ℕ × ℕ :=
  selectPair fun ab => ab.1 > ab.2 ∧ ab.2 > 0 ∧ p = ab.1 ^ 2 + ab.1 * ab.2 + ab.2 ^ 2

/-- The pair $(c_p,d_p)$ of positive integers with $p=c_p^2+c_pd_p+d_p^2$ and
$c_p-d_p\equiv 1\pmod 3$. -/
noncomputable def normalizedThree (p : ℕ) : ℕ × ℕ :=
  selectPair fun cd => cd.1 > 0 ∧ cd.2 > 0 ∧
    p = cd.1 ^ 2 + cd.1 * cd.2 + cd.2 ^ 2 ∧ ((cd.1 : ℤ) - cd.2) % 3 = 1

/-- The pair $(x_p,y_p)$ with $p=x_p^2+y_p^2$ and $x_p>y_p>0$. -/
noncomputable def orderedFour (p : ℕ) : ℕ × ℕ :=
  selectPair fun xy => xy.1 > xy.2 ∧ xy.2 > 0 ∧ p = xy.1 ^ 2 + xy.2 ^ 2

/-- The pair $(u_p,v_p)$ of positive integers with $p=u_p^2+v_p^2$ and
$u_p-v_p\equiv 1\pmod 4$. -/
noncomputable def normalizedFour (p : ℕ) : ℕ × ℕ :=
  selectPair fun uv => uv.1 > 0 ∧ uv.2 > 0 ∧
    p = uv.1 ^ 2 + uv.2 ^ 2 ∧ ((uv.1 : ℤ) - uv.2) % 4 = 1

/-- Conjecture 1:
$\sum_{p\le N,\ p\equiv 1\pmod 3}\left(\frac{a_p-b_p}{3}\right)=O(\sqrt N)$. -/
@[category research open, AMS 11]
theorem mathoverflow_348741 :
    (fun N : ℕ => ∑ p ∈ primes 3 N,
      (jacobiSym (((orderedThree p).1 : ℤ) - (orderedThree p).2) 3 : ℝ))
      =O[atTop] (fun N : ℕ => Real.sqrt N) := by
  sorry

/-- Conjecture 2:
$\frac{\sum_{p\le N,\ p\equiv 1\pmod 3}c_p}{\sum_{p\le N,\ p\equiv 1\pmod 3}d_p}
=1+O(N^{-1/2})$. -/
@[category research open, AMS 11]
theorem mathoverflow_348741.variants.ratioThree :
    (fun N : ℕ =>
      (∑ p ∈ primes 3 N, ((normalizedThree p).1 : ℝ)) /
        (∑ p ∈ primes 3 N, ((normalizedThree p).2 : ℝ)) - 1)
      =O[atTop] (fun N : ℕ => 1 / Real.sqrt N) := by
  sorry

/-- Conjecture 3:
$\lim_{N\to\infty}\frac{\sum_{p\le N,\ p\equiv 1\pmod 3}c_p}
{\sum_{p\le N,\ p\equiv 1\pmod 3}b_p}=1+\frac{\sqrt3}{2}$.
This follows from Coleman's prime-ideal equidistribution, quoted as Lemma 2 by
[Elsholtz and Harman](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers51elsholtz-harmanglynrev10.pdf#page=12),
together with Theorem 3 of the same paper. Equidistribution modulo $3$ and symmetry
give each normalized first-coordinate sum half of the sum of both ordered coordinates;
Theorem 3 gives the ordered ratio $1+\sqrt3$. -/
@[category research solved, AMS 11]
theorem mathoverflow_348741.variants.limitThree :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ primes 3 N, ((normalizedThree p).1 : ℝ)) /
        (∑ p ∈ primes 3 N, ((orderedThree p).2 : ℝ)))
      atTop (𝓝 (1 + Real.sqrt 3 / 2)) := by
  sorry

/-- Conjecture 4:
$\sum_{p\le N,\ p\equiv 1\pmod 4}\left(\frac{-1}{x_p-y_p}\right)=O(\sqrt N)$. -/
@[category research open, AMS 11]
theorem mathoverflow_348741.variants.jacobiFour :
    (fun N : ℕ => ∑ p ∈ primes 4 N,
      (jacobiSym (-1) ((orderedFour p).1 - (orderedFour p).2) : ℝ))
      =O[atTop] (fun N : ℕ => Real.sqrt N) := by
  sorry

/-- Conjecture 5: for every $\varepsilon>0$,
$\frac{\sum_{p\le N,\ p\equiv 1\pmod 4}u_p}{\sum_{p\le N,\ p\equiv 1\pmod 4}v_p}
=1+O(N^{-1/2+\varepsilon})$. -/
@[category research open, AMS 11]
theorem mathoverflow_348741.variants.ratioFour :
    ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ =>
        (∑ p ∈ primes 4 N, ((normalizedFour p).1 : ℝ)) /
          (∑ p ∈ primes 4 N, ((normalizedFour p).2 : ℝ)) - 1)
        =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) := by
  sorry

/-- Conjecture 6:
$\lim_{N\to\infty}\frac{\sum_{p\le N,\ p\equiv 1\pmod 4}u_p}
{\sum_{p\le N,\ p\equiv 1\pmod 4}y_p}=1+\frac{\sqrt2}{2}$.
This follows from Coleman's prime-ideal equidistribution, quoted as Lemma 2 by
[Elsholtz and Harman](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers51elsholtz-harmanglynrev10.pdf#page=12),
together with Theorem 1 of the same paper. Equidistribution modulo $4$ and symmetry
give each normalized first-coordinate sum half of the sum of both ordered coordinates;
Theorem 1 gives the ordered ratio $1+\sqrt2$. -/
@[category research solved, AMS 11]
theorem mathoverflow_348741.variants.limitFour :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ primes 4 N, ((normalizedFour p).1 : ℝ)) /
        (∑ p ∈ primes 4 N, ((orderedFour p).2 : ℝ)))
      atTop (𝓝 (1 + Real.sqrt 2 / 2)) := by
  sorry

end Mathoverflow348741
