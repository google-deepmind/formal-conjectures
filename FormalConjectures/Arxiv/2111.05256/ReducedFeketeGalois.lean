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
# Fekete polynomials, quadratic residues, and arithmetic

*Reference:* [arXiv:2111.05256](https://arxiv.org/abs/2111.05256)
**Fekete polynomials, quadratic residues, and arithmetic**
by *Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân*
-/

@[expose] public section

open Polynomial

namespace Arxiv.«2111.05256»

/-- The Fekete polynomial $F_p(x) = \sum_{a=1}^{p-1} \left(\frac{a}{p}\right) x^a$. -/
noncomputable def feketePoly (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  ∑ a ∈ Finset.Ico 1 p, C (legendreSym p a) * X ^ a

/--
The factor removed from $F_p$ to get $f_p$: $x(1 - x)$ if $p \equiv 3 \pmod 4$ and
$x(1 - x)^2(1 + x)$ if $p \equiv 1 \pmod 4$.
-/
noncomputable def feketeTrivialFactor (p : ℕ) : ℤ[X] :=
  if p % 4 = 3 then X * (1 - X) else X * (1 - X) ^ 2 * (1 + X)

/--
`IsReduction f g h` says that $f$ is a reciprocal polynomial of degree $2h$ obtained from the
degree $h$ polynomial $g$ by $f(x) = x^h g(x + 1/x)$, that is,
$f = \sum_{k=0}^{h} g_k x^{h-k} (x^2 + 1)^k$.
-/
def IsReduction (f g : ℤ[X]) (h : ℕ) : Prop :=
  g.natDegree = h ∧
    f = ∑ k ∈ Finset.range (h + 1), C (g.coeff k) * X ^ (h - k) * (X ^ 2 + 1) ^ k

/--
**Conjecture 4.9** (Mináč, Nguyen, Tân). Let $p$ be an odd prime, let $f_p = F_p / (x(1-x))$ or
$F_p / (x(1-x)^2(1+x))$ according as $p \equiv 3$ or $1 \pmod 4$, and let $g_p$ be the reduced
Fekete polynomial, so that $f_p(x) = x^{h} g_p(x + 1/x)$ with $h = \deg g_p$. Then the Galois group
of $g_p$ over $\mathbb{Q}$ is the full symmetric group $S_h$. The authors prove this for
$p \le 43$.
-/
@[category research open, AMS 11 12]
theorem reduced_fekete_galois_group (p : ℕ) [Fact p.Prime] (hp : Odd p) (f g : ℤ[X]) (h : ℕ)
    (hf : feketePoly p = f * feketeTrivialFactor p) (hg : IsReduction f g h) :
    Nonempty ((g.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin h)) := by
  sorry

end Arxiv.«2111.05256»
