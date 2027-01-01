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
# Mathoverflow 512244: Infinitely many primes admitting certain quadratic orthomorphisms

For an odd prime $p$ and $a,b\in\mathbb F_p$, define
$$\left[a,b\right](x)=\frac{a-b}{2}x^{(p+1)/2}+\frac{a+b}{2}x.$$
The question asks whether there are infinitely many primes $p$ for which some non-affine map
$[a,b]$ is such that $[a,b]$, $[a,b]+1$, and $[b,a]+1$ are all permutations of cycle type
$(1,p-1)$. Since $[a,b](0)=0$, the map is affine if and only if $a=b$.

*References:*
- [mathoverflow/512244](https://mathoverflow.net/questions/512244).
- Asked by [*Anurag*](https://mathoverflow.net/users/34180/anurag).
-/

@[expose] public section

namespace Mathoverflow512244

/-- The map $[a,b](x)=\frac{a-b}{2}x^{(p+1)/2}+\frac{a+b}{2}x$ on $\mathbb F_p$. -/
def quadMap (p : ℕ) [Fact p.Prime] (a b x : ZMod p) : ZMod p :=
  (a - b) / (2 : ZMod p) * x ^ ((p + 1) / 2) + (a + b) / (2 : ZMod p) * x

/-- The function $f$ is a permutation of $\mathbb F_p$ with cycle type $(1,p-1)$.
Mathlib omits fixed points from the cycle type of a permutation. -/
def HasCycleTypeOneAnd (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) : Prop :=
  ∃ σ : Equiv.Perm (ZMod p), (∀ x, σ x = f x) ∧ σ.cycleType = {p - 1}

/-- Are there infinitely many odd primes $p$ for which there exist $a\ne b$ in $\mathbb F_p$
such that $[a,b]$, $[a,b]+1$, and $[b,a]+1$ are all permutations of cycle type $(1,p-1)$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_512244 :
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ∃ _ : Fact p.Prime, ∃ a b : ZMod p, a ≠ b ∧
      HasCycleTypeOneAnd p (quadMap p a b) ∧
      HasCycleTypeOneAnd p (fun x => quadMap p a b x + 1) ∧
      HasCycleTypeOneAnd p (fun x => quadMap p b a x + 1)}.Infinite := by
  sorry

end Mathoverflow512244
