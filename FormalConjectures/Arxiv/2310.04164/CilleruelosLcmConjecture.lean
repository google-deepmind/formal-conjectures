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
# Cilleruelo's conjecture on the least common multiple of polynomial values

For an irreducible polynomial $f \in \mathbb{Z}[X]$ of degree $d \ge 2$, Cilleruelo conjectured that
$\log \operatorname{lcm}(f(1), \dots, f(N)) \sim (d - 1) N \log N$ as $N \to \infty$. He proved this
for $d = 2$. The upper bound holds for every $d$ by his argument, but the asymptotic is open for
every $d > 2$. The paper studies the analogue for polynomials over $\mathbb{F}_q[T]$.

*Reference:* [The Least Common Multiple of Polynomial Values over Function Fields](https://arxiv.org/abs/2310.04164)

**The Least Common Multiple of Polynomial Values over Function Fields**
by *Alexei Entin and Sean Landsberg*
-/

@[expose] public section

open Filter Asymptotics Polynomial

namespace Arxiv.«2310.04164»

/-- The least common multiple $\operatorname{lcm}(f(1), \dots, f(N))$ of the first `N` values of an
integer polynomial `f`. -/
def lcmValues (f : ℤ[X]) (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm fun n : ℕ => (f.eval (n : ℤ)).natAbs

/-- **Cilleruelo's conjecture.** For an irreducible polynomial $f \in \mathbb{Z}[X]$ of degree
$d > 2$, $\log \operatorname{lcm}(f(1), \dots, f(N)) \sim (d - 1) N \log N$. -/
@[category research open, AMS 11]
theorem cilleruelo_lcm_conjecture (f : ℤ[X]) (hf : Irreducible f) (hd : 2 < f.natDegree) :
    (fun N : ℕ => Real.log (lcmValues f N)) ~[atTop]
      fun N : ℕ => ((f.natDegree : ℝ) - 1) * N * Real.log N := by
  sorry

/-- Cilleruelo proved this for irreducible quadratic polynomials
([Theorem 1.1](https://arxiv.org/abs/1001.3438)):
$\log \operatorname{lcm}(f(1), \dots, f(N)) = N \log N + BN + o(N)$.
That estimate implies the stated asymptotic. -/
@[category research solved, AMS 11]
theorem cilleruelo_lcm_quadratic (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree = 2) :
    (fun N : ℕ => Real.log (lcmValues f N)) ~[atTop]
      fun N : ℕ => ((f.natDegree : ℝ) - 1) * N * Real.log N := by
  sorry

end Arxiv.«2310.04164»
