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
# Erdős Problem 609

*References:*
- [erdosproblems.com/609](https://www.erdosproblems.com/609)
- [ErGr75] Erdős, P. and Graham, R. L., On partition theorems for finite graphs.
  Colloq. Math. Soc. János Bolyai (1975).
- [Ch97] Chung, F., Open problems of Paul Erdős in graph theory. J. Graph Theory (1997), 3-36.
- [DaJo17] Day, A. N. and Johnson, J. R., Multicolour Ramsey numbers of odd cycles.
  J. Combin. Theory Ser. B (2017), 56-63.
- [GiHu24] Girão, A. and Hunter, Z., Monochromatic odd cycles in edge-coloured complete graphs.
  arXiv:2412.07708 (2024).
- [JaYi25] Janzer, O. and Yip, F., Short monochromatic odd cycles.
  arXiv:2506.14910 (2025).
- [GrGl55] Greenwood, R. E. and Gleason, A. M., Combinatorial relations and chromatic graphs.
  Canad. J. Math. (1955), 1-7.
- [Ca26] Cai, J., proof claim that $f(3) = 5$ (2026).
  [Proof claim](https://www.erdosproblems.com/forum/thread/609/proof-claims).
- [Ip26] ipezygj, $f(4) = 7$ for Erdős problem 609 (2026).
  [GitHub](https://github.com/ipezygj/erdos609-f4/tree/58472a0a0b0cb45a7804b4668011359ccf732689).
-/

@[expose] public section

open Filter

namespace Erdos609

/--
The monochromatic subgraph of color `i` under edge coloring `c : Sym2 V → Fin n`.
-/
def monochromaticGraph {V : Type*} {n : ℕ} (c : Sym2 V → Fin n) (i : Fin n) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v ↦ c s(u, v) = i)

/--
A coloring `c` has a monochromatic odd cycle of length at most `m`.
-/
def MonochromaticHasOddCycleLe (n : ℕ) (m : ℕ) (c : Sym2 (Fin (2 ^ n + 1)) → Fin n) : Prop :=
  ∃ (i : Fin n) (l : ℕ), l ∈ (monochromaticGraph c i).oddCycleLengths ∧ l ≤ m

/--
$f(n)$ is the minimal $m$ such that if the edges of $K_{2^n+1}$ are coloured with $n$ colours
then there must be a monochromatic odd cycle of length at most $m$.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (c : Sym2 (Fin (2 ^ n + 1)) → Fin n), MonochromaticHasOddCycleLe n m c}

def erdos_609.answer : ℕ → ℝ := sorry

/--
Let $f(n)$ be the minimal $m$ such that if the edges of $K_{2^n+1}$ are coloured with $n$ colours
then there must be a monochromatic odd cycle of length at most $m$. Estimate $f(n)$.
-/
@[category research open, question value, AMS 5]
theorem erdos_609 :
    (fun n ↦ (f n : ℝ)) =Θ[atTop] erdos_609.answer := by
  sorry

/--
$f(3) = 5$: every $3$-colouring of the edges of $K_9$ has a monochromatic odd cycle of length at
most $5$, and some $3$-colouring of the edges of $K_9$ has no monochromatic triangle.

The lower bound holds because $R(3,3,3) = 17$ [GrGl55]. Cai [Ca26] claims the upper bound with a
computer-assisted argument. The claim has not been refereed.
-/
@[category research open, AMS 5]
theorem erdos_609.variants.f_three : f 3 = 5 := by
  sorry

/--
$f(4) = 7$: every $4$-colouring of the edges of $K_{17}$ has a monochromatic odd cycle of length at
most $7$, and some $4$-colouring of the edges of $K_{17}$ has no monochromatic odd cycle of length
at most $5$.

The lower bound follows from the construction of Day and Johnson [DaJo17], which gives a
$4$-colouring of $K_{17}$ in which every colour class has odd girth at least $7$. The upper bound
is claimed in [Ip26] with a computer-assisted proof. The claim has not been refereed.
-/
@[category research open, AMS 5]
theorem erdos_609.variants.f_four : f 4 = 7 := by
  sorry

-- TODO: Add variants of the problem.

end Erdos609
