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
# Erdős Problem 552

*References:*
- [erdosproblems.com/552](https://www.erdosproblems.com/552)
- [BEFRS89] Burr, S. and Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Some
  complete bipartite graph-tree Ramsey numbers. Graph theory in memory of G. A. Dirac (Sandbjerg,
  1985) (1989), 79-89.
- [Ch97] Chen, G., *A result on $C_4$-star Ramsey numbers*. Discrete Mathematics **163** (1997),
  243-246.
- [Pa75] Parsons, T. D., *Ramsey graphs and block designs. I*. Transactions of the American
  Mathematical Society **209** (1975), 33-44.
-/

@[expose] public section

namespace Erdos552

def erdos_552.parts.i.answer (n : ℕ) : ℕ := sorry

/--
Determine the Ramsey number
$$R(C_4, S_n),$$
where $S_n=K_{1,n}$ is the star on $n+1$ vertices.

A problem of Burr, Erdős, Faudree, Rousseau, and Schelp [BEFRS89].

This problem is #19 in Ramsey Theory in the graphs problem collection.
-/
@[category research open, question value, AMS 5]
theorem erdos_552.parts.i :
    ∀ (n : ℕ),
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) =
        erdos_552.parts.i.answer n := by
  sorry

/--
In particular, is it true that, for any $c > 0$, there are infinitely many $n$ such that
$$R(C_4, S_n) \leq n + \sqrt{n} - c?$$
-/
@[category research open, question, AMS 5]
theorem erdos_552.parts.ii :
    ∀ (c : ℝ), 0 < c →
      Set.Infinite {n : ℕ |
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤ (n : ℝ) + Real.sqrt n - c} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Burr, Erdős, Faudree, Rousseau and Schelp also asked whether $f(n + 1) \le f(n) + 2$ for all $n$,
where $f(n) = R(C_4, S_n)$. Chen [Ch97] proved this for $n \ge 1$. It fails for $n = 0$, since
$R(C_4, S_1) = 4$ and $R(C_4, S_0) = 1$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/agnt-gg/erdos-lean/blob/8e5972f4e6787049b168e5350b1a2badc9eb8bcd/Erdos/Erdos552.lean#L292"]
theorem erdos_552.variants.succ_le_add_two (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (n + 1))) ≤
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) + 2 := by
  sorry

/--
Parsons [Pa75, Theorem 1] proved that $R(C_4, S_n) \le n + \lceil \sqrt{n} \rceil + 1$ for all
$n \ge 2$. He states the bound as $n + \sqrt{n - 1} + 2$. This is the same bound, since
$R(C_4, S_n)$ is an integer and $\lfloor \sqrt{n - 1} \rfloor + 1 = \lceil \sqrt{n} \rceil$ for
$n \ge 1$. The bound fails for $n = 1$, since $R(C_4, S_1) = 4$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000119&version=1"]
theorem erdos_552.variants.parsons_upper (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) ≤ n + ⌈Real.sqrt n⌉₊ + 1 := by
  sorry

/--
Parsons and Lawrence [Pa75, Theorem 2] proved that $R(C_4, S_{q^2}) = q^2 + q + 1$ for every
prime power $q$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000119&version=1"]
theorem erdos_552.variants.parsons_prime_power_sq (q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1 := by
  sorry

/--
Parsons [Pa75, Theorem 1] proved that $R(C_4, S_{q^2 + 1}) = q^2 + q + 2$ when $q = 1$ or $q$ is
a prime power. The paper omits the details of the upper bound for $q = 5$.
-/
@[category research solved, AMS 5]
theorem erdos_552.variants.parsons_prime_power_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))) = q ^ 2 + q + 2 := by
  sorry

-- TODO: Add variants of the problem.

end Erdos552
