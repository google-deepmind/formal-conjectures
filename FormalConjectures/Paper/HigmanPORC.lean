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
# Higman's PORC Conjecture

In finite group theory, **Higman's PORC conjecture** [Hi60] asserts that for every fixed
$n \in \mathbb{N}$, the number $f(p^n)$ of isomorphism classes of groups of order $p^n$, viewed
as a function of the prime $p$, is **PORC** (*polynomial on residue classes*): there exist a
positive integer modulus $N$ and rational polynomials $g_0, \dots, g_{N-1} \in \mathbb{Q}[X]$
such that $f(p^n) = g_{p \bmod N}(p)$ for every prime $p$.

Note that requiring this for all primes $p$ is equivalent to requiring it for all sufficiently
large primes $p$, because any finite set of exceptional primes can be absorbed into the modulus
$N$ (making each exceptional prime the unique prime in its residue class modulo $N$).

Higman's PORC conjecture has been proved for all $n \le 7$ [NOVL04] (for instance,
$f(p) = 1$, $f(p^2) = 2$, $f(p^3) = 5$, and $f(p^4) = 15$ for $p \ge 3$). It remains open for
all $n \ge 8$; du Sautoy and Vaughan-Lee [dSVL12] gave evidence suggesting that the conjecture
may fail for $n = 9$ or $n = 10$.

*References:*
- [Hi60] G. Higman, *Enumerating $p$-groups. I: Inequalities*, Proc. London Math. Soc. (3) 10
  (1960), 24–30; *Enumerating $p$-groups. II: Problems whose solution is PORC*, Proc. London
  Math. Soc. (3) 10 (1960), 566–582.
- [NOVL04] M. F. Newman, E. A. O'Brien, and M. R. Vaughan-Lee, *Groups and nilpotent Lie rings
  whose order is the sixth power of a prime*, J. Algebra 278 (2004), 383–401; and *Presentations
  for the groups of order $p^7$*, J. Algebra 292 (2005), 372–382.
- [dSVL12] M. du Sautoy and M. Vaughan-Lee, *Non-PORC behaviour of a class of descendant
  $p$-groups*, J. Algebra 361 (2012), 287–312.
- [VL18] M. Vaughan-Lee, *Graham Higman's PORC theorem*,
  [arXiv:1808.04145](https://arxiv.org/abs/1808.04145).
- [Groupprops](https://groupprops.subwiki.org/wiki/Higman%27s_PORC_conjecture).
-/

@[expose] public section

namespace HigmanPORC

/--
**Higman's PORC conjecture** [Hi60]:
For every fixed $n \in \mathbb{N}$, the number $f(p^n)$ of isomorphism classes of groups of
order $p^n$ is a PORC function of the prime $p$.
-/
@[category research open, AMS 20]
theorem higman_porc_conjecture (n : ℕ) :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ n)) := by
  sorry

/--
Higman's PORC conjecture holds for $n = 0$.
-/
@[category test, AMS 20]
theorem higman_porc_conjecture_zero :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ 0)) := by
  refine ⟨1, Nat.one_pos, fun _ => 1, fun p _ => ?_⟩
  simp [numGroupsOfOrder_one]

/--
Higman's PORC conjecture holds for $n = 1$.
-/
@[category test, AMS 20]
theorem higman_porc_conjecture_one :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ 1)) := by
  refine ⟨1, Nat.one_pos, fun _ => 1, fun p hp => ?_⟩
  simp [numGroupsOfOrder_prime hp]

end HigmanPORC
