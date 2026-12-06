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
# Higher-order Carmichael numbers

Howe defines a *Carmichael number of order $m$* to be a positive composite integer $n$ such
that $x \mapsto x^n$ defines an endomorphism of every $\mathbb{Z}/n\mathbb{Z}$-algebra that can
be generated as a $\mathbb{Z}/n\mathbb{Z}$-module by $m$ elements. The Carmichael numbers of
order $1$ are the usual Carmichael numbers. Howe's Theorem 1 generalises Korselt's criterion:
a composite $n$ is a Carmichael number of order $m$ if and only if $n$ is squarefree and, for
every prime $p \mid n$ and every $1 \le r \le m$, there is an $i \ge 0$ with
$n \equiv p^i \pmod{p^r - 1}$. We take this criterion as the definition.

Howe calls $n$ a *rigid* Carmichael number of order $m$ if $n \equiv 1 \pmod{p^r - 1}$ for
every prime $p \mid n$ and every $1 \le r \le m$. In §6 he proves that a positive composite $n$
is rigid if and only if $x \mapsto x^n$ is the identity on every finite étale
$\mathbb{Z}/n\mathbb{Z}$-algebra that can be generated as a module by $m$ elements.

For $m = 2$ the criterion reads: $n \equiv 1$ or $n \equiv p \pmod{p^2 - 1}$ for every prime
$p \mid n$. The smallest Carmichael number of order $2$ is
$443372888629441 = 17 \cdot 31 \cdot 41 \cdot 43 \cdot 89 \cdot 97 \cdot 167 \cdot 331$, which
is rigid; the list of those below $10^{30}$ is complete (A175531).

*References:*
- [arxiv/math.9812089](https://arxiv.org/abs/math/9812089)
  **Higher-order Carmichael numbers** by *Everett W. Howe* (preprint, 1998)
- [Howe00] E. W. Howe, "Higher-order Carmichael numbers,"
  [*Math. Comp.* **69** (2000), 1711–1719](https://doi.org/10.1090/S0025-5718-00-01225-4).
  The published version; theorem and section numbers and quotations in this file refer to it.
- [A175531](https://oeis.org/A175531)
-/

@[expose] public section

namespace Arxiv.«math.9812089»

/-- $n$ is a Carmichael number of order $m$, by Howe's criterion: $n$ is squarefree and
composite, and for every prime $p \mid n$ and every $1 \le r \le m$ there is an $i$ with
$n \equiv p^i \pmod{p^r - 1}$. -/
def IsCarmichaelOfOrder (m n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, ∀ r ∈ Finset.Icc 1 m, ∃ i, n ≡ p ^ i [MOD p ^ r - 1]

/-- $n$ is a rigid Carmichael number of order $m$: $n$ is squarefree and composite, and
$n \equiv 1 \pmod{p^r - 1}$ for every prime $p \mid n$ and every $1 \le r \le m$. -/
def IsRigidCarmichaelOfOrder (m n : ℕ) : Prop :=
  Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
    ∀ p ∈ n.primeFactors, ∀ r ∈ Finset.Icc 1 m, n ≡ 1 [MOD p ^ r - 1]

@[category API, AMS 11]
theorem IsRigidCarmichaelOfOrder.isCarmichaelOfOrder {m n : ℕ}
    (h : IsRigidCarmichaelOfOrder m n) : IsCarmichaelOfOrder m n :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp r hr => ⟨0, by simpa using h.2.2.2 p hp r hr⟩⟩

/-- Every power of $p$ is $1$ or $p$ modulo $p^2 - 1$. -/
@[category API, AMS 11]
theorem pow_modEq_one_or_self {p : ℕ} (hp : 0 < p) (i : ℕ) :
    p ^ i ≡ 1 [MOD p ^ 2 - 1] ∨ p ^ i ≡ p [MOD p ^ 2 - 1] := by
  have h2 : p ^ 2 ≡ 1 [MOD p ^ 2 - 1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp)).mpr dvd_rfl |>.symm
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · left
    simpa [pow_mul] using h2.pow k
  · right
    simpa [pow_succ, pow_mul] using (h2.pow k).mul_right p

/-- Howe's criterion at $m = 2$: $n \equiv 1$ or $n \equiv p \pmod{p^2 - 1}$ for every prime
$p \mid n$. -/
@[category API, AMS 11]
theorem isCarmichaelOfOrder_two_iff {n : ℕ} :
    IsCarmichaelOfOrder 2 n ↔ Squarefree n ∧ 1 < n ∧ ¬ n.Prime ∧
      ∀ p ∈ n.primeFactors, n ≡ 1 [MOD p ^ 2 - 1] ∨ n ≡ p [MOD p ^ 2 - 1] := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hdvd : p - 1 ∣ p ^ 2 - 1 := by
    simpa using Nat.sub_one_dvd_pow_sub_one p 2
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 2 (by simp)
    rcases pow_modEq_one_or_self hp1 i with h1 | h1
    · exact Or.inl (hi.trans h1)
    · exact Or.inr (hi.trans h1)
  · intro h r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    interval_cases r
    · refine ⟨0, ?_⟩
      have hp : p ≡ 1 [MOD p - 1] := (Nat.modEq_iff_dvd' hp1).mpr dvd_rfl |>.symm
      rcases h with h | h
      · simpa using Nat.ModEq.of_dvd hdvd h
      · simpa using (Nat.ModEq.of_dvd hdvd h).trans hp
    · rcases h with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩

/-- The smallest Carmichael number of order $2$ is rigid. -/
@[category test, AMS 11]
theorem isRigidCarmichaelOfOrder_two_443372888629441 :
    IsRigidCarmichaelOfOrder 2 443372888629441 := by
  have hl : Nat.primeFactorsList 443372888629441 = [17, 31, 41, 43, 89, 97, 167, 331] := by
    simp
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num), hl]; decide
  · rw [← Nat.toFinset_factors, hl]; decide

/-- $561 = 3 \cdot 11 \cdot 17$ is a Carmichael number but not one of order $2$:
$561 \equiv 81 \pmod{120}$. -/
@[category test, AMS 11]
theorem not_isCarmichaelOfOrder_two_561 : ¬ IsCarmichaelOfOrder 2 561 := by
  rw [isCarmichaelOfOrder_two_iff]
  rintro ⟨-, -, -, h⟩
  have := h 11 (by rw [← Nat.toFinset_factors]; simp)
  simp [Nat.ModEq] at this

/--
"Theorem 1 allows us to formulate a heuristic argument (based on an argument of Erdős for the
usual Carmichael numbers, and similar to an argument of Pomerance for the Baillie-PSW
pseudoprimes) that indicates that for every $m$ there should be infinitely many Carmichael
numbers of order $m$." - [Howe00], §1, with citation markers removed

"We would like to replace the heuristic arguments of this paper with actual proofs, but that
seems to be difficult; we have been unable to adapt the argument of Alford, Granville, and
Pomerance for the infinitude of the usual Carmichael numbers to the case of higher-order
Carmichael numbers." - [Howe00], §1, p. 1712, with the citation marker removed

The Carmichael numbers of order $1$ are the usual Carmichael numbers, whose infinitude is the
theorem of Alford, Granville and Pomerance (1994); hence $m \ge 2$ here. Their proof takes primes
$p = dk + 1$ with $d \mid L$ and one common cofactor $k$, so that $p - 1 \mid kL$, rather than
$p = d + 1$ with $d \mid L$; it constrains only the one shift $p - 1$. For $m \ge 2$ the
shifts $p^r - 1$ with $r \ge 2$ must be controlled as well, which is where Howe could not adapt
their argument.
-/
@[category research open, AMS 11]
theorem infinite_carmichaelOfOrder (m : ℕ) (hm : 2 ≤ m) :
    {n | IsCarmichaelOfOrder m n}.Infinite := by
  sorry

/--
The case $m = 2$ of `infinite_carmichaelOfOrder`: there are infinitely many Carmichael numbers
of order $2$ (the terms of A175531). See [Howe00], §1.
-/
@[category research open, AMS 11]
theorem infinite_carmichaelOfOrder_two : {n | IsCarmichaelOfOrder 2 n}.Infinite := by
  sorry

/--
There are infinitely many rigid Carmichael numbers of order $2$. Howe's heuristic produces rigid
numbers ([Howe00], §1), and this statement implies `infinite_carmichaelOfOrder_two`.

Under the Halberstam–Richert sieve bound and Davenport's GRH bound for character sums, it has
been reduced in Lean to a lower bound for the character deficit of one class of Dirichlet
characters modulo $\operatorname{lcm}(1, \dots, z)$ (`Deficit3OnClassC` in
https://github.com/pudepiedj/carmichael-order2-infinitude).
-/
@[category research open, AMS 11]
theorem infinite_rigidCarmichaelOfOrder_two :
    {n | IsRigidCarmichaelOfOrder 2 n}.Infinite := by
  sorry

end Arxiv.«math.9812089»
