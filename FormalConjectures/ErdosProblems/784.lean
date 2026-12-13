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
# Erdős Problem 784

*References:*
- [erdosproblems.com/784](https://www.erdosproblems.com/784)
- [Er72] Erdős, Paul, *Extremal problems in number theory*. Proceedings of the 1972 Number Theory
  Conference (Univ. Colorado, Boulder, Colo.) (1972), 80-86. The problem is in §VI, pp. 84–85.
- [Er73] Erdős, P., *Problems and results on combinatorial number theory*. A survey of
  combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo., 1971)
  (1973), 117-138. The problem is in §14.1, p. 135.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [ErRu80] Erdős, P. and Ruzsa, I. Z., *On the small sieve. I. Sifting by primes*. J. Number Theory
  (1980), 385--394.
- [Ru82] Ruzsa, Imre Z., *On the small sieve. {II}. Sifting by composite numbers*. J. Number Theory
  (1982), 260--268.
- [Sa98] Saias, Eric, *Applications des entiers \`a{} diviseurs denses*. Acta Arith. (1998), 225--240.
- [ScSz59] Schinzel, A. and Szekeres, G., *Sur un probl\`{e}me de M. Paul Erdős*. Acta Sci. Math.
  (Szeged) (1959), 221-229.
- [We25] Weingartner, Andreas, *The Schinzel-Szekeres function*. Res. Number Theory (2025), Paper
  No. 63, 32.
-/

@[expose] public section

open Filter Asymptotics Real Finset

namespace Erdos784

/--
$H_C(x)$ is the minimum of $\#\{ m\leq x : a\nmid m\textrm{ for all }a\in A\}$ as $A$ ranges over
all subsets of $\{2,\ldots,\lfloor x\rfloor\}$ with $\sum_{n\in A}\frac{1}{n}\leq C$.

For $C\geq 0$ the empty set is admissible, so this is the minimum of a nonempty set of natural
numbers. (If $C<0$ there are no admissible sets and `sInf` returns $0$.)
-/
noncomputable def H (C : ℝ) (x : ℕ) : ℕ :=
  sInf {(avoidsDivisors A x).card | (A : Finset ℕ) (_ : A ⊆ Finset.Icc 2 x)
    (_ : A.reciprocalSum ≤ C)}

/--
The bound asked in the boxed problem: some $c=c(C)>0$ such that
$H_C(x)\gg x/(\log x)^c$ for all sufficiently large $x$.
-/
def BoundHolds (C : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    K * (x : ℝ) / (log x) ^ c ≤ H C x

/--
Let $0 < C \le 1$. With $1$ excluded from the sieve, there exists $c = c(C) > 0$ such that
$H_C(x) \gg x/(\log x)^c$ for all sufficiently large $x$.

Here $H_C(x)$ is the minimum of
$\#\{m \le x : a \nmid m \text{ for all } a \in A\}$
as $A$ ranges over subsets of $\{2, \ldots, \lfloor x \rfloor\}$ with
$\sum_{n \in A} 1/n \le C$. This lower bound is `BoundHolds`.

The boxed text on erdosproblems.com/784 quantifies over $A \subseteq [1, x]$. Under that
literal reading the answer is no for every $C \ge 1$, since $A = \{1\}$ has reciprocal sum $1$
and sieves out every $m \le x$ (`erdos_784.variants.sieving_by_one`). The same page says
$1 \notin A$ is the intended hypothesis, and defines $H_C$ by excluding $1$.

For $0 < C < 1$ the union bound $(1 - C)x$ is enough. For $C = 1$,
$H_1(x) \asymp x/\log x$ (Ruzsa's lower bound, Saias's upper bound; also the case $z = 1$ of
Weingartner, Theorem 5).

Erdős stated the claim as a conjecture for every bound $T$, including $T > 1$, in
[Er72, §VI, pp. 84–85] (strict inequality $\sum 1/a_i < T$) and as a question in
[Er73, §14.1, p. 135] (strict inequality $\sum 1/a_i < c_1$). The formal statement follows
the $H_C$ convention of erdosproblems.com/784: non-strict reciprocal sum, and $1$ excluded.
The case $C > 1$ is `erdos_784.parts.ii`.
-/
@[category research solved, question, AMS 11]
theorem erdos_784.parts.i (C : ℝ) (hC : 0 < C) (hC1 : C ≤ 1) : BoundHolds C := by
  sorry

/--
Let $C > 1$. There is no $c > 0$ such that $H_C(x) \gg x/(\log x)^c$.

Ruzsa answered this question in the negative. (In [Er80] Erdős states that Ruzsa's
construction shows his 'intuition completely misled' him.) In fact
$H_C(x) = x^{e^{1-C}+o(1)}$.
Weingartner [We25] proved, for any fixed $C > 1$,
$$H_C(x) \asymp \frac{x^{e^{1-C}}}{\log x},$$
which is $o\bigl(x/(\log x)^c\bigr)$ for every $c > 0$.
-/
@[category research solved, question, AMS 11]
theorem erdos_784.parts.ii (C : ℝ) (hC : 1 < C) : ¬ BoundHolds C := by
  sorry

/--
For $C=1$ it is known that
$$H_1(x)\asymp \frac{x}{\log x}.$$
The lower bound is due to Ruzsa [Ru82], and the upper bound is due to Saias [Sa98].
-/
@[category research solved, AMS 11]
theorem erdos_784.variants.C_eq_one :
    (fun x : ℕ ↦ (H 1 x : ℝ)) =Θ[atTop] (fun x : ℕ ↦ (x : ℝ) / log x) := by
  sorry

/--
For fixed $C>1$ Ruzsa answered this question in the negative. (In [Er80] Erdős states that Ruzsa's
construction shows his 'intuition completely misled' him.) In fact
$$H_C(x)=x^{e^{1-C}+o(1)}.$$
This was improved by Weingartner [We25] who proved (for any fixed $C>1$)
$$H_C(x)\asymp \frac{x^{e^{1-C}}}{\log x}.$$
-/
@[category research solved, AMS 11]
theorem erdos_784.variants.weingartner (C : ℝ) (hC : 1 < C) :
    (fun x : ℕ ↦ (H C x : ℝ)) =Θ[atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ exp (1 - C) / log x) := by
  sorry

/--
On the other hand, if $A$ is restricted to sets of primes then Erdős and Ruzsa [ErRu80] proved that
there are always $\gg_C x$ many $n\leq x$ not divisible by any $p\in A$.
-/
@[category research solved, AMS 11]
theorem erdos_784.variants.primes (C : ℝ) (hC : 0 < C) :
    ∃ K > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 x → (∀ p ∈ A, p.Prime) → A.reciprocalSum ≤ C →
        K * (x : ℝ) ≤ (avoidsDivisors A x).card := by
  sorry

/--
jif also notes that a lower bound of $(1-C)x$ is trivial by the union bound if $0<C<1$.
-/
@[category textbook, AMS 11]
theorem erdos_784.variants.union_bound (C : ℝ) (hC : 0 < C) (_hC1 : C < 1) :
    ∀ᶠ x : ℕ in atTop, (1 - C) * x ≤ H C x := by
  refine Eventually.of_forall fun x ↦ ?_
  have hne : Set.Nonempty
      {(avoidsDivisors A x).card | (A : Finset ℕ) (_ : A ⊆ Icc 2 x)
        (_ : A.reciprocalSum ≤ C)} :=
    ⟨x, ∅, empty_subset _, by simpa [reciprocalSum] using hC.le, card_avoidsDivisors_empty x⟩
  have hbound : ∀ n ∈ {(avoidsDivisors A x).card | (A : Finset ℕ) (_ : A ⊆ Icc 2 x)
      (_ : A.reciprocalSum ≤ C)}, (1 - C) * (x : ℝ) ≤ n := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨A, -, hsum, rfl⟩ := hn
    exact le_card_avoidsDivisors_of_reciprocalSum_le A x hsum
  exact hbound _ (Nat.sInf_mem hne)

/-- Sieving by `{1}` empties `{1, …, x}`; this motivates excluding `1` from admissible `A` in `H`. -/
@[category test, AMS 11]
theorem erdos_784.variants.sieving_by_one (x : ℕ) :
    avoidsDivisors ({1} : Finset ℕ) x = ∅ :=
  avoidsDivisors_eq_empty_of_one_mem (by simp) x

end Erdos784
