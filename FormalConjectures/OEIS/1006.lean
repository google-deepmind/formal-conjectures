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
# Motzkin numbers

The Motzkin number $a(n)$ is the number of ways of drawing any number of nonintersecting chords
joining $n$ labeled points on a circle. The sequence satisfies $a(0) = a(1) = 1$ and
$$a(n+2) = a(n+1) + \sum_{i+j=n} a(i) a(j),$$
so its generating function $A(x)$ satisfies $A(x) = 1 + x A(x) + x^2 A(x)^2$.

*References:*
- [A001006](https://oeis.org/A001006)
- [Bu17] R. Burns, *Structure and asymptotics for Motzkin numbers modulo primes using automata*,
  [arXiv:1703.00826](https://arxiv.org/abs/1703.00826), 2017.
- [Ko24] N. Kohen, *Density and Symmetry in the Generalized Motzkin Numbers mod $p$*,
  [arXiv:2411.03681](https://arxiv.org/abs/2411.03681), 2024.
-/

@[expose] public section

namespace OeisA1006

/-- The Motzkin numbers: $a(0) = a(1) = 1$ and $a(n+2) = a(n+1) + \sum_{i=0}^{n} a(i) a(n-i)$. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => a (n + 1) + ∑ i : Fin (n + 1), a i * a (n - i)

@[category test, AMS 5]
theorem a_0 : a 0 = 1 := by
  simp [a]

@[category test, AMS 5]
theorem a_1 : a 1 = 1 := by
  simp [a]

@[category test, AMS 5]
theorem a_2 : a 2 = 2 := by
  simp [a]

@[category test, AMS 5]
theorem a_3 : a 3 = 4 := by
  simp [a, Fin.sum_univ_succ]

@[category test, AMS 5]
theorem a_4 : a 4 = 9 := by
  simp [a, Fin.sum_univ_succ]

/-- $M$ satisfies the recurrence of the Motzkin numbers, the coefficient form of
$A(x) = 1 + x A(x) + x^2 A(x)^2$: $M(0) = M(1) = 1$ and
$M(n+2) = M(n+1) + \sum_{i+j=n} M(i) M(j)$. -/
def IsMotzkin (M : ℕ → ℕ) : Prop :=
  M 0 = 1 ∧ M 1 = 1 ∧
    ∀ n, M (n + 2) = M (n + 1) + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, M x.1 * M x.2

@[category test, AMS 5]
theorem isMotzkin_a : IsMotzkin a := by
  refine ⟨by simp [a], by simp [a], fun n ↦ ?_⟩
  rw [a, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * a j),
    Fin.sum_univ_eq_sum_range (fun i ↦ a i * a (n - i))]

/--
"Conjecture: If p is a prime of the form 6m+1 (A002476), then a(p-2) is divisible by p."
- Serge Batalov, Feb 08 2022.

"The result is contained in Tables 4 and 5 of the paper [Bu17], which show that a(p-2) == 0
(mod p) when p == 1 (mod 6) and a(p-2) == -1 (mod p) when p == -1 (mod 6). ... Proposition 6 of
the paper [Ko24] states that a prime p divides a(p-2) if and only if p = (1 mod 3)."
- Rob Burns, Nov 11 2024.

The statement below asserts this for every sequence $M$ with the recurrence of $a$: for every
prime $p$, $p \mid M(p-2)$ if and only if $p \equiv 1 \pmod 3$, and $M(p-2) \equiv -1 \pmod p$
if $p \equiv 5 \pmod 6$. It also asserts that such a sequence exists.

Proved by Burns [Bu17] and Kohen [Ko24]. The formal proof is by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000012"]
theorem prime_dvd_iff :
    (∃ M, IsMotzkin M) ∧ ∀ M, IsMotzkin M → ∀ p : ℕ, p.Prime →
      (p ∣ M (p - 2) ↔ p % 3 = 1) ∧ (p % 6 = 5 → (M (p - 2) : ZMod p) = -1) := by
  sorry

end OeisA1006

end
