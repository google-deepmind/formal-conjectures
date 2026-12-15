/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 409

*Reference:* [erdosproblems.com/409](https://www.erdosproblems.com/409)
-/

@[expose] public section

open scoped Topology ArithmeticFunction.sigma Nat
open Filter

namespace Erdos409

def erdos_409.parts.i.answer (n : ℕ) : ℕ := sorry

/--
How many iterations of $n\mapsto\phi(n) + 1$ are needed before a prime is reached?
-/
-- Formalisation note: the sequence of iterates always terminates if `n > 0`
-- since it is strictly decreasing unless the input is prime, at which point
-- it becomes static. See also https://oeis.org/A39651
@[category research open, question value, AMS 11]
theorem erdos_409.parts.i (n : ℕ) (hn : 0 < n) :
    IsLeast { i | (φ · + 1)^[i] n |>.Prime } (erdos_409.parts.i.answer n) := by
  sorry

/-- All divisors of the cofactor are proper divisors of n. -/
@[category textbook, AMS 11]
theorem cofactor_bound {n q : ℕ} (hq : q ∣ n) (hlt : q < n) (hpos : 0 < q) :
    φ n + q ≤ n := by
  have hn : n ≠ 0 := by omega
  have hnot : n ∉ q.divisors := by
    intro h
    exact hlt.not_ge (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors h))
  have hs : insert n q.divisors ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors_self _ hn
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hq, hn⟩
  have hsum : (∑ d ∈ insert n q.divisors, φ d) ≤ ∑ d ∈ n.divisors, φ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  rwa [Finset.sum_insert hnot, Nat.sum_totient, Nat.sum_totient] at hsum

/--
The iteration $n \mapsto \varphi(n)+1$ reaches a prime in at most $4\sqrt{n}$ steps for
every positive $n$. At a composite $n$, the cofactor $q$ of its least prime factor
satisfies $q^2 \ge n$ and the next term is at most $n-q+1$.
-/
@[category textbook, AMS 11]
theorem erdos_409.variants.prime_hit (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, ((φ · + 1)^[i] n).Prime ∧ i^2 ≤ 16 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, hp, by simp⟩
    by_cases h1 : n = 1
    · subst n
      exact ⟨1, by norm_num [Function.iterate_one, Nat.totient_one], by decide⟩
    let q := n / n.minFac
    have hq : n.minFac ≤ q := Nat.minFac_le_div hn hp
    have hfac : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime h1).two_le
    have h2 : 2 ≤ q := hmin.trans hq
    have hlt : q < n := by nlinarith
    have hsq : n ≤ q^2 := by nlinarith
    have hd := cofactor_bound (show q ∣ n from ⟨n.minFac, by rw [mul_comm, hfac]⟩)
      hlt (by omega)
    obtain ⟨i, hi, hbound⟩ := ih (φ n + 1) (by omega) (by omega)
    have hiq : i < 4*q := by
      by_contra! h
      nlinarith [mul_self_le_mul_self (Nat.zero_le _) h]
    refine ⟨i + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hi
    · rw [show (i + 1)^2 = i^2 + 2*i + 1 by ring]
      omega

/-- If $n > 0$, then the iteration $n\mapsto\phi(n) + 1$ necessarily
reaches a prime. -/
@[category test, AMS 11]
theorem erdos_409.variants.termination (n : ℕ) (hn : 0 < n) :
    ∃ i, (φ · + 1)^[i] n |>.Prime := by
  obtain ⟨i, hi, -⟩ := erdos_409.variants.prime_hit n hn
  exact ⟨i, hi⟩

-- Formalisation note: it's possible that solution to `erdos_409.parts.i` needs to be
-- expressed asymptotically. To handle this we include `IsTheta`, `IsBigO`
-- and `IsLittleO` variants below. Since a solution is not known this necessitates
-- the use of an `answer` definition left as `sorry`. Trivial or sub-optimal solutions
-- will therefore exist to the asymptotic formalisations. A true solution to
-- the asymptotic variants should have a degree of optimality or non-triviality to it.
def erdos_409.parts.i.isTheta.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. What is $\Theta(c(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.parts.i.isTheta (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =Θ[atTop] erdos_409.parts.i.isTheta.answer := by
  sorry

def erdos_409.parts.i.isBigO.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = O(g(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.parts.i.isBigO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =O[atTop] erdos_409.parts.i.isBigO.answer := by
  sorry

def erdos_409.parts.i.isLittleO.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\phi(n) + 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = o(g(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.parts.i.isLittleO (c : ℕ → ℕ)
    (h : ∀ n > 0, IsLeast { i | (φ · + 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =o[atTop] erdos_409.parts.i.isLittleO.answer := by
  sorry

/--
Can infinitely many $n$ reach the same prime under the iteration $n\mapsto\phi(n) + 1$?
-/
@[category research open, question, AMS 11]
theorem erdos_409.parts.ii :
    ∃ (p : ℕ) (hp : p.Prime), { n | ∃ i, (φ · + 1)^[i] n = p }.Infinite := by
  sorry

def erdos_409.parts.iii.answer (p : ℕ) : ℝ := sorry

/--
What is the density of $n$ which reach any fixed prime under the iteration $n\mapsto\phi(n) + 1$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.parts.iii (p : ℕ) (h : p.Prime) :
    { n | ∃ i, (φ · + 1)^[i] n = p }.HasDensity (erdos_409.parts.iii.answer p) := by
  sorry

def erdos_409.variants.sigma.answer (n : ℕ) : ℕ := sorry

/--
If the iteration $n\mapsto\sigma(n) - 1$ starting at $n > 1$ reaches a prime, how many
iterations are needed before a prime is reached?
-/
-- Formalisation note: termination of this sequence is not known in general since
-- it is strictly increasing except at primes, so it is assumed as a hypothesis.
@[category research open, question value, AMS 11]
theorem erdos_409.variants.sigma (n : ℕ) (hn : n > 1)
    (hterm : ∃ i, (σ 1 · - 1)^[i] n |>.Prime) :
    IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (erdos_409.variants.sigma.answer n) := by
  sorry

/-- If $n > 1$ then the iteration $n\mapsto\sigma(n) - 1$ necessarily reaches a prime.
Note: this is open — it is not clear that the σ iteration always terminates,
since it is non-decreasing (unlike the φ iteration which is strictly decreasing). -/
@[category research open, AMS 11]
theorem erdos_409.variants.sigma_termination (n : ℕ) (hn : n > 1) :
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime := by
  sorry

-- Formalisation note: See the above formalisation note for the rationale
-- for including asymptotic variants
def erdos_409.variants.sigma_isTheta.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. What is $\Theta(c(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.variants.sigma_isTheta (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =Θ[atTop] erdos_409.variants.sigma_isTheta.answer := by
  sorry

def erdos_409.variants.sigma_isBigO.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = O(g(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.variants.sigma_isBigO (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =O[atTop] erdos_409.variants.sigma_isBigO.answer := by
  sorry

def erdos_409.variants.sigma_isLittleO.answer : ℕ → ℝ := sorry

/--
Let $c(n)$ be the minimum number of iterations of $n\mapsto\sigma(n) - 1$ before a prime
is reached. Find the simplest function $g(n)$ such that $c(n) = o(g(n))$?
-/
@[category research open, question value, AMS 11]
theorem erdos_409.variants.sigma_isLittleO (c : ℕ → ℕ)
    (h : ∀ n > 1, IsLeast { i | (σ 1 · - 1)^[i] n |>.Prime } (c n)) :
    (fun n => (c n : ℝ)) =o[atTop] erdos_409.variants.sigma_isLittleO.answer := by
  sorry

/--
Is it true that iterates of $n\mapsto\sigma(n) - 1$ always reach a prime?
-/
@[category research open, question, AMS 11]
theorem erdos_409.variants.sigma_prime_termination :
    ∀ n > 1, ∃ i, (σ 1 · - 1)^[i] n |>.Prime := by
  sorry

end Erdos409
