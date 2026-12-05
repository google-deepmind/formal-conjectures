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
# Mathoverflow 363032

In an $n$-player cyclic mock duel with marksmanship $p \in (0, 1]$, players $1, 2, \dots, n$ take
turns in cyclic order $1, 2, \dots, n, 1, 2, \dots$ starting from player $1$; on each turn the
active shooter selects one of the other surviving players uniformly at random and removes that
target with probability $p$, continuing until one survivor wins. Let $s(p, n, k)$ be the winning
probability of player $k$ and let $B(n) \in \{1, \dots, n\}$ denote a player maximizing
$k \mapsto s(p, n, k)$. Does $\lim_{n \to \infty} B(n) / n$ exist for any $p$ (and in particular
does $\lim_{n \to \infty} B(n) / n = 0$ at $p = 1$), and is $\lim_{n \to \infty} B(n) = 1$ for
sufficiently small $p > 0$?

The question was posed on June 14, 2020, and edited on June 18, 2020 to clarify uniform random
target selection and add the three-branch cyclic recurrence and numerical plots; a comment by Julian
Rosen noted that the $p = 1$ integer numerator triangle $T(n, k) = (n - 1)!\,s(1, n, k)$ is
[OEIS A071818](https://oeis.org/A071818) (Henry Bottomley, June 7, 2002), while the $p = 1$
maximizing position is [OEIS A336233](https://oeis.org/A336233) (Yancheng Lu, July 13, 2020,
*"Random Josephus Game"*). At $p = 1$, $n \cdot s(1, n, k)$ converges uniformly to a non-constant
Lipschitz $1$-periodic unit-mean profile $\Psi(\ln n - (k - 1) / n)$ with fundamental Fourier mode
at least $1 / 50$, so $n \cdot s(1, n, B(n)) \to \sup \Psi > 1$ and
$\liminf_{n \to \infty} B(n) / n < \limsup_{n \to \infty} B(n) / n$ (refuting convergence of
$B(n) / n$ at $p = 1$ and hence the universal convergence reading over $p \in (0, 1]$, formalized in
`mathoverflow_363032`). Both the existential question (whether $\lim_{n \to \infty} B(n) / n$
exists for some $p \in (0, 1)$) and whether $\lim_{n \to \infty} B(n) = 1$ for sufficiently small
$p > 0$ remain open.

*Reference:* [mathoverflow/363032](https://mathoverflow.net/questions/363032) asked by
[*Eric*](https://mathoverflow.net/users/75935/eric)
-/

@[expose] public section

namespace Mathoverflow363032

open Filter Topology

/-- A state of the `n`-player game: the set of remaining players and the current shooter. -/
abbrev State (n : ℕ) := Finset (Fin n) × Fin n

/-- The next remaining player after `i` in the cyclic order on `Fin n`. -/
def nextShooter {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (A.filter fun j ↦ i < j).Nonempty then (A.filter fun j ↦ i < j).min' h
  else if h' : A.Nonempty then A.min' h' else i

/-- One-turn transition matrix of the `n`-player cyclic random-target duel with marksmanship `p`. -/
noncomputable def step (p : ℝ) (n : ℕ) : Matrix (State n) (State n) ℝ := fun x y ↦
  if x.1.card ≤ 1 ∨ x.2 ∉ x.1 then (if y = x then 1 else 0)
  else
    (1 - p) * (if y = (x.1, nextShooter x.1 x.2) then 1 else 0) +
      ∑ t ∈ x.1.erase x.2,
        p / ((x.1.card : ℝ) - 1) *
          (if y = (x.1.erase t, nextShooter (x.1.erase t) x.2) then 1 else 0)

/-- Absorption winning probability of player `k : Fin n` in the `n`-player game. -/
noncomputable def winProb (p : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  ⨆ t : ℕ, ∑ j : Fin n, (step p n ^ t) (Finset.univ, ⟨0, Fin.pos k⟩) ({k}, j)

/-- Winning probability `s(p, n, k)` of player `k ∈ {1, …, n}` in the `n`-player game. -/
noncomputable def s (p : ℝ) (n k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then winProb p n ⟨k - 1, (Nat.sub_lt h.1 Nat.one_pos).trans_le h.2⟩ else 0

/-- Player `b ∈ {1, …, n}` maximizes winning probability in the `n`-player game. -/
def IsBest (p : ℝ) (n b : ℕ) : Prop :=
  1 ≤ b ∧ b ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → s p n k ≤ s p n b

set_option linter.style.formal_proof_palomar false in
/--
Refutation of the conjunctive universal statement for
[mathoverflow/363032](https://mathoverflow.net/questions/363032): it is false that `B(n) / n`
converges for every `p ∈ (0, 1]` and every maximizer sequence `B(n)` and that `B(n) → 1` for all
sufficiently small `p > 0` (the first conjunct fails at `p = 1`).
-/
@[category research solved, question, AMS 42 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-363032/blob/1f49a96d8002e69a90c200e808f74acee05d515d/Mathoverflow363032.lean#L4927"]
theorem mathoverflow_363032 :
    ¬ ((∀ p : ℝ, 0 < p → p ≤ 1 → ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest p n (B n)) →
          ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / n) atTop (𝓝 L)) ∧
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ B : ℕ → ℕ,
          (∀ n, 1 ≤ n → IsBest p n (B n)) → Tendsto (fun n : ℕ ↦ (B n : ℝ)) atTop (𝓝 1)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Exact uniform log-periodic continuum limit at `p = 1` (governing
[OEIS A071818](https://oeis.org/A071818)): there exists a Lipschitz continuous, `1`-periodic,
nonnegative, unit-mean profile `Ψ : ℝ → ℝ` with fundamental Fourier coefficient of norm at least
`1 / 50` such that `max_{1 ≤ k ≤ n} |n * s(1, n, k) - Ψ(log n - (k - 1) / n)| → 0` as `n → ∞`.
-/
@[category research solved, AMS 42 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-363032/blob/1f49a96d8002e69a90c200e808f74acee05d515d/Mathoverflow363032.lean#L4053"]
theorem mathoverflow_363032.variants.uniform_log_periodic_profile :
    ∃ (Ψ : ℝ → ℝ) (L : ℝ),
      0 < L ∧
      (∀ x y : ℝ, |Ψ x - Ψ y| ≤ L * |x - y|) ∧
      Continuous Ψ ∧
      Function.Periodic Ψ 1 ∧
      (∀ z : ℝ, 0 ≤ Ψ z) ∧
      (∫ z in (0 : ℝ)..1, Ψ z) = 1 ∧
      (1 : ℝ) / 50 ≤
        ‖∫ z in (0 : ℝ)..1, (Ψ z : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))‖ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ k, 1 ≤ k → k ≤ n →
        |(n : ℝ) * s 1 n k - Ψ (Real.log (n : ℝ) - ((k - 1 : ℕ) : ℝ) / (n : ℝ))| < ε) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
At `p = 1`, the maximum scaled winning probability `n * s(1, n, B(n))` converges to a limit
`Mstar > 1` independently of the choice of maximizer sequence `B(n)`.
-/
@[category research solved, AMS 42 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-363032/blob/1f49a96d8002e69a90c200e808f74acee05d515d/Mathoverflow363032.lean#L4748"]
theorem mathoverflow_363032.variants.best_scaled_prob_tendsto :
    ∃ Mstar : ℝ, 1 < Mstar ∧
      ∀ B : ℕ → ℕ, (∀ n, 1 ≤ n → IsBest 1 n (B n)) →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * s 1 n (B n)) atTop (𝓝 Mstar) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Persistent macroscopic oscillation at `p = 1` (and for [OEIS A336233](https://oeis.org/A336233)):
every maximizer sequence `B(n)` satisfies `liminf (B(n) / n) < limsup (B(n) / n)`.
-/
@[category research solved, AMS 42 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-363032/blob/1f49a96d8002e69a90c200e808f74acee05d515d/Mathoverflow363032.lean#L4824"]
theorem mathoverflow_363032.variants.liminf_lt_limsup_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    Filter.liminf (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop <
      Filter.limsup (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
At `p = 1` (including [OEIS A336233](https://oeis.org/A336233)), for every maximizer sequence
`B(n)`, the normalized winning position `B(n) / n` fails to converge as `n → ∞` (in particular
refuting `lim_{n → ∞} B(n) / n = 0`).
-/
@[category research solved, AMS 42 60, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-363032/blob/1f49a96d8002e69a90c200e808f74acee05d515d/Mathoverflow363032.lean#L4906"]
theorem mathoverflow_363032.variants.not_tendsto_best_ratio_one (B : ℕ → ℕ)
    (hB : ∀ n, 1 ≤ n → IsBest 1 n (B n)) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  sorry

end Mathoverflow363032

end
