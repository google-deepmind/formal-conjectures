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
# Collatz conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)
* [erdosproblems.com/1135](https://www.erdosproblems.com/1135)
* [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
* [La10] Lagarias, Jeffrey C., The {$3x+1$} problem: an overview. (2010), 3--29.
* [La16] Lagarias, Jeffrey C., Erdős, Klarner, and the {$3x+1$} problem. Amer. Math. Monthly
  (2016), 753--776.
* [La85] Lagarias, Jeffrey C., The {$3x+1$} problem and its generalizations. Amer. Math. Monthly
  (1985), 3--23.
* [Ba25] Bařina, David, Improved verification limit for the convergence of the Collatz
  conjecture. J. Supercomput. **81** (2025), 810.
  [DOI](https://doi.org/10.1007/s11227-025-07337-0)
* [El93] Eliahou, Shalom, The {$3x+1$} problem: new lower bounds on nontrivial cycle lengths.
  Discrete Math. **118** (1993), 45--56.
* [He23] Hercher, Christian, There are no Collatz $m$-cycles with $m \le 91$. J. Integer Seq.
  **26** (2023), Article 23.3.5.
* [Rh87] Rhin, Georges, Approximants de Padé et mesures d'irrationalité de $\log 2$, $\log 3$ et
  $\log(2/3)$. Séminaire de Théorie des Nombres, Paris 1985–86, Progr. Math. **71**, Birkhäuser
  (1987), 153--164.
* [Wa26] Wang, Xinjun, Non-existence of Collatz $m$-cycles for $m \le 95$. Zenodo (2026).
  [DOI](https://doi.org/10.5281/zenodo.21017296)
* [Ma26] Mazur, Lech, Explicit positive-density Collatz convergence in logarithmic time.
  Manuscript, version 2.1 (2026).
  [PDF](https://proofatlas.ai/papers/positive-density-log-time-collatz/Mazur_Explicit_Positive_Density_Collatz_Convergence_in_Logarithmic_Time_v2.pdf)
* [Sh26] Shaik, Idris Ali, Positive density of Collatz convergence at every rate above
  $3/\log(4/3)$. Preprint (2026). [DOI](https://doi.org/10.5281/zenodo.22871622)
* [Lau26] Lau, Kenny, Explicit positive lower density for the Collatz Conjecture.
  Preprint (2026). [hexagon:2610.00249](https://hexagonmath.org/2610.00249)
* [Da26] Davis, Cinna, Quantitative refinements of explicit positive lower density for Collatz
  convergence. Notes (2026).
  [GitHub](https://github.com/1337isnot1337/collatz/blob/4cb67ce4ef9c614cda1f5d560f67f852877a957f/research/lau-density-constants.md)
* [Ban26] Banthia, Rahil, Explicit positive density for Collatz convergence at
  $1/2^{2^{2^{116}}}$. Lean formalization (2026).
  [GitHub](https://github.com/anotb/collatz-density-116)
* [Ban26b] Banthia, Rahil, Collatz density by additive routing. Lean formalization (2026).
  [GitHub](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502)
-/

@[expose] public section

namespace CollatzConjecture

/--
Consider the following operation on the natural numbers:
If the number is even, divide it by two.
If the number is odd, triple it and add one.
-/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/--
Now form a sequence beginning with any positive integer, where each subsequent term is obtained
by applying the operation defined above to the previous term.
The **Collatz conjecture** states that for any positive integer $n$, there exists a natural number
$m$ such that the $m$-th term of the sequence is 1.
-/
@[category research open, AMS 11 37]
theorem collatz_conjecture (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 := by
  sorry

/--
Bařina (2025) [Ba25] computationally verified that every positive integer $n \le 2^{71}$
eventually reaches $1$ under iteration of `collatzStep`.
-/
@[category research solved, AMS 11 37]
theorem collatz_conjecture_of_le_two_pow_71 (n : ℕ) (hn : 0 < n) (hle : n ≤ 2 ^ 71) :
    ∃ k : ℕ, (collatzStep^[k]) n = 1 := by
  sorry

/--
Conditional on Bařina's $2^{71}$ verification, every positive integer $n > 0$ whose trajectory
has not yet reached $1$ passes through some iterate strictly exceeding $2^{71}$.
-/
@[category research solved, AMS 11 37]
theorem two_pow_71_lt_iterate
    (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ∃ s, (collatzStep^[s]) k = 1)
    {n : ℕ} (hn : 0 < n) (h1 : ∀ s, (collatzStep^[s]) n ≠ 1) :
    ∃ t, 2 ^ 71 < (collatzStep^[t]) n := by
  by_contra! h
  obtain ⟨s, hs⟩ := hB n hn (h 0)
  exact h1 s hs

open Finset in
/--
For $c \ge 0$, `HasLogTimeDensity c` says that for every $N$, at least $\lfloor cN \rfloor$ of
the $n < N$ reach $1$ within $\lfloor 10.46 \log n \rfloor$ steps of `collatzStep`. Since $0$
never reaches $1$, only positive $n$ are counted.
-/
def HasLogTimeDensity (c : ℚ) : Prop :=
  ∀ N : ℕ, ⌊c * N⌋₊ ≤
    #{n ∈ range N | ∃ m ≤ ⌊(10.46 : ℝ) * Real.log (n : ℕ)⌋₊, collatzStep^[m] n = 1}

/-- `HasLogTimeDensity 1` fails, since $0$ never reaches $1$. -/
@[category test, AMS 11 37]
theorem not_hasLogTimeDensity_one : ¬ HasLogTimeDensity 1 := by
  intro h
  have h0 (m : ℕ) : collatzStep^[m] 0 = 0 := Function.iterate_fixed (by decide) m
  simpa [h0, Finset.filter_singleton] using h 1

/--
Mazur (2026) [Ma26]: a positive proportion of the positive integers reach $1$ in
logarithmically many steps. There is a $c > 0$ such that for every $N$, at least
$\lfloor cN \rfloor$ of the $n < N$ reach $1$ within $\lfloor 10.46 \log n \rfloor$ steps of
`collatzStep`. Mazur gives an explicit $c$ and an explicit threshold $N_0$ and proves the bound
for $N \ge N_0$; a smaller $c$ makes it hold for every $N$. Shaik (2026) [Sh26] proved positive
lower density for every rate above $3/\log(4/3) \approx 10.428$.
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000013"]
theorem exists_pos_hasLogTimeDensity : ∃ c > 0, HasLogTimeDensity c := by
  sorry

/--
Lau (2026) [Lau26, Corollary 1.2] proved the bound for every $N$ with
$c = 1/2^{2^{2^{163}}}$. Lau counts odd $n$ and also bounds the number of accelerated steps;
this is the ordinary-step consequence.
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000043"]
theorem hasLogTimeDensity_163 : HasLogTimeDensity (1 / 2 ^ 2 ^ 2 ^ 163) := by
  sorry

/--
Banthia (2026) [Ban26] raised the constant in `hasLogTimeDensity_163` to
$1/2^{2^{2^{116}}}$, with a Lean proof. Lau's argument is run at fixed binary time, which lowers
its 3-adic conductor, and the one-step seed is replaced by the multi-step seed of
Davis (2026) [Da26, §7].
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000043"]
theorem hasLogTimeDensity_116 : HasLogTimeDensity (1 / 2 ^ 2 ^ 2 ^ 116) := by
  sorry

/--
Banthia (2026) [Ban26b] improved the constant in `hasLogTimeDensity_116` to $1/2^{2^{2560}}$,
with a Lean proof. The proof counts odd $n$ in $(N/5, N)$ and also bounds the number of
accelerated steps; this is the ordinary-step consequence. The seed for the fixed binary time
argument is found by additive routing: blocks of $62$ inverse steps give translations whose
difference set covers the residues modulo $3^q$, and the Plünnecke–Ruzsa inequality controls
the growth of the reachable classes.
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000034"]
theorem hasLogTimeDensity_two_pow_two_pow_2560 : HasLogTimeDensity (1 / 2 ^ 2 ^ 2560) := by
  sorry

/--
The shortcut Collatz map $T(n)$, sending even $n$ to $n / 2$ and odd $n$ to $(3n + 1) / 2$.
-/
def collatzShortcut (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/--
Eliahou (1993) [El93] and Bařina (2025) [Ba25]: any non-trivial cycle of the shortcut Collatz
map `collatzShortcut` has period at least $217976794617$ (applying Eliahou's continued-fraction
method at Bařina's $2^{71}$ verification bound).
-/
@[category research solved, AMS 11 37]
theorem le_period_collatzShortcut (n : ℕ) (hn : 2 < n) (p : ℕ) (hp : 0 < p)
    (hcycle : (collatzShortcut^[p]) n = n) : 217976794617 ≤ p := by
  sorry

/--
A positive integer $n$ lies on a Collatz $m$-cycle if the orbit of $n$ under `collatzShortcut` is
periodic with some positive period $p$ containing $p$ distinct elements and exactly $m$ local minima.
-/
def IsMCycle (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p > 0, collatzShortcut^[p] n = n ∧
    ((List.range p).map (collatzShortcut^[·] n)).Nodup ∧
    ((Finset.range p).filter fun i =>
      collatzShortcut^[i + 1] n < collatzShortcut^[i] n ∧
      collatzShortcut^[i + 1] n < collatzShortcut^[i + 2] n).card = m

/-- Every point on a Collatz $m$-cycle is strictly positive. -/
@[category API, AMS 11 37]
theorem IsMCycle.ne_zero {m n : ℕ} (h : IsMCycle m n) : n ≠ 0 :=
  ne_of_gt h.1

/-- The trivial cycle $1 \to 2 \to 1$ is a $1$-cycle through $1$. -/
@[category test, AMS 11 37]
theorem isMCycle_one_one : IsMCycle 1 1 := ⟨by decide, 2, by decide⟩

/-- The trivial cycle $1 \to 2 \to 1$ is a $1$-cycle through $2$. -/
@[category test, AMS 11 37]
theorem isMCycle_one_two : IsMCycle 1 2 := ⟨by decide, 2, by decide⟩

/--
Effective linear-form bound for $\log_2 3$ proved from Mathlib alone in the linked development,
replacing Rhin's (1987) [Rh87] effective irrationality measure in the Collatz $m$-cycle argument:
for $K \ge 2438425051595107335801557824$, the linear form $(K + L)\log 2 - K\log 3$ cannot lie
strictly between $0$ and $100 \cdot 2^{1 - K / 2^{68}}$.
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-15-000008"]
theorem diophantine_terminal (K L : ℕ) (hK : 2438425051595107335801557824 ≤ K)
    (h0 : 0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3)
    (h1 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 <
      100 * (2 : ℝ) ^ (1 - (K : ℝ) / 2 ^ 68)) :
    False := by
  sorry

/--
Hercher (2023) [He23]: conditional on Bařina's $2^{71}$ verification, there is no non-trivial
Collatz $m$-cycle with $m \le 91$.
-/
@[category research solved, AMS 11 37,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-15-000008"]
theorem not_isMCycle_of_le_91_of_barina
    (hB : ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ∃ s, (collatzStep^[s]) k = 1)
    (m : ℕ) (hm : m ≤ 91) (n : ℕ) (hn : 2 < n) :
    ¬ IsMCycle m n := by
  sorry

/--
It is open whether a non-trivial Collatz $101$-cycle exists (for $m \le 91$, see Hercher (2023)
[He23] and `not_isMCycle_of_le_91_of_barina`; for $m \le 95$, see Wang (2026) [Wa26]).
-/
@[category research open, AMS 11 37]
theorem not_isMCycle_101 (n : ℕ) (hn : 2 < n) : ¬ IsMCycle 101 n := by
  sorry

/--
The cycle-free half of the Collatz conjecture: there are no non-trivial Collatz $m$-cycles for any
$m \ge 1$.
-/
@[category research open, AMS 11 37]
theorem no_nontrivial_collatz_cycles (m n : ℕ) (hn : 2 < n) : ¬ IsMCycle m n := by
  sorry

end CollatzConjecture
