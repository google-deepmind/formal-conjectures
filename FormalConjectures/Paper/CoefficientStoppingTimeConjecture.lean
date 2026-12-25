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
# Terras's Coefficient Stopping Time Conjecture

Under the shortcut (accelerated) Collatz map $T(n) = n / 2$ for even $n$ and $T(n) = (3n + 1) / 2$
for odd $n$, any $k$-step trajectory starting at $n$ with $q$ odd iterates has multiplicative
scaling coefficient $C_k(n) = 3^q / 2^k$.

The **stopping time** $\sigma(n)$ is the least $k \ge 1$ such that $T^k(n) < n$ (or $\infty$ if no
such $k$ exists), and the **coefficient stopping time** $\tau(n)$ is the least $k \ge 1$ such that
$3^q < 2^k$ (or $\infty$). Because $T^j(n) \ge (3^{q_j} / 2^j) n$, we always have
$\sigma(n) \ge \tau(n)$, and in particular $\tau(n) = \infty$ implies $\sigma(n) = \infty$.

Terras (1976) conjectured that $\sigma(n) = \tau(n)$ for every integer $n \ge 2$ (the restriction
$n \ge 2$ excludes $n = 1$, where $\tau(1) = 2$ since $3^1 < 2^2$ but $T^2(1) = 1$, so
$\sigma(1) = \infty$).

*References:*
- R. Terras, *A stopping time problem on the positive integers*, Acta Arith. **30** (1976),
  241–252.
- J. C. Lagarias, *The $3x + 1$ problem and its generalizations*, Amer. Math. Monthly **92**
  (1985), 3–23.
-/

@[expose] public section

namespace CoefficientStoppingTimeConjecture

/--
The shortcut (accelerated) Collatz map $T(n) = n / 2$ for even $n$ and $T(n) = (3n + 1) / 2$
for odd $n$.
-/
def shortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/--
The number of odd iterates among $T^0(n), T^1(n), \dots, T^{k-1}(n)$.
-/
def oddStepCount (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => shortcutCollatz^[i] n % 2 = 1)).card

/--
$k$ is the **coefficient stopping time** $\tau(n)$ if $k \ge 1$ is the least positive integer
with $3^{\mathrm{oddStepCount}(n, k)} < 2^k$.
-/
def IsCoeffStoppingTime (n k : ℕ) : Prop :=
  1 ≤ k ∧ 3 ^ oddStepCount n k < 2 ^ k ∧
    ∀ j ∈ Finset.Ico 1 k, 2 ^ j ≤ 3 ^ oddStepCount n j

/--
$k$ is the **stopping time** $\sigma(n)$ if $k \ge 1$ is the least positive integer with
$T^k(n) < n$.
-/
def IsStoppingTime (n k : ℕ) : Prop :=
  1 ≤ k ∧ shortcutCollatz^[k] n < n ∧
    ∀ j ∈ Finset.Ico 1 k, n ≤ shortcutCollatz^[j] n

/--
Sanity check for $n = 3$: both the coefficient stopping time and stopping time equal $4$
($3 \to 5 \to 8 \to 4 \to 2$).
-/
@[category test, AMS 11 37]
theorem coeff_and_stopping_time_3 :
    IsCoeffStoppingTime 3 4 ∧ IsStoppingTime 3 4 := by
  unfold IsCoeffStoppingTime IsStoppingTime
  decide +kernel

/--
Sanity check for $n = 27$: both the coefficient stopping time and stopping time equal $59$
($37$ odd steps, $3^{37} < 2^{59}$, and $T^{59}(27) = 23 < 27$).
-/
@[category test, AMS 11 37]
theorem coeff_and_stopping_time_27 :
    IsCoeffStoppingTime 27 59 ∧ IsStoppingTime 27 59 := by
  unfold IsCoeffStoppingTime IsStoppingTime
  decide +kernel

/--
**Terras's Coefficient Stopping Time Conjecture**: for every integer $n \ge 2$, the stopping time
equals the coefficient stopping time ($\sigma(n) = \tau(n)$). Equivalently, whenever $k \ge 1$ is
the coefficient stopping time of $n$, it is also the stopping time of $n$.
-/
@[category research open, AMS 11 37]
theorem coefficient_stopping_time_conjecture (n k : ℕ) (hn : 2 ≤ n)
    (hk : IsCoeffStoppingTime n k) : IsStoppingTime n k := by
  sorry

end CoefficientStoppingTimeConjecture
