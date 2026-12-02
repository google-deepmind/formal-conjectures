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
# Paradoxical Behavior in Collatz Sequences

Under the shortcut (accelerated) Collatz map $T(n) = n / 2$ for even $n$ and $T(n) = (3n + 1) / 2$
for odd $n$, any $k$-step trajectory starting at $n$ with $q$ odd iterates has multiplicative
scaling coefficient $C_k(n) = 3^q / 2^k$. A finite sequence $(n, T(n), \dots, T^k(n))$ of length
$k \ge 1$ is called **paradoxical** if the scaling coefficient is strictly contracting
($3^q < 2^k$), yet the endpoint does not drop below the start ($T^k(n) \ge n$).

Rozier and Terracol conjectured that only finitely many paradoxical sequences exist with starting
value $n \ge 3$ (excluding the trivial cycle $\{1, 2\}$), and showed that this finiteness implies
the Collatz conjecture.

*Reference:* [arxiv/2502.00948](https://arxiv.org/abs/2502.00948)
**Paradoxical behavior in Collatz sequences** by *Olivier Rozier* and *Claude Terracol*.
-/

@[expose] public section

namespace Arxiv.«2502.00948»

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
A finite shortcut Collatz sequence of length $k \ge 1$ starting at $n$ is **paradoxical** if its
multiplicative coefficient is strictly contracting ($3^{\mathrm{oddStepCount}(n, k)} < 2^k$), yet
$T^k(n) \ge n$.
-/
def IsParadoxicalSequence (n k : ℕ) : Prop :=
  1 ≤ k ∧ 3 ^ oddStepCount n k < 2 ^ k ∧ n ≤ shortcutCollatz^[k] n

/--
The trivial cycle $\{1, 2\}$ produces paradoxical sequences such as $(n, k) = (1, 2)$, which is
why the finiteness conjecture restricts to $n \ge 3$.
-/
@[category test, AMS 11 37]
theorem isParadoxicalSequence_1_2 : IsParadoxicalSequence 1 2 := by
  unfold IsParadoxicalSequence
  decide

/--
A nontrivial paradoxical sequence with $n \ge 3$: starting from $n = 432$ for $k = 27$ steps,
there are $17$ odd iterates ($3^{17} < 2^{27}$) while $T^{27}(432) = 445 \ge 432$.
-/
@[category test, AMS 11 37]
theorem isParadoxicalSequence_432_27 : IsParadoxicalSequence 432 27 := by
  unfold IsParadoxicalSequence
  decide

/--
**Rozier–Terracol conjecture**: there are only finitely many paradoxical shortcut Collatz
sequences $(n, k)$ with starting value $n \ge 3$.
-/
@[category research open, AMS 11 37]
theorem finite_paradoxical_sequences :
    Set.Finite {p : ℕ × ℕ | 3 ≤ p.1 ∧ IsParadoxicalSequence p.1 p.2} := by
  sorry

end Arxiv.«2502.00948»
