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

Rozier and Terracol (Theorem 1.3) found that there are exactly $593$ paradoxical sequences
starting from integers $n \le 4614$ (with $n > 2$), and conjectured (Conjecture 6.1) that no
paradoxical sequence begins with an integer greater than $4614$, which implies both the Collatz
conjecture and Terras's coefficient stopping time conjecture.

*Reference:* [arxiv/2502.00948](https://arxiv.org/abs/2502.00948)
**Paradoxical behavior in Collatz sequences** by *Olivier Rozier* and *Claude Terracol*
(Definition 1.1, Theorem 1.3, and Conjecture 6.1).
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
A finite shortcut Collatz sequence of length $k \ge 1$ starting at $n$ is **paradoxical**
(Definition 1.1, for $n > 2$) if its multiplicative coefficient is strictly contracting
($3^{\mathrm{oddStepCount}(n, k)} < 2^k$), yet $T^k(n) \ge n$.
-/
def IsParadoxicalSequence (n k : ℕ) : Prop :=
  1 ≤ k ∧ 3 ^ oddStepCount n k < 2 ^ k ∧ n ≤ shortcutCollatz^[k] n

/--
The trivial cycle $\{1, 2\}$ produces paradoxical sequences such as $(n, k) = (1, 2)$, which is
why Definition 1.1 restricts to $n > 2$.
-/
@[category test, AMS 11 37]
theorem isParadoxicalSequence_1_2 : IsParadoxicalSequence 1 2 := by
  unfold IsParadoxicalSequence
  decide

/--
A nontrivial paradoxical sequence with $n > 2$: starting from $n = 432$ for $k = 27$ steps,
there are $17$ odd iterates ($3^{17} < 2^{27}$) while $T^{27}(432) = 445 \ge 432$.
-/
@[category test, AMS 11 37]
theorem isParadoxicalSequence_432_27 : IsParadoxicalSequence 432 27 := by
  unfold IsParadoxicalSequence
  decide +kernel

/--
Sharpness witness at the Conjecture 6.1 cutoff $n = 4614$: after $k = 73$ steps there are $46$
odd iterates ($3^{46} < 2^{73}$) while $T^{73}(4614) = 4616 \ge 4614$.
-/
@[category test, AMS 11 37]
theorem isParadoxicalSequence_4614_73 : IsParadoxicalSequence 4614 73 := by
  unfold IsParadoxicalSequence
  decide +kernel

/--
**Conjecture 6.1** (Rozier–Terracol): there is no paradoxical shortcut Collatz sequence whose
first term is greater than $4614$.
-/
@[category research open, AMS 11 37]
theorem no_paradoxical_sequence_gt_4614 (n k : ℕ) (hn : 4614 < n) :
    ¬ IsParadoxicalSequence n k := by
  sorry

end Arxiv.«2502.00948»
