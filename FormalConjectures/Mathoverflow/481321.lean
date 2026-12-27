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
# Mathoverflow 481321: Transcendence and the convergence of $\sum \{n! x\}$

Does there exist an irrational number $x$ such that $\sum_{n \geq 1} \{n! x\} < \infty$, where
$\{\cdot\}$ is the fractional part? The answer is yes: every irrational $x \in (0, 1)$ has a
unique expansion $x = \sum_{n \geq 1} a_n / n!$ with integers $a_n \in [0, n - 1]$, and the
series converges if and only if $\sum_{n \geq 1} a_n / n$ converges.

The question asks whether every irrational $x$ for which $\sum_{n \geq 1} \{n! x\}$ converges
is transcendental. For example, $x = \sum_{k \geq 1} 1/(2^k)!$ makes the series converge and is
transcendental by Liouville's theorem.

*References:*
- [mathoverflow/481321](https://mathoverflow.net/questions/481321)
-/

@[expose] public section

namespace Mathoverflow481321

/--
If $x$ is irrational and $\sum_{n \geq 1} \{n! x\}$ converges, must $x$ be transcendental?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_481321 :
    ∀ x : ℝ, Irrational x →
      Summable (fun n : ℕ => Int.fract ((n.factorial : ℝ) * x)) → Transcendental ℚ x := by
  sorry

end Mathoverflow481321
