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
# Mathoverflow 225929: Generating prime numbers

By Mills' theorem, there is a real number $c$ such that $\lfloor c^{3^n} \rfloor$ is prime
for every positive integer $n$.

Is there a real number $d$ such that $\lfloor d^n \rfloor$ is prime for every positive
integer $n$?

It is unknown even whether $\lfloor (8/7)^n \rfloor$ is composite for infinitely many $n$.
For the rationals $3/2$ and $4/3$, Forman and Shapiro proved that $\lfloor a^n \rfloor$ is
composite for infinitely many $n$.

*References:*
- [mathoverflow/225929](https://mathoverflow.net/questions/225929).
- [Mills' constant](https://en.wikipedia.org/wiki/Mills%27_constant).
-/

@[expose] public section

namespace Mathoverflow225929

/--
Is there a real number $d$ such that $\lfloor d^n \rfloor$ is prime for every positive
integer $n$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_225929 :
    ∃ d : ℝ, ∀ n : ℕ, 0 < n → Nat.Prime ⌊d ^ n⌋₊ := by
  sorry

end Mathoverflow225929
