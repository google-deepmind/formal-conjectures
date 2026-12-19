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
# Divisibility of central binomial coefficients by 4 or 9

It is an open problem whether $4$ or $9$ divides $\binom{2n}{n}$ for every $n > 256$. The
positive exceptions at or below $256$ are $n = 1, 2, 4, 64, 256$. The exponent of $2$ in
$\binom{2n}{n}$ is the number of ones in the binary expansion of $n$, so the problem reduces to the
case where $n$ is a power of $2$. Holdum, Klausen and Rasmussen prove that for each odd $m$ the
set of $k$ with $m \nmid \binom{2^{k+1}}{2^k}$ has asymptotic density $0$ (Corollary 3.5). They
also verify the conjecture for $4 < n \le 2^{10^{13}}$ apart from $64$ and $256$ (Theorem 1.2). The
statement below is Conjecture 1.1 for $n > 256$ and is the only declaration here.

*Reference:* [arxiv/2601.09510](https://arxiv.org/abs/2601.09510)
**Powers in prime bases and a problem on central binomial coefficients**
by *Sebastian Tim Holdum, Frederik Ravn Klausen, Peter Michael Reichstein Rasmussen*
-/

@[expose] public section

namespace Arxiv.«2601.09510»

/-- **Conjecture 1.1** for $n > 256$, past the exceptions $64$ and $256$: $\binom{2n}{n}$ is
divisible by $4$ or by $9$. -/
@[category research open, AMS 11]
theorem central_binom_four_or_nine :
    ∀ n : ℕ, 256 < n → 4 ∣ (2 * n).choose n ∨ 9 ∣ (2 * n).choose n := by
  sorry

end Arxiv.«2601.09510»
