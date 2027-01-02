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
# Converse of Wolstenholme's theorem

*Reference:* [Wikipedia: Wolstenholme's theorem](https://en.wikipedia.org/wiki/Wolstenholme%27s_theorem#The_converse_as_a_conjecture)

Wolstenholme's theorem says that every prime $p > 3$ satisfies
$$\binom{2p-1}{p-1} \equiv 1 \pmod{p^3}.$$
It is an open question whether the converse holds: if $n > 1$ satisfies
$\binom{2n-1}{n-1} \equiv 1 \pmod{n^3}$, must $n$ be prime? No composite solution is known.
The weaker congruences modulo $n$ and $n^2$ do have composite solutions, the *Wolstenholme
pseudoprimes* (OEIS A082180), such as $27173$, and squares of Wolstenholme primes such as
$16843^2$.
-/

@[expose] public section

namespace WolstenholmeConverse

/--
**Converse of Wolstenholme's theorem.** If $n > 1$ satisfies
$\binom{2n-1}{n-1} \equiv 1 \pmod{n^3}$, then $n$ is prime.
-/
@[category research open, AMS 11]
theorem wolstenholme_converse (n : ℕ) (hn : 1 < n)
    (h : (2 * n - 1).choose (n - 1) ≡ 1 [MOD n ^ 3]) : n.Prime := by
  sorry

/-- The prime $5$ satisfies $\binom{9}{4} = 126 \equiv 1 \pmod{125}$. -/
@[category test, AMS 11]
theorem wolstenholme_five : (2 * 5 - 1).choose (5 - 1) ≡ 1 [MOD 5 ^ 3] := by
  decide +kernel

/-- The prime $7$ satisfies $\binom{13}{6} = 1716 \equiv 1 \pmod{343}$. -/
@[category test, AMS 11]
theorem wolstenholme_seven : (2 * 7 - 1).choose (7 - 1) ≡ 1 [MOD 7 ^ 3] := by
  decide +kernel

/-- The composite number $4$ fails the congruence: $\binom{7}{3} = 35 \not\equiv 1 \pmod{64}$. -/
@[category test, AMS 11]
theorem not_wolstenholme_four : ¬ (2 * 4 - 1).choose (4 - 1) ≡ 1 [MOD 4 ^ 3] := by
  decide +kernel

/-- The composite number $9$ fails the congruence: $\binom{17}{8} = 24310 \not\equiv 1 \pmod{729}$. -/
@[category test, AMS 11]
theorem not_wolstenholme_nine : ¬ (2 * 9 - 1).choose (9 - 1) ≡ 1 [MOD 9 ^ 3] := by
  decide +kernel

/--
The hypothesis $1 < n$ is needed: $n = 1$ satisfies the congruence, since every integer is
congruent to every other modulo $1$, but $1$ is not prime.
-/
@[category test, AMS 11]
theorem wolstenholme_one : (2 * 1 - 1).choose (1 - 1) ≡ 1 [MOD 1 ^ 3] := by
  decide +kernel

end WolstenholmeConverse

