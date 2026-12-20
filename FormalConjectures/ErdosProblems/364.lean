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
# Erdős Problem 364

*Reference:* [erdosproblems.com/364](https://www.erdosproblems.com/364)

*Claimed proof:*
- [OAI26] OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*,
  OpenAI Math Release preprint (December 2026, not yet refereed),
  [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf).
  Theorem 1.1 states that if $n - d$, $n$, $n + d$ are powerful with $n > d > 0$, then $d \ge 3$.
  The case $d = 1$ is `erdos_364`. There is no Lean proof.
-/

@[expose] public section

open Nat

namespace Erdos364

/--
There is no consecutive triple of powerful numbers.

OpenAI has announced a proof [OAI26] (preprint, not yet refereed).
-/
@[category research open, AMS 11]
theorem erdos_364 :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

/--
Erdős [Er76d] conjectured a stronger statement: if $n_k$ is the $k$th powerful number,
then $n_{k+2} - n_k > n_k^c$ for some constant $c > 0$.

This was proved in Lean independently by Evan Sinclair Smith
([solved-conjectures v1.0.0](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.0.0),
13 December 2026), by Hieu Le and by Sigurd Høystad. All three proofs are registered on
Palomar and linked below.

[Er76d] Erdős, P., Problems and results on number theoretic properties of consecutive integers and related questions. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ. Manitoba, Winnipeg, Man., 1975) (1976), 25-44.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000094&version=1",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000084&version=1",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000012&version=1"]
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  sorry

/--
There is no quadruple of powerful numbers, since at least one of the four numbers must be
$2 \pmod{4}$, which cannot be powerful (since $2$ divides it, but $2^2$ does not).
-/
@[category textbook, AMS 11]
theorem erdos_364.variants.weak :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have h2mod4 : n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 := by omega
  rcases h2mod4 with (_|_|_|_) <;>
  simp_all [not_full_of_prime_mod_prime_sq _ 1 (Nat.prime_two)]

end Erdos364
