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
# $a(n) = 9 \cdot \mathrm{A005836}(n) + 5$

Let $b(1) = 0, b(2) = 1, b(3) = 3, b(4) = 4, b(5) = 9, \dots$ be the numbers whose base-3
expansion has no digit $2$ (A005836). The sequence is $a(n) = 9\,b(n) + 5$ for $n \ge 1$.

Write $C(n)$ for the $n$-th Catalan number. A block number is an $n$ with $3 \mid C(n)$ and
$3 \nmid C(n - 1)$. The entry studies the block numbers and the $n$ with $3 \mid C(n)$.

*References:*
- [A265100](https://oeis.org/A265100)
- [AK73] R. Alter and K. K. Kubota, "Prime and prime power divisibility of Catalan numbers",
  *J. Combin. Theory Ser. A* **15** (1973), 243–256,
  [doi:10.1016/0097-3165(73)90072-1](https://doi.org/10.1016/0097-3165%2873%2990072-1).
- [DS06] E. Deutsch and B. E. Sagan, "Congruences for Catalan and Motzkin numbers and related
  sequences", *J. Number Theory* **117** (2006), 191–215,
  [doi:10.1016/j.jnt.2005.06.005](https://doi.org/10.1016/j.jnt.2005.06.005),
  [arXiv:math/0407326](https://arxiv.org/abs/math/0407326).
- [Is15] R. Israel, "A000108(n) == 1 (mod 6)", Sequence Fans Mailing List, December 2015,
  [archived copy](https://web.archive.org/web/*/http://list.seqfan.eu/oldermail/seqfan/2015-December/015749.html).
- [Va15] E. Vantieghem, "A000108(n) == 1 (mod 6)", Sequence Fans Mailing List, November 2015,
  [archived copy](https://web.archive.org/web/*/http://list.seqfan.eu/oldermail/seqfan/2015-November/015629.html).
-/

@[expose] public section

namespace OeisA265100

/-- The $i$-th number, for $i \ge 1$, whose base-3 expansion has no digit $2$, so $b(1) = 0$
([A005836](https://oeis.org/A005836)). The base-3 digit of $m$ at position $k$ is
$\lfloor m / 3^k \rfloor \bmod 3$. -/
noncomputable def b (i : ℕ) : ℕ := Nat.nth (fun m => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (i - 1)

/-- $a(n) = 9\,b(n) + 5$ for $n \ge 1$. -/
noncomputable def a (n : ℕ) : ℕ := 9 * b n + 5

/-- Whether $m$ has no base-3 digit $2$ is decidable: the digits at positions $k > m$ vanish,
since $m < 3^k$. -/
instance : DecidablePred fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2 := fun m =>
  decidable_of_iff (∀ k < m + 1, m / 3 ^ k % 3 ≠ 2) <| by
    refine ⟨fun h k => ?_, fun h k _ => h k⟩
    by_cases hk : k < m + 1
    · exact h k hk
    · have hm : m < 3 ^ k := (show m < k by omega).trans (Nat.lt_pow_self (by norm_num))
      rw [Nat.div_eq_of_lt hm]
      decide

@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by
  have h := Nat.nth_count (p := fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (n := 0) (by decide)
  rw [show Nat.count (fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) 0 = 0 by decide] at h
  rw [a, b, show 1 - 1 = 0 from rfl, h]

@[category test, AMS 11]
theorem a_2 : a 2 = 14 := by
  have h := Nat.nth_count (p := fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (n := 1) (by decide)
  rw [show Nat.count (fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) 1 = 1 by decide] at h
  rw [a, b, show 2 - 1 = 1 from rfl, h]

@[category test, AMS 11]
theorem a_3 : a 3 = 32 := by
  have h := Nat.nth_count (p := fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (n := 3) (by decide)
  rw [show Nat.count (fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) 3 = 2 by decide] at h
  rw [a, b, show 3 - 1 = 2 from rfl, h]

@[category test, AMS 11]
theorem a_4 : a 4 = 41 := by
  have h := Nat.nth_count (p := fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (n := 4) (by decide)
  rw [show Nat.count (fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) 4 = 3 by decide] at h
  rw [a, b, show 4 - 1 = 3 from rfl, h]

@[category test, AMS 11]
theorem a_5 : a 5 = 86 := by
  have h := Nat.nth_count (p := fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) (n := 9) (by decide)
  rw [show Nat.count (fun m : ℕ => ∀ k : ℕ, m / 3 ^ k % 3 ≠ 2) 9 = 4 by decide] at h
  rw [a, b, show 5 - 1 = 4 from rfl, h]

/-- "If n is an integer such that the congruences C(n) == 0 (mod 3) and C(n-1) =!= 0 (mod 3)
hold simultaneously, then we call n a "block number."" - L. Edson Jeffery, Dec 01 2015.

So $n$ is a block number if $3 \mid C(n)$ and $3 \nmid C(n - 1)$. The condition $n \ge 1$ only
excludes $n = 0$, which is not a block number since $C(0) = 1$. -/
def IsBlockNumber (n : ℕ) : Prop := 1 ≤ n ∧ catalan n % 3 = 0 ∧ catalan (n - 1) % 3 ≠ 0

/--
"Conjecture 5: C(n) == 0 (mod 3) if and only if the base 3 representations of n and n + 1 both
contain at least one 2. [This conjecture has been proved by Robert Israel (see link for the
proof)]."
- L. Edson Jeffery, Dec 01 2015.

Here $C(n)$ is the Catalan number `catalan n`, and the base-3 digit of $n$ at position $k$ is
$\lfloor n / 3^k \rfloor \bmod 3$.

Deutsch and Sagan proved an equivalent statement [DS06, Theorem 5.2], and Robert Israel proved
it in [Is15]. The formal proof is by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000110"]
theorem conjecture_5 :
    ∀ n : ℕ, catalan n % 3 = 0 ↔
      (∃ k : ℕ, n / 3 ^ k % 3 = 2) ∧ ∃ k : ℕ, (n + 1) / 3 ^ k % 3 = 2 := by
  sorry

/--
"Conjecture 1: The sequence contains all possible block numbers."
- L. Edson Jeffery, Dec 01 2015.

Deutsch and Sagan determine where each block of $n$ with $3 \mid C(n)$ starts, right after
[DS06, Theorem 5.2]. They note that Alter and Kubota [AK73] had also done so. This gives the
statement. The formal proof is by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000110"]
theorem conjecture_1 :
    ∀ n : ℕ, IsBlockNumber n → ∃ i ≥ 1, a i = n := by
  sorry

/--
"Conjecture 2: If m is a block number, then 3*m - 1 is a block number."
- L. Edson Jeffery, Dec 01 2015.

This follows from Conjecture 5. The formal proof is by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000110"]
theorem conjecture_2 :
    ∀ m : ℕ, IsBlockNumber m → IsBlockNumber (3 * m - 1) := by
  sorry

/--
"Conjecture 3: If C(n) == 0 (mod 3), then C(3*n-1) == 0 (mod 3) or, what is the same thing, if n
lies in a block, then 3*n - 1 lies in a block."
- L. Edson Jeffery, Dec 01 2015.

This follows from Conjecture 5. The formal proof is by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000110"]
theorem conjecture_3 :
    ∀ n : ℕ, catalan n % 3 = 0 → catalan (3 * n - 1) % 3 = 0 := by
  sorry

/--
"Since C(n) is odd if and only if n = 2^m - 1, for some m, Emmanuel Vantieghem (see links)
stated the stronger conjecture that C(2^n-1) == 0 (mod 3), for all n>8."
- L. Edson Jeffery, Dec 01 2015.

See [Va15]. The bound is sharp: $C(2^8 - 1) \equiv 2 \pmod 3$. By Conjecture 5, the statement
says that $2^n - 1$ and $2^n$ both have a base-3 digit $2$ for $n > 8$. So it implies Erdős's
conjecture that $2^n$ has a base-3 digit $2$ for $n > 8$, which is `Arxiv.«2107.12475».CollatzLike`.
-/
@[category research open, AMS 5 11]
theorem vantieghem_conjecture : ∀ n > 8, catalan (2 ^ n - 1) % 3 = 0 := by
  sorry

end OeisA265100

end
