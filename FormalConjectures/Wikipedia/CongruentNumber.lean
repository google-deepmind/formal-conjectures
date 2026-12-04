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
# Congruent Number

A natural number $n$ is called a congruent number if there exists a right triangle with rational
sides $a$, $b$, and hypotenuse $c$ such that the area of the triangle is $\frac{1}{2}ab = n$.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [Wikipedia (Tunnell's theorem)](https://en.wikipedia.org/wiki/Tunnell%27s_theorem)
- [Keith Conrad's note](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/

@[expose] public section

namespace CongruentNumber

def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

/-- 1 is not a congruent number, as proved by Fermat via infinite descent. -/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/veljjanoski/formal-conjectures-proofs/blob/11f00a9b53956ee79ae72574ff8348b1bdeb5ac2/FcProofs/CongruentNumberOne.lean#L231"]
theorem not_congruentNumber_1 : ¬ congruentNumber 1 := by
  sorry

/--
**Iskra's theorem.** Let $p_1, \ldots, p_k$ be distinct primes with $p_i \equiv 3 \pmod{8}$ and
$\bigl(\frac{p_i}{p_j}\bigr) = -1$ for $i < j$. Then $p_1 \cdots p_k$ is not a congruent number.
The hypotheses are written for a list `l` of primes, ordered so that `jacobiSym p q = -1` whenever
`p` comes before `q`. The condition forces the primes to be distinct. The empty list gives
Fermat's case $n = 1$.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [B. Iskra, *Non-congruent numbers with arbitrarily many prime factors congruent to 3 modulo 8*, Proc. Japan Acad. Ser. A 72 (1996), 168–169](https://doi.org/10.3792/pjaa.72.168)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/EulersMules/congruent-numbers/blob/e43b792a06f0bba2fff3f48dfd65b0f718287f40/CongruentNumberIskraGeneral.lean#L904"]
theorem not_congruentNumber_iskra (l : List ℕ) (hl : ∀ p ∈ l, p.Prime)
    (h8 : ∀ p ∈ l, p % 8 = 3)
    (hord : l.Pairwise (fun p q : ℕ => jacobiSym (p : ℤ) q = -1)) :
    ¬ congruentNumber l.prod := by
  sorry

/--
Consequently, $p_1 \cdots p_k m^2$ is not a congruent number for any positive integer $m$.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [B. Iskra, *Non-congruent numbers with arbitrarily many prime factors congruent to 3 modulo 8*, Proc. Japan Acad. Ser. A 72 (1996), 168–169](https://doi.org/10.3792/pjaa.72.168)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/EulersMules/congruent-numbers/blob/e43b792a06f0bba2fff3f48dfd65b0f718287f40/CongruentNumberIskraGeneral.lean#L897"]
theorem not_congruentNumber_iskra_sq (l : List ℕ) (hl : ∀ p ∈ l, p.Prime)
    (h8 : ∀ p ∈ l, p % 8 = 3)
    (hord : l.Pairwise (fun p q : ℕ => jacobiSym (p : ℤ) q = -1)) {m : ℕ}
    (hm : m ≠ 0) : ¬ congruentNumber (l.prod * m ^ 2) := by
  sorry

/--
The case $k = 3$ of Iskra's theorem. If $p$, $q$ and $t$ are primes with $p \equiv q \equiv t
\equiv 3 \pmod{8}$ and $\bigl(\frac{q}{p}\bigr) = \bigl(\frac{t}{p}\bigr) =
\bigl(\frac{t}{q}\bigr) = -1$, then $pqt$ is not a congruent number.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [B. Iskra, *Non-congruent numbers with arbitrarily many prime factors congruent to 3 modulo 8*, Proc. Japan Acad. Ser. A 72 (1996), 168–169](https://doi.org/10.3792/pjaa.72.168)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/EulersMules/congruent-numbers/blob/e43b792a06f0bba2fff3f48dfd65b0f718287f40/CongruentNumberIskraThree.lean#L1216"]
theorem not_congruentNumber_iskra_three {p q t : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Fact t.Prime] (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3)
    (hL₁ : legendreSym q p = -1) (hL₂ : legendreSym t p = -1)
    (hL₃ : legendreSym t q = -1) : ¬ congruentNumber (p * q * t) := by
  sorry

/--
Consequently, $pqt k^2$ is not a congruent number for any positive integer $k$.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [B. Iskra, *Non-congruent numbers with arbitrarily many prime factors congruent to 3 modulo 8*, Proc. Japan Acad. Ser. A 72 (1996), 168–169](https://doi.org/10.3792/pjaa.72.168)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/EulersMules/congruent-numbers/blob/e43b792a06f0bba2fff3f48dfd65b0f718287f40/CongruentNumberIskraThree.lean#L1210"]
theorem not_congruentNumber_iskra_three_sq {p q t : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Fact t.Prime] (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3)
    (hL₁ : legendreSym q p = -1) (hL₂ : legendreSym t p = -1)
    (hL₃ : legendreSym t q = -1) {k : ℕ} (hk : k ≠ 0) :
    ¬ congruentNumber (p * q * t * k ^ 2) := by
  sorry

/--
The rational right triangle with side lengths $\frac{3}{2}$, $\frac{20}{3}$, and
$\frac{41}{6}$ witnesses that $5$ is a congruent number.
-/
@[category test, AMS 11]
theorem congruentNumber_5 : congruentNumber 5 := by
  use 3 / 2, 20 / 3, 41 / 6
  norm_num

/--
The $3$-$4$-$5$ right triangle witnesses that $6$ is a congruent number.
-/
@[category test, AMS 11]
theorem congruentNumber_6 : congruentNumber 6 := by
  use 3, 4, 5
  norm_num

/--
The rational right triangle with side lengths $\frac{35}{12}$, $\frac{24}{5}$, and
$\frac{337}{60}$ witnesses that $7$ is a congruent number.
-/
@[category test, AMS 11]
theorem congruentNumber_7 : congruentNumber 7 := by
  use 35 / 12, 24 / 5, 337 / 60
  norm_num

/--
Zagier's rational right triangle witnesses that $157$ is a congruent number.
-/
@[category test, AMS 11]
theorem congruentNumber_157_zagier : congruentNumber 157 := by
  use 411340519227716149383203 / 21666555693714761309610,
    6803298487826435051217540 / 411340519227716149383203,
    224403517704336969924557513090674863160948472041 /
      8912332268928859588025535178967163570016480830
  norm_num
/-
Tunnell's theorem:
Let $A_n$, $B_n$, $C_n$, and $D_n$ be the sets defined as follows:
- $A_n = \{(x, y, z) \in \mathbb{Z}^3 : n = 2x^2 + y^2 + 32z^2\}$
- $B_n = \{(x, y, z) \in \mathbb{Z}^3 : n = 2x^2 + y^2 + 8z^2\}$
- $C_n = \{(x, y, z) \in \mathbb{Z}^3 : n = 8x^2 + 2y^2 + 64z^2\}$
- $D_n = \{(x, y, z) \in \mathbb{Z}^3 : n = 8x^2 + 2y^2 + 16z^2\}$

If $n$ is a squarefree congruent number, then:
- If $n$ is odd, then $2 |A_n| = |B_n|$.
- If $n$ is even, then $2 |C_n| = |D_n|$.

Converse is true under the BSD conjecture.
-/

def A (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2}
def B (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2}
def C (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2}
def D (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2}

/-  Tunnell's theorem. -/

/-- Tunnell's theorem (necessary condition) for odd squarefree congruent numbers. -/
@[category research solved, AMS 11]
theorem Tunnell_odd (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    congruentNumber n → 2 * (A n).ncard = (B n).ncard := by
  sorry

/-- Tunnell's theorem (necessary condition) for even squarefree congruent numbers. -/
@[category research solved, AMS 11]
theorem Tunnell_even (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    congruentNumber n → 2 * (C n).ncard = (D n).ncard := by
  sorry

/-  Converse of Tunnell's theorem. -/

/-- Tunnell's theorem (sufficient condition assuming BSD) for odd squarefree congruent numbers. -/
@[category research open, AMS 11]
theorem Tunnell_odd_converse (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    2 * (A n).ncard = (B n).ncard → congruentNumber n := by
  sorry

/-- Tunnell's theorem (sufficient condition assuming BSD) for even squarefree congruent numbers. -/
@[category research open, AMS 11]
theorem Tunnell_even_converse (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    2 * (C n).ncard = (D n).ncard → congruentNumber n := by
  sorry

end CongruentNumber
