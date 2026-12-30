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
# The Alon–Tarsi conjecture on even and odd latin squares

The sign of a latin square is the product of the signs of its rows and its columns, each read as
a permutation; the square is even if its sign is $1$ and odd otherwise. Alon and Tarsi conjectured
that for every positive even $n$ the numbers of even and odd latin squares of order $n$ differ
[AT92]. For odd $n > 1$ the two numbers are equal, since swapping two rows changes the sign.

The conjecture is known for $n = p + 1$ [Dr97] and $n = p - 1$ [Gl10] with $p$ an odd prime, and
for even $n \le 8$ by computation [SW12]. A published proof for $n = 2^r p$ rests on a doubling
theorem of Zappa that Glynn showed to be wrong [Gl10], so that case remains open [SW12, p. 7].
For even $n$, [HR94] shows that the conjecture implies the vector space version of Rota's basis
conjecture in dimension $n$ over fields of characteristic zero; see
`FormalConjectures/Wikipedia/RotaBasisConjecture.lean`.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/even_vs_odd_latin_squares)
* [AT92] Alon, N., Tarsi, M. (1992). "Colorings and orientations of graphs." *Combinatorica* 12,
  pp. 125--134.
* [HR94] Huang, R., Rota, G.-C. (1994). "On the relations of various conjectures on Latin squares
  and straightening coefficients." *Discrete Math.* 128, pp. 225--236.
* [Dr97] Drisko, A. A. (1997). "On the number of even and odd Latin squares of order $p+1$."
  *Adv. Math.* 128, pp. 20--35.
* [Za97] Zappa, P. (1997). "The Cayley determinant of the determinant tensor and the Alon–Tarsi
  conjecture." *Adv. in Appl. Math.* 19, pp. 31--44.
* [Dr98] Drisko, A. A. (1998). "Proof of the Alon–Tarsi conjecture for $n = 2^r p$."
  *Electron. J. Combin.* 5, R28.
* [Gl10] Glynn, D. G. (2010). "The conjectures of Alon–Tarsi and Rota in dimension prime minus
  one." *SIAM J. Discrete Math.* 24, pp. 394--399.
* [SW12] Stones, D. S., Wanless, I. M. (2012). "How not to prove the Alon–Tarsi conjecture."
  *Nagoya Math. J.* 205, pp. 1--24.
* [Al17] Alpoge, L. (2017). "Square-root cancellation for the signs of Latin squares."
  *Combinatorica* 37, pp. 137--142. [arXiv:1412.7574](https://arxiv.org/abs/1412.7574)
-/

@[expose] public section

namespace EvenOddLatinSquares

variable {n : ℕ}

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

/-- The number $ELS(n)$ of even latin squares of order $n$. -/
noncomputable def numEven (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = 1}

/-- The number $OLS(n)$ of odd latin squares of order $n$. -/
noncomputable def numOdd (n : ℕ) : ℕ := Nat.card {L : LatinSquare n // sign L = -1}

@[category API, AMS 5]
theorem rowPerm_apply (L : LatinSquare n) (i j : Fin n) : rowPerm L i j = L.mat i j := rfl

@[category API, AMS 5]
theorem colPerm_apply (L : LatinSquare n) (i j : Fin n) : colPerm L j i = L.mat i j := rfl

/--
**The Alon–Tarsi conjecture.** For every positive even $n$, the number of even latin squares of
order $n$ differs from the number of odd latin squares of order $n$ [AT92].
-/
@[category research open, AMS 5]
theorem alon_tarsi (n : ℕ) (hn : Even n) (hpos : 0 < n) : numEven n ≠ numOdd n := by
  sorry

/-- For odd $n > 1$ there are as many even latin squares of order $n$ as odd ones: swapping two
rows changes the sign. -/
@[category textbook, AMS 5]
theorem alon_tarsi.variants.odd (n : ℕ) (hn : Odd n) (h1 : 1 < n) : numEven n = numOdd n := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, h1⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
  let swapRows (L : LatinSquare n) : LatinSquare n :=
    { mat := fun i j => L.mat (τ i) j
      row_injective := fun i => L.row_injective (τ i)
      col_injective := fun j => (L.col_injective j).comp τ.injective }
  have hinv (L : LatinSquare n) : swapRows (swapRows L) = L := by
    cases L
    dsimp only [swapRows]
    congr 1
    funext i j
    simp [τ]
  have hrow (L : LatinSquare n) (i : Fin n) : rowPerm (swapRows L) i = rowPerm L (τ i) := by
    ext j; rfl
  have hcol (L : LatinSquare n) (j : Fin n) : colPerm (swapRows L) j = colPerm L j * τ := by
    ext i; rfl
  have hsign (L : LatinSquare n) : sign (swapRows L) = -sign L := by
    have hr : ∏ i, Equiv.Perm.sign (rowPerm (swapRows L) i) =
        ∏ i, Equiv.Perm.sign (rowPerm L i) := by
      simpa [hrow] using Equiv.prod_comp τ (fun i => Equiv.Perm.sign (rowPerm L i))
    have hc : ∏ j, Equiv.Perm.sign (colPerm (swapRows L) j) =
        -∏ j, Equiv.Perm.sign (colPerm L j) := by
      simp only [hcol, map_mul, hτ, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ext
      push_cast
      rw [hn.neg_one_pow]
      ring
    simp [sign, hr, hc]
  exact Nat.card_congr
    { toFun := fun ⟨L, hL⟩ => ⟨swapRows L, by rw [hsign, hL]⟩
      invFun := fun ⟨L, hL⟩ => ⟨swapRows L, by rw [hsign, hL, neg_neg]⟩
      left_inv := fun ⟨L, _⟩ => Subtype.ext (hinv L)
      right_inv := fun ⟨L, _⟩ => Subtype.ext (hinv L) }

/-- For an odd prime $p$, $ELS(p + 1) - OLS(p + 1) \equiv (-1)^{(p+1)/2} p^2 \pmod{p^3}$ [Dr97],
so the conjecture holds for $n = p + 1$. -/
@[category research solved, AMS 5]
theorem alon_tarsi.variants.prime_add_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (numEven (p + 1) : ℤ) - numOdd (p + 1) ≡ (-1) ^ ((p + 1) / 2) * p ^ 2 [ZMOD p ^ 3] := by
  sorry

/-- For a prime $p$, the numbers of even and odd latin squares of order $p - 1$ differ [Gl10]. This
is the fact behind `RotaBasisConjecture.rota_basis_conjecture.variants.prime_sub_one`. -/
@[category research solved, AMS 5]
theorem alon_tarsi.variants.prime_sub_one (p : ℕ) (hp : p.Prime) :
    numEven (p - 1) ≠ numOdd (p - 1) := by
  sorry

/-- The values of $ELS(n)$ and $OLS(n)$ for $n = 2, 4, 6, 8$ (OEIS A114628 and A114629, [SW12]). -/
@[category research solved, AMS 5]
theorem alon_tarsi.variants.small_orders :
    numEven 2 = 2 ∧ numOdd 2 = 0 ∧ numEven 4 = 576 ∧ numOdd 4 = 0 ∧
      numEven 6 = 505958400 ∧ numOdd 6 = 306892800 ∧
      numEven 8 = 55019078005712486400 ∧ numOdd 8 = 53756954453370470400 := by
  sorry

/-- **Zappa's extension.** For every $n \ge 1$, among the latin squares of order $n$ with constant
main diagonal, the numbers of even and odd squares differ [Za97]. For even $n$ it implies the
Alon–Tarsi conjecture. [SW12, Conjecture 1.6] counts normalised unipotent squares instead; both
counts are multiplied by $n!$ when passing to all squares with constant diagonal, since permuting
the symbols preserves the sign. -/
@[category research open, AMS 5]
theorem alon_tarsi.variants.const_diag (n : ℕ) (hpos : 0 < n) :
    Nat.card {L : LatinSquare n // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare n // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  sorry

/-- Zappa's extension holds for every prime order [Dr98]. This part of [Dr98] remains valid
[SW12, p. 7].

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/alon-tarsi-const-diag-prime-lean` (commit `efd0c35`).
-/
@[category research solved, AMS 5]
theorem alon_tarsi.variants.const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  sorry

/-- **Square-root cancellation.** $|ELS(n) - OLS(n)| \le L(n)^{1/2 + o(1)}$, where $L(n)$ is the
number of latin squares of order $n$ [Al17]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000015"]
theorem alon_tarsi.variants.square_root_cancellation (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |(numEven n : ℝ) - numOdd n| ≤
      (Fintype.card (LatinSquare n) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

end EvenOddLatinSquares
