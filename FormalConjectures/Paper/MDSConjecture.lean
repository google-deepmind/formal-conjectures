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
# Segre's MDS conjecture (1955)

A linear $[n, k, d]_q$ code over a finite field $\mathbb{F}_q$ is called **maximum distance
separable (MDS)** if its minimum Hamming distance attains the Singleton bound $d = n - k + 1$.
Equivalently, the columns of a generator matrix form an $n$-arc in the projective space
$\mathrm{PG}(k - 1, q)$.

In 1955, Beniamino Segre conjectured that for any linear $[n, k]_q$ MDS code with
$2 \le k \le q$, the length satisfies $n \le q + 1$, except when $q$ is even and
$k \in \{3, q - 1\}$, in which case $n \le q + 2$ (attained by hyperovals in $\mathrm{PG}(2, q)$
and their duals). Simeon Ball [Ba12] proved the conjecture whenever $q$ is prime, and Ball and
De Beule [BDB12] extended this to $k \le 2p - 2$, where $q = p^h$ and $p$ is the characteristic, for non-prime prime powers $q$. Recent
preprints have claimed proofs in even characteristic [arXiv:2610.28208] and in characteristic at
least five [arXiv:2612.20692]; these claims have not yet been established as accepted results, so
the general conjecture remains open.

*References:*
* [Se55] Segre, B. (1955). "Curve razionali normali e $k$-archi negli spazi finiti."
  *Ann. Mat. Pura Appl.* (4) 39, pp. 357–379.
* [MS77] MacWilliams, F. J. and Sloane, N. J. A. (1977). *The Theory of Error-Correcting Codes*.
  North-Holland, Chapter 11, Research Problem 11.1.
* [Ba12] Ball, S. (2012). "On sets of vectors of a finite vector space in which every subset of
  basis size is a basis." *J. Eur. Math. Soc.* 14(3), pp. 733–748.
  [JEMS](https://ems.press/content/serial-article-files/31828?nt=1)
* [BDB12] Ball, S. and De Beule, J. (2012). "On sets of vectors of a finite vector space in which
  every subset of basis size is a basis II." *Des. Codes Cryptogr.* 65, pp. 5–14.
  [arXiv:1201.5994](https://arxiv.org/abs/1201.5994)
* Recent claimed preprints (not yet established):
  [arXiv:2610.28208](https://arxiv.org/abs/2610.28208) (even characteristic),
  [arXiv:2612.20692](https://arxiv.org/abs/2612.20692) (characteristic at least five).
-/

@[expose] public section

namespace MDSConjecture

/-- A linear code `C ≤ (Fin n → F)` is maximum distance separable (MDS) if every nonzero
codeword has Hamming weight (`hammingNorm`) at least `n - dim(C) + 1`, attaining the Singleton
bound. -/
def IsLinearMDSCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n - Module.finrank F C + 1 ≤ hammingNorm c

/--
**Segre's MDS conjecture (1955).**

Let $F$ be a finite field of order $q$, and let $C \le F^n$ be a linear MDS code of dimension
$k$ with $2 \le k \le q$. Then $n \le q + 1$, unless $q$ is even and $k \in \{3, q - 1\}$,
in which case $n \le q + 2$ [Se55, MS77, Ba12].
-/
@[category research open, AMS 5 51 94]
theorem mds_conjecture :
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
      (n : ℕ) (C : Submodule F (Fin n → F)),
      IsLinearMDSCode C →
      2 ≤ Module.finrank F C →
      Module.finrank F C ≤ Fintype.card F →
      n ≤ if Even (Fintype.card F) ∧
            (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1)
          then Fintype.card F + 2
          else Fintype.card F + 1 := by
  sorry

/-- **Dimension-two case of the MDS conjecture** [Se55, MS77]: every linear $[n, 2]_q$ MDS code
satisfies $n \le q + 1$. -/
@[category research solved, AMS 5 51 94]
theorem mds_conjecture_dim_two
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (C : Submodule F (Fin n → F))
    (hMDS : IsLinearMDSCode C) (hk : Module.finrank F C = 2) :
    n ≤ Fintype.card F + 1 := by
  sorry

/-- The full ambient space `⊤ ≤ (Fin n → F)` is an MDS code (with minimum distance `1`). -/
@[category test, AMS 5 94]
theorem isLinearMDSCode_top (F : Type*) [Field F] [DecidableEq F] (n : ℕ) :
    IsLinearMDSCode (⊤ : Submodule F (Fin n → F)) := by
  intro c _ hc
  have hfin : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
    simp [finrank_top]
  rw [hfin, Nat.sub_self, zero_add]
  exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hc)

end MDSConjecture
