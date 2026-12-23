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
# Stanley's matroid $h$-vector conjecture (1977)

Let $M$ be a finite matroid of rank $r$. Its independence complex has $f$-vector
$f_i(M) = |\{I \subseteq E(M) : I \text{ independent}, |I| = i\}|$ ($0 \le i \le r$) and
$h$-vector
$$h_k(M) = \sum_{i=0}^k (-1)^{k-i} \binom{r - i}{k - i} f_i(M) \qquad (0 \le k \le r).$$

A sequence of natural numbers is a **pure $O$-sequence** if it is the degree sequence of a finite
pure order ideal of monomials (a nonempty finite set of monomials closed under divisibility whose
maximal elements all have the same degree).

Richard Stanley conjectured in 1977 [St77] that the $h$-vector of every finite matroid is a pure
$O$-sequence. Known special cases include cographic matroids (Merino [Me01]), lattice-path
matroids (Schweig [Sc10]), paving matroids (Merino et al. [MNRV12]), cotransversal matroids
(Oh [Oh13]), matroids of rank at most $3$ (Hà, Stokes and Zanello [HSZ13]), and matroids of rank
$4$ (Klee and Samper [KS15]); the general conjecture remains open.

*References:*
* [St77] Stanley, R. P. (1977). "Cohen–Macaulay complexes." In *Higher Combinatorics*,
  NATO Adv. Study Inst. Ser. C 31, Reidel, pp. 51--62.
* [Me01] Merino, C. (2001). "The chip firing game and matroid complexes." *Discrete Math. Theor.
  Comput. Sci.* Proc. AA (DM-CCG), pp. 245--255.
* [Sc10] Schweig, J. (2010). "On the $h$-vector of a lattice path matroid." *Electron. J. Combin.*
  17(1), Note 3.
* [BMMNZ12] Boij, M., Migliore, J. C., Miró-Roig, R. M., Nagel, U. and Zanello, F. (2012).
  *On the Shape of a Pure O-Sequence*. Mem. Amer. Math. Soc. 218, No. 1024.
* [MNRV12] Merino, C., Noble, S. D., Ramírez-Ibáñez, M. and Villarroel-Flores, R. (2012).
  "On the structure of the $h$-vector of a paving matroid." *European J. Combin.* 33,
  pp. 1787--1799.
* [HSZ13] Hà, H. T., Stokes, E. and Zanello, F. (2013). "Pure $O$-sequences and matroid
  $h$-vectors." *Ann. Comb.* 17, pp. 495--508. [arXiv:1006.0325](https://arxiv.org/abs/1006.0325)
* [Oh13] Oh, S. (2013). "Generalized permutohedra, $h$-vectors of cotransversal matroids and pure
  $O$-sequences." *Electron. J. Combin.* 20(3), Paper 14.
* [KS15] Klee, S. and Samper, J. A. (2015). "Lexicographic shellability, matroids, and pure order
  ideals." *Adv. in Appl. Math.* 67, pp. 1--19.
-/

@[expose] public section

open Finset

namespace StanleyMatroidHVectorConjecture

/--
**Stanley's matroid $h$-vector conjecture (1977).**

For every finite matroid $M$ of rank $r$, the $h$-vector $(h_0(M), h_1(M), \dots, h_r(M))$ is a
pure $O$-sequence: there exist $d, s \in \mathbb{N}$ with $s \le r$ and a pure order ideal of
monomials $\mathcal{O}$ of degree $s$ in $d$ variables such that for every $0 \le k \le r$,
$h_k(M)$ equals the number of monomials of degree $k$ in $\mathcal{O}$.
-/
@[category research open, AMS 5]
theorem stanley_matroid_hvector_conjecture :
    ∀ (n : ℕ) (M : Matroid (Fin n)),
      ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
        IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
        ∀ k ≤ M.eRank.toNat,
          M.hVector k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  sorry

/-- Stanley's conjecture holds for every finite matroid of rank $0$. -/
@[category test, AMS 5]
theorem stanley_matroid_hvector_conjecture.variants.rank_zero
    (n : ℕ) (M : Matroid (Fin n)) (hr : M.eRank.toNat = 0) :
    ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
      IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
      ∀ k ≤ M.eRank.toNat,
        M.hVector k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  refine ⟨0, 0, {0}, isPureOrderIdeal_zero, Nat.zero_le _, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Matroid.hVector_zero, isPureOrderIdeal_card_degree_zero isPureOrderIdeal_zero]
  rfl

end StanleyMatroidHVectorConjecture
