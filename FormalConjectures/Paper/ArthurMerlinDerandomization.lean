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
# Unconditional Derandomization of $\mathrm{AM}$

Babai (1985) introduced Arthur–Merlin games to study interactive proofs with public randomness.
A decision problem $L$ belongs to $\mathrm{AM}$ if there is a polynomial-time verifier
$V(x, r, y)$ such that, for a uniformly random coin string $r \in \{0, 1\}^{p(|x|)}$ chosen by
Arthur, whenever $x \in L$ there exists a Merlin witness $y \in \{0, 1\}^{p(|x|)}$ making
$V(x, r, y)$ accept with probability at least $2/3$ over $r$, whereas whenever $x \notin L$ such a
witness exists with probability at most $1/3$.

Babai and Moran (1988) proved the unconditional inclusions
$\mathrm{NP} \subseteq \mathrm{AM} \subseteq \Pi_2^{\mathrm{p}}$
(with $\mathrm{AM} \subseteq \Pi_2^{\mathrm{p}}$ via Sipser–Lautemann-style hashing). Under
strong circuit lower-bound hypotheses (specifically, assuming some language in
$\mathrm{NE} \cap \mathrm{coNE}$ requires $\mathrm{SAT}$-oracle circuits of exponential size at
almost all input lengths; Klivans and van Melkebeek 2002, Table~1), Klivans and van Melkebeek
proved conditionally that $\mathrm{AM} = \mathrm{NP}$, completely derandomizing Arthur–Merlin
protocols. Unconditionally,
however, even the weaker inclusion $\mathrm{AM} \subseteq \Sigma_2^{\mathrm{p}}$—listed in the
Open Problem Garden as the question of whether $\mathrm{AM} \subseteq \Sigma_2^{\mathrm{p}}$ can
be proved unconditionally—remains open; note that $\mathrm{AM} \subseteq \Sigma_2^{\mathrm{p}}$
would in particular place $\mathrm{Graph\ Nonisomorphism}$ in $\Sigma_2^{\mathrm{p}}$.

*References:*
- [Open Problem Garden, Unconditional derandomization of AM](http://www.openproblemgarden.org/op/unconditional_derandomization_of_mathcal_am)
- [Wikipedia, Arthur–Merlin protocol](https://en.wikipedia.org/wiki/Arthur%E2%80%93Merlin_protocol)
- [Ba85] Babai, L. (1985). "Trading group theory for randomness." *Proceedings of the 17th Annual
  ACM Symposium on Theory of Computing (STOC)*, pp. 421--429.
- [BaMo88] Babai, L. and Moran, S. (1988). "Arthur–Merlin games: a randomized proof system, and a
  hierarchy of complexity classes." *Journal of Computer and System Sciences*, 36(2):254--276.
- [KvM02] Klivans, A. R. and van Melkebeek, D. (2002). "Graph nonisomorphism has subexponential
  size proofs unless the polynomial-time hierarchy collapses." *SIAM Journal on Computing*,
  31(5):1501--1526.
- [ArBa09] Arora, S. and Barak, B. (2009). *Computational Complexity: A Modern Approach*.
  Cambridge University Press, Chapters 5 and 8.
-/

@[expose] public section

namespace ArthurMerlinDerandomization

/--
Given a ternary verifier `V (x, r, y)`, an input `x`, and a bit-length `m`, `goodCoins V x m`
counts the random coin strings `r : Fin m → Bool` for which there exists a Merlin witness
`y : Fin m → Bool` making `V (x, List.ofFn r, List.ofFn y) = true`.
-/
def goodCoins (V : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin m → Bool =>
    ∃ y : Fin m → Bool, V (x, List.ofFn r, List.ofFn y) = true).card

/--
Babai's (1985) Arthur–Merlin complexity class $\mathrm{AM}$: decision problems `L` admitting a
polynomial `p : Polynomial ℕ` and a polynomial-time verifier `V (x, r, y)` such that, with
`m = p.eval x.length`:
- if `L x = true`, at least $2/3$ of the $2^m$ random coin strings `r` admit an accepting Merlin
  witness `y` (`2 * 2^m ≤ 3 * goodCoins V x m`);
- if `L x = false`, at most $1/3$ of the $2^m$ random coin strings `r` admit an accepting Merlin
  witness `y` (`3 * goodCoins V x m ≤ 2^m`).
-/
def AM : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ) (V : List Bool × List Bool × List Bool → Bool),
      ComplexityTheory.IsPolyTime V ∧
      ∀ x : List Bool,
        (L x = true → 2 * 2 ^ p.eval x.length ≤ 3 * goodCoins V x (p.eval x.length)) ∧
        (L x = false → 3 * goodCoins V x (p.eval x.length) ≤ 2 ^ p.eval x.length) }

/--
The second existential level $\Sigma_2^{\mathrm{p}}$ of the polynomial hierarchy: decision
problems `L` characterized by $\exists y \in \{0,1\}^{p(|x|)}\, \forall z \in \{0,1\}^{p(|x|)},\,
W(x, y, z) = \mathrm{true}$ for a polynomial-time predicate `W`.
-/
def Sigma2P : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ) (W : List Bool × List Bool × List Bool → Bool),
      ComplexityTheory.IsPolyTime W ∧
      ∀ x : List Bool,
        L x = true ↔
          ∃ y : Fin (p.eval x.length) → Bool,
            ∀ z : Fin (p.eval x.length) → Bool,
              W (x, List.ofFn y, List.ofFn z) = true }

/--
The second universal level $\Pi_2^{\mathrm{p}}$ of the polynomial hierarchy: decision problems
`L` characterized by $\forall y \in \{0,1\}^{p(|x|)}\, \exists z \in \{0,1\}^{p(|x|)},\,
W(x, y, z) = \mathrm{true}$ for a polynomial-time predicate `W`.
-/
def Pi2P : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ) (W : List Bool × List Bool × List Bool → Bool),
      ComplexityTheory.IsPolyTime W ∧
      ∀ x : List Bool,
        L x = true ↔
          ∀ y : Fin (p.eval x.length) → Bool,
            ∃ z : Fin (p.eval x.length) → Bool,
              W (x, List.ofFn y, List.ofFn z) = true }

/--
**Unconditional Derandomization of $\mathrm{AM}$ into $\Sigma_2^{\mathrm{p}}$**
([Open Problem Garden](http://www.openproblemgarden.org/op/unconditional_derandomization_of_mathcal_am)).

Does every decision problem in $\mathrm{AM}$ belong to $\Sigma_2^{\mathrm{p}}$ unconditionally?
-/
@[category research open, question, AMS 68]
theorem AM_subset_Sigma2P : AM ⊆ Sigma2P := by
  sorry

/--
**Unconditional Full Derandomization of $\mathrm{AM}$** (stronger unconditional variant).

Does every Arthur–Merlin protocol derandomize completely to $\mathrm{NP}$, i.e.,
$\mathrm{AM} = \mathrm{NP}$? (Klivans and van Melkebeek [KvM02] proved this equality
*conditionally* under exponential circuit lower-bound assumptions.)
-/
@[category research open, AMS 68]
theorem AM_eq_NP : AM = ComplexityTheory.NP := by
  sorry

/--
Every problem in $\mathrm{NP}$ belongs to $\mathrm{AM}$: Arthur ignores his random coins and
merely verifies Merlin's $\mathrm{NP}$ witness.
-/
@[category textbook, AMS 68]
theorem NP_subset_AM : ComplexityTheory.NP ⊆ AM := by
  sorry

/-- The number of good coin strings of length `m` is at most $2^m$. -/
@[category API, AMS 68]
theorem goodCoins_le (V : List Bool × List Bool × List Bool → Bool) (x : List Bool) (m : ℕ) :
    goodCoins V x m ≤ 2 ^ m := by
  unfold goodCoins
  calc
    (Finset.univ.filter fun r : Fin m → Bool =>
        ∃ y : Fin m → Bool, V (x, List.ofFn r, List.ofFn y) = true).card
      ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp

/-- Complementing a $\Pi_2^{\mathrm{p}}$ verifier yields a $\Sigma_2^{\mathrm{p}}$ verifier for
the complement language. -/
@[category API, AMS 68]
theorem compl_mem_Sigma2P_of_Pi2P_verifier {L : ComplexityTheory.DecisionProblem}
    {p : Polynomial ℕ} {W W' : List Bool × List Bool × List Bool → Bool}
    (hW' : ComplexityTheory.IsPolyTime W')
    (hneg : ∀ t, W' t = !(W t))
    (hL : ∀ x : List Bool,
      L x = true ↔
        ∀ y : Fin (p.eval x.length) → Bool,
          ∃ z : Fin (p.eval x.length) → Bool,
            W (x, List.ofFn y, List.ofFn z) = true) :
    Lᶜ ∈ Sigma2P := by
  refine ⟨p, W', hW', fun x => ?_⟩
  have hcomp : Lᶜ x = true ↔ ¬(L x = true) := by
    simp [Pi.compl_apply]
  rw [hcomp, hL x]
  push Not
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, fun z => ?_⟩
    rw [hneg]
    cases h : W (x, List.ofFn y, List.ofFn z)
    · rfl
    · exact absurd h (hy z)
  · rintro ⟨y, hy⟩
    refine ⟨y, fun z h => ?_⟩
    have h' := hy z
    rw [hneg, h] at h'
    cases h'

/-- Sanity check: the constant-false verifier has `0` accepting coin strings at length `0`. -/
@[category test, AMS 68]
theorem goodCoins_zero_false (x : List Bool) :
    goodCoins (fun _ => false) x 0 = 0 := by
  simp [goodCoins]

/-- Sanity check: the constant-true verifier has `1` accepting coin string at length `0`. -/
@[category test, AMS 68]
theorem goodCoins_zero_true (x : List Bool) :
    goodCoins (fun _ => true) x 0 = 1 := by
  simp [goodCoins]

end ArthurMerlinDerandomization
