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
# The $\mathrm{P}$ versus $\mathrm{PSPACE}$ Problem

The complexity class $\mathrm{PSPACE}$ consists of all decision problems solvable by a
deterministic Turing machine using space polynomial in the input length. By the celebrated
theorem of Chandra, Kozen, and Stockmeyer (1981), $\mathrm{PSPACE} = \mathrm{AP}$ (alternating
polynomial time): a language $L$ belongs to $\mathrm{PSPACE}$ if and only if membership $x \in L$
is decided by the winner of a polynomial-length, perfect-information two-player alternating bit
game whose terminal payoff predicate $V(x, b)$ is computable in deterministic polynomial time
(equivalently, via polynomial-time reductions to $\mathrm{TQBF}$).

It is a fundamental textbook chain of inclusions that
$$\mathrm{P} \subseteq \mathrm{NP} \subseteq \mathrm{PSPACE},$$
and by the space hierarchy theorem $\mathrm{P} \subseteq \mathrm{PSPACE} \subsetneq \mathrm{EXPSPACE}$,
yet separating $\mathrm{P}$ from $\mathrm{PSPACE}$ remains a major open problem in computational
complexity theory: showing $\mathrm{P} \neq \mathrm{NP}$ would immediately yield
$\mathrm{P} \neq \mathrm{PSPACE}$, while even the weaker separation $\mathrm{P} \neq \mathrm{PSPACE}$
is still open. Wikipedia states the problem as the open question whether
$\mathrm{P} = \mathrm{PSPACE}$, while Watson [Wa, §1.7, p. 47] explicitly states the conjectured
separation $\mathrm{P} \neq \mathrm{PSPACE}$, which is formalized below. To build directly atop
`ComplexityTheory.IsPolyTime` without introducing separate space-bounded Turing machine machinery,
`PSPACE` is formalized via the Chandra–Kozen–Stockmeyer alternating polynomial-time game
characterization ($\mathrm{PSPACE} = \mathrm{AP}$).

*References:*
- [Wa] Watson, T. *Complexity in Computer Science*, §1.7, p. 47.
  [complexityincs.com/complexity-in-cs.pdf#page=61](https://complexityincs.com/complexity-in-cs.pdf#page=61)
- [Wikipedia, PSPACE](https://en.wikipedia.org/wiki/PSPACE)
- [Wikipedia, Alternating Turing machine](https://en.wikipedia.org/wiki/Alternating_Turing_machine)
- [ChKoSt81] Chandra, A. K., Kozen, D. C., and Stockmeyer, L. J. (1981). "Alternation."
  *Journal of the ACM*, 28(1):114--133.
- [Sa70] Savitch, W. J. (1970). "Relationships between nondeterministic and deterministic tape
  complexities." *Journal of Computer and System Sciences*, 4(2):177--192.
- [ArBa09] Arora, S. and Barak, B. (2009). *Computational Complexity: A Modern Approach*.
  Cambridge University Press, Chapter 4.
-/

@[expose] public section

namespace PvsPSPACE

/--
Outcome of an `m`-ply perfect-information alternating two-player bit game on input `x` with
accumulated move transcript `bs` and terminal payoff predicate `V`:
- At `m = 0`, the game terminates and evaluates `V (x, bs)`.
- At `m + 1`, the player to move wins if and only if they can choose a bit `b ∈ {false, true}`
  from which the opponent loses the remaining `m`-ply game.

For an even number of plies `2 * k`, `gameVal V x (2 * k) [] = true` holds if and only if
$\exists b_1 \forall b_2 \cdots \exists b_{2k-1} \forall b_{2k},\, V(x, b_{2k} :: \cdots :: b_1 :: []) = \mathrm{true}$.
-/
def gameVal (V : List Bool × List Bool → Bool) (x : List Bool) : ℕ → List Bool → Bool
  | 0, bs => V (x, bs)
  | m + 1, bs => !(gameVal V x m (false :: bs)) || !(gameVal V x m (true :: bs))

/--
The complexity class $\mathrm{PSPACE}$, characterized via alternating polynomial time
($\mathrm{PSPACE} = \mathrm{AP}$, Chandra–Kozen–Stockmeyer 1981): a decision problem `L` is in
`PSPACE` if there exist a polynomial `p : Polynomial ℕ` and a polynomial-time terminal payoff
predicate `V : List Bool × List Bool → Bool` such that `L x` equals the value of the
`2 * p.eval x.length`-ply alternating two-player bit game on `x`.
-/
def PSPACE : ComplexityTheory.DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComplexityTheory.IsPolyTime V ∧
      ∀ x : List Bool, L x = gameVal V x (2 * p.eval x.length) [] }

/--
**The $\mathrm{P} \neq \mathrm{PSPACE}$ Conjecture** ([Wa, §1.7, p. 47]).

There exists a decision problem solvable in polynomial space that is not solvable in deterministic
polynomial time, i.e., $\mathrm{P} \neq \mathrm{PSPACE}$.
-/
@[category research open, AMS 68]
theorem P_ne_PSPACE : ComplexityTheory.P ≠ PSPACE := by
  sorry

/--
Every decision problem in $\mathrm{P}$ belongs to $\mathrm{PSPACE}$: a deterministic
polynomial-time decider can be viewed as a $0$-ply alternating game whose terminal predicate
ignores the empty move transcript.
-/
@[category textbook, AMS 68]
theorem P_subset_PSPACE : ComplexityTheory.P ⊆ PSPACE := by
  sorry

/--
Every decision problem in $\mathrm{NP}$ belongs to $\mathrm{PSPACE}$: an $\mathrm{NP}$ verifier
with witness length at most $p(|x|)$ can be simulated by a $2(p(|x|) + 1)$-ply (or padded
polynomial-ply) alternating bit game in which the existential player supplies a self-delimiting
encoding of any witness of length $\le p(|x|)$ (for example, a sentinel bit `1` followed by the
witness bits, or bit-doubling with a terminator, so witnesses strictly shorter than $p(|x|)$ are
encoded unambiguously in the fixed-length move transcript) and the universal player's moves are
ignored.
-/
@[category textbook, AMS 68]
theorem NP_subset_PSPACE : ComplexityTheory.NP ⊆ PSPACE := by
  sorry

/--
Given the standard inclusions $\mathrm{P} \subseteq \mathrm{NP}$ and
$\mathrm{NP} \subseteq \mathrm{PSPACE}$, separating $\mathrm{P}$ from $\mathrm{NP}$ implies
separating $\mathrm{P}$ from $\mathrm{PSPACE}$.
-/
@[category textbook, AMS 68]
theorem P_ne_PSPACE_of_P_ne_NP
    (hPNP : ComplexityTheory.P ⊆ ComplexityTheory.NP)
    (hNPPSPACE : ComplexityTheory.NP ⊆ PSPACE)
    (h : ComplexityTheory.P ≠ ComplexityTheory.NP) :
    ComplexityTheory.P ≠ PSPACE := by
  intro hEq
  apply h
  exact Set.Subset.antisymm hPNP (hEq ▸ hNPPSPACE)

/-- A $0$-ply game immediately evaluates the terminal predicate `V (x, bs)`. -/
@[category API, AMS 68]
theorem gameVal_zero (V : List Bool × List Bool → Bool) (x bs : List Bool) :
    gameVal V x 0 bs = V (x, bs) :=
  rfl

/-- A $2$-ply alternating game accepts if and only if the existential player has a move `b₁`
such that for every response `b₂` of the universal player, `V (x, b₂ :: b₁ :: bs) = true`. -/
@[category API, AMS 68]
theorem gameVal_two_eq_true_iff (V : List Bool × List Bool → Bool) (x bs : List Bool) :
    gameVal V x 2 bs = true ↔ ∃ b₁ : Bool, ∀ b₂ : Bool, V (x, b₂ :: b₁ :: bs) = true := by
  simp [gameVal, Bool.exists_bool, Bool.forall_bool]

/-- Sanity check: a $0$-ply game with the constant-false payoff evaluates to `false`. -/
@[category test, AMS 68]
theorem gameVal_zero_const_false (x : List Bool) :
    gameVal (fun _ => false) x 0 [] = false :=
  rfl

/-- Sanity check: a $0$-ply game with the constant-true payoff evaluates to `true`. -/
@[category test, AMS 68]
theorem gameVal_zero_const_true (x : List Bool) :
    gameVal (fun _ => true) x 0 [] = true :=
  rfl

end PvsPSPACE
