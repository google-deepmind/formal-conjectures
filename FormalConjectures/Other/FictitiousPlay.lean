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
# Universal convergence of fictitious play

[We-Solve, Econ-11](https://we-solve.github.io/problems/characterizing-universal-convergence-of-fictitious-play/)
asks for a characterization in terms of the payoff arrays of a finite game. It specializes
the fifth theoretical question in [Li et al.](https://arxiv.org/abs/2312.11063).

Two proposed variants ask about the complexity of the class at each fixed game size.
The Borel question is motivated by the coanalytic upper bound claimed in
[an unverified contribution to Econ-11](https://we-solve.github.io/contributions/characterizing-universal-convergence-of-fictitious-play/attempt-3/r1/).
The semialgebraic question asks whether finitely many polynomial sign tests suffice.
Econ-11 itself does not impose either restriction.
-/

@[expose] public section

open Convexity Filter

namespace FictitiousPlay

variable {n : ℕ+}

/-- Player $i$ has $m_i$ pure actions. All player and action counts are positive. -/
abbrev Pure (m : Fin n → ℕ+) := (i : Fin n) → Fin (m i)

/-- A real payoff for each player at every joint pure action. -/
abbrev Payoff (m : Fin n → ℕ+) := Fin n → Pure m → ℝ

/-- A profile of independent mixed strategies, including boundary points. -/
abbrev Profile (m : Fin n → ℕ+) := (i : Fin n) → StdSimplex ℝ (Fin (m i))

variable {m : Fin n → ℕ+}

/-- The multilinear extension of the payoff array. -/
noncomputable def expected (u : Payoff m) (x : Profile m) (i : Fin n) : ℝ :=
  ∑ a : Pure m, u i a * ∏ j, (x j).weights (a j)

/-- No player can profit by switching to another mixed strategy. -/
def IsNash (u : Payoff m) (x : Profile m) : Prop :=
  ∀ (i : Fin n) (y : StdSimplex ℝ (Fin (m i))),
    expected u (Function.update x i y) i ≤ expected u x i

/-- The payoff to player $i$ from playing $b$ against the other players' marginals. -/
noncomputable def purePayoff (u : Payoff m) (x : Profile m) (i : Fin n) (b : Fin (m i)) : ℝ :=
  expected u (Function.update x i (StdSimplex.single b)) i

/-- Index $k$ represents time $t=k+1$. The initial profile has weight one. At each step
all players best respond to the same profile, and each can choose any maximizer. -/
def IsPath (u : Payoff m) (x : ℕ → Profile m) : Prop :=
  ∀ k : ℕ, ∃ a : Pure m, ∀ i : Fin n,
    (∀ b, purePayoff u (x k) i b ≤ purePayoff u (x k) i (a i)) ∧
    ∀ b, (x (k + 1) i).weights b =
      (((k : ℝ) + 1) * (x k i).weights b + if b = a i then 1 else 0) / (k + 2 : ℝ)

/-- Every legal path eventually lies within each positive Euclidean distance of the Nash set.
The nearby equilibrium may vary with time. Each path has its own convergence time. -/
def UniversallyConvergent (u : Payoff m) : Prop :=
  ∀ x : ℕ → Profile m, IsPath u x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∃ z : Profile m, IsNash u z ∧
      Real.sqrt (∑ i, ∑ b, ((x k i).weights b - (z i).weights b) ^ 2) < ε

/-- A constant pure profile gives a legal path when all payoffs vanish. -/
@[category test, AMS 91]
theorem zero_path (a : Pure m) :
    IsPath (0 : Payoff m) (fun _ i ↦ StdSimplex.single (a i)) := by
  intro k
  refine ⟨a, fun i ↦ ⟨by simp [purePayoff, expected], fun b ↦ ?_⟩⟩
  simp only [StdSimplex.weights_single, Finsupp.single_eq_pi_single, Pi.single_apply]
  split
  · rw [eq_div_iff (by positivity)]
    ring
  · simp

/-- Even with ties at every step, the entire profile space is Nash in the zero game. -/
@[category test, AMS 91]
theorem zero_converges (m : Fin n → ℕ+) : UniversallyConvergent (0 : Payoff m) := by
  intro x _ ε hε
  exact Eventually.of_forall fun k ↦ ⟨x k, by simp [IsNash, expected], by simpa using hε⟩

/-- The sought class of payoff arrays for each choice of player and action counts. -/
def classification.answer (n : ℕ+) (m : Fin n → ℕ+) : Set (Payoff m) := sorry

/-- **We-Solve Econ-11.** Which payoff arrays make simultaneous fictitious play approach
the Nash set from every initial profile under every legal choice of best responses?
The answer should identify structural conditions on payoffs. Repeating the path
quantifiers in the answer does not give such a characterization. -/
@[category research open, question value, AMS 37 91]
theorem classification :
    ∀ (n : ℕ+) (m : Fin n → ℕ+),
      {u : Payoff m | UniversallyConvergent u} = classification.answer n m := by
  sorry

/-- **Proposed variant.** For each fixed game size, is the class of universally convergent
payoff arrays Borel in the finite-dimensional real payoff space? -/
@[category research open, question, AMS 3 37 91]
theorem classification.variants.borel :
    ∀ (n : ℕ+) (m : Fin n → ℕ+),
      @MeasurableSet (Payoff m) (borel (Payoff m)) {u | UniversallyConvergent u} := by
  sorry

/-- A semialgebraic class of games is a finite union of sets cut out by finitely many
polynomial equations and strict inequalities. Each variable indexes a player and a joint
pure action, so it represents one entry of the payoff array. -/
def IsSemialgebraic (S : Set (Payoff m)) : Prop :=
  ∃ (k : ℕ) (eqs pos : Fin k → Finset (MvPolynomial (Fin n × Pure m) ℝ)),
    S = ⋃ j, {u | (∀ p ∈ eqs j, MvPolynomial.eval (Function.uncurry u) p = 0) ∧
      ∀ p ∈ pos j, 0 < MvPolynomial.eval (Function.uncurry u) p}

/-- A strict sign test on a single payoff entry defines a semialgebraic class. -/
@[category test, AMS 14 91]
theorem isSemialgebraic_pos (i : Fin n) (a : Pure m) :
    IsSemialgebraic {u : Payoff m | 0 < u i a} := by
  refine ⟨1, fun _ ↦ ∅, fun _ ↦ {MvPolynomial.X (i, a)}, ?_⟩
  ext u
  simp [Function.uncurry]

/-- **Proposed variant.** For every fixed number of players and fixed action counts,
is the class of payoff arrays with universal convergence of simultaneous fictitious play
semialgebraic? The polynomials may depend on the game size and have real coefficients. -/
@[category research open, question, AMS 14 37 91]
theorem classification.variants.semialgebraic :
    ∀ (n : ℕ+) (m : Fin n → ℕ+),
      IsSemialgebraic {u : Payoff m | UniversallyConvergent u} := by
  sorry

end FictitiousPlay
