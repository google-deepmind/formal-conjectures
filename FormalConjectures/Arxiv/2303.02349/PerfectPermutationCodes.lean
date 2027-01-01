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
# Perfect permutation codes of twice prime length

The Kendall $\tau$ distance counts the fewest adjacent swaps needed to turn one permutation
into another. A code is $1$-perfect when the closed balls of radius one about its codewords
partition the symmetric group. Abdollahi et al. conjecture that no such code exists in
$S_{2p}$ for prime $p\ge 3$. They propose proving this via the invertibility of a sum of
permutation matrices on the right cosets of a Young subgroup. The matrix assertion
fails at $p=3$, which leaves the general code assertion open.

* A. Abdollahi, J. Bagherian, F. Jafari, M. Khatami, F. Parvaresh and R. Sobhani,
  *New Upper Bounds on the Size of Permutation Codes Under Kendall $\tau$-Metric*,
  [arXiv:2303.02349](https://arxiv.org/abs/2303.02349), Definition 2.8 and Conjecture 3.8.
-/

@[expose] public section

namespace Arxiv.«2303.02349»

variable {n : ℕ}

/-- The received permutation is unchanged or two consecutive positions have been swapped.
Right multiplication by a transposition exchanges the entries at those positions. -/
def WithinOne (c π : Equiv.Perm (Fin n)) : Prop :=
  π = c ∨ ∃ i j : Fin n, i.val + 1 = j.val ∧ π = c * Equiv.swap i j

/-- Each received permutation has exactly one possible original codeword. -/
def IsOnePerfect (C : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ π, ∃! c ∈ C, WithinOne c π

/-- The center belongs to its own ball. -/
@[category API, AMS 5 94]
theorem withinOne_self (c : Equiv.Perm (Fin n)) : WithinOne c c :=
  Or.inl rfl

/-- The identity must be covered, so every perfect code is nonempty. -/
@[category API, AMS 5 94]
theorem IsOnePerfect.nonempty {C : Finset (Equiv.Perm (Fin n))} (h : IsOnePerfect C) :
    C.Nonempty := by
  obtain ⟨c, hc, _⟩ := (h 1).exists
  exact ⟨c, hc⟩

/-- In length three, the first and last positions are not adjacent. -/
@[category test, AMS 5 94]
theorem ends_not_adjacent : ¬ WithinOne 1 (Equiv.swap (0 : Fin 3) 2) := by
  unfold WithinOne
  decide +kernel

/-- The identity alone misses the reverse permutation in length three. -/
@[category test, AMS 5 94]
theorem singleton_not_perfect : ¬ IsOnePerfect {(1 : Equiv.Perm (Fin 3))} := by
  intro h
  obtain ⟨c, hc, hnear⟩ := (h (Equiv.swap 0 2)).exists
  rw [Finset.mem_singleton.mp hc] at hnear
  exact ends_not_adjacent hnear

attribute [local instance] fintypePerm

/-- In length two, both codewords cover the identity. -/
@[category test, AMS 5 94]
theorem overlapping_balls : ¬ IsOnePerfect {1, Equiv.swap (0 : Fin 2) 1} := by
  unfold IsOnePerfect ExistsUnique WithinOne
  decide +kernel

/-- The balls about $123$ and $321$ partition $S_3$. -/
@[category test, AMS 5 94]
theorem perfect_three : IsOnePerfect {1, Equiv.swap (0 : Fin 3) 2} := by
  unfold IsOnePerfect ExistsUnique WithinOne
  decide +kernel

/-- For $p=3$, label the three blocks of size two by $0,1,2$. A right coset $Hσ$
is encoded by the six block labels of $σ(0),…,σ(5)$, each occurring twice.
Right multiplication by an adjacent transposition swaps consecutive labels. -/
def cosetWeight (a b c d e f : Fin 3) : ℤ :=
  let δ (x y : Fin 3) : ℤ := if x = y then 1 else 0
  δ a b * (δ c f * δ d e - δ c e * δ d f) +
    δ a c * (δ b d * δ e f - δ b f * δ d e) +
    δ b c * (δ a e * δ d f - δ a d * δ e f) +
    δ c e * δ a d * δ b f - δ c f * δ b d * δ a e

/-- A counterexample to the matrix assertion of Conjecture 3.8 at $p=3$.
The word $001212$ witnesses nonvanishing. The identity and the five adjacent
swaps give the six summands, including repetitions when a swap fixes a word.
The kernel identity holds even without the multiplicity restriction on the labels. -/
@[category test, AMS 5 94]
theorem cosetWeight_counterexample :
    cosetWeight 0 0 1 2 1 2 ≠ 0 ∧
    ∀ a b c d e f : Fin 3,
      cosetWeight a b c d e f + cosetWeight b a c d e f + cosetWeight a c b d e f +
      cosetWeight a b d c e f + cosetWeight a b c e d f + cosetWeight a b c d f e = 0 := by
  constructor
  · decide
  intro a b c d e f
  simp only [cosetWeight, eq_comm]
  ring

/-- The code assertion of Conjecture 3.8. For each prime $p\ge 3$, there is no
$1$-perfect permutation code of length $2p$ in the Kendall $\tau$ metric. -/
@[category research open, AMS 5 94]
theorem no_perfect_code_twice_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ ∃ C : Finset (Equiv.Perm (Fin (2 * p))), IsOnePerfect C := by
  sorry

end Arxiv.«2303.02349»
