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
# Sylver coinage

Sylver coinage is a two-player misère impartial game invented by John H. Conway [Gu76, BCG82].
Players take turns naming positive integers that cannot be written as a sum of nonnegative
integer multiples of previously named integers; the player forced to name $1$ loses.

Because every strictly ascending chain of additive submonoids of $\mathbb{N}$ stabilizes, every
play of Sylver coinage terminates in finitely many moves. By Hutchings's theorem [BCG82], every
prime $p \ge 5$ is a winning opening move, whereas every composite number that is not $3$-smooth
(not of the form $2^i 3^j$) is a losing opening move (the second player wins by replying with a
prime factor $\ge 5$). The small $3$-smooth numbers $1, 2, 3, 4, 6, 8, 9, 12$ are all known to be
losing openings, and by Dickson's lemma at most finitely many $3$-smooth numbers can be winning
openings, yet it remains open whether any $3$-smooth number wins [BCG82, Si02].

In 2017, Conway offered a \$1,000 prize for determining the outcome of the smallest open case,
the opening move $16$ [Co17].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sylver_coinage)
- [Gu76] Guy, R. K., *Twenty questions concerning Conway's Sylver Coinage*.
  Amer. Math. Monthly 83 (8) (1976), 634–637.
- [BCG82] Berlekamp, E. R., Conway, J. H., and Guy, R. K., *Winning Ways for Your Mathematical
  Plays, Vol. II: Games in Particular*, Chapter 18: *The Emperor and His Money*.
  Academic Press (1982), 575–606.
- [Si02] Sicherman, G., *Theory and practice of Sylver coinage*. Integers 2 (2002), G2.
- [Co17] Conway, J. H., *Five \$1,000 Problems (Update 2017)*. OEIS (2017).
-/

@[expose] public section

namespace SylverCoinage

/-- A position `S : Finset ℕ` in Sylver coinage (the set of coins named so far) is winning for
the player to move if there exists a legal move `m ≥ 2` (not in the additive submonoid generated
by `S`) such that every legal reply `k ≥ 2` leaves a winning position for the first player.
Equivalently, a position with no legal moves `≥ 2` forces the player to move to name `1` and
lose. -/
inductive IsWinning : Finset ℕ → Prop
  | intro (S : Finset ℕ) (m : ℕ) (hm2 : 2 ≤ m)
      (hlegal : m ∉ AddSubmonoid.closure (S : Set ℕ))
      (hnext : ∀ k, 2 ≤ k → k ∉ AddSubmonoid.closure ((insert m S : Finset ℕ) : Set ℕ) →
        IsWinning (insert k (insert m S))) :
      IsWinning S

/-- An opening move `n : ℕ` is a winning opening move for the first player in Sylver coinage if
`n ≥ 2` (naming `1` loses immediately) and the resulting position `{n}` is losing for the
second player. -/
def IsWinningOpening (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ IsWinning ({n} : Finset ℕ)

/-- Every integer $m \ge 2$ is a nonnegative integer combination of $2$ and $3$. -/
@[category API, AMS 11 91]
lemma mem_closure_two_three {m : ℕ} (hm : 2 ≤ m) :
    m ∈ AddSubmonoid.closure (({2, 3} : Finset ℕ) : Set ℕ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      by_cases h2 : m = 2
      · subst h2
        exact AddSubmonoid.subset_closure (by simp)
      · by_cases h3 : m = 3
        · subst h3
          exact AddSubmonoid.subset_closure (by simp)
        · have hsub : m - 2 ∈ AddSubmonoid.closure (({2, 3} : Finset ℕ) : Set ℕ) :=
            ih (m - 2) (by omega) (by omega)
          have htwo : 2 ∈ AddSubmonoid.closure (({2, 3} : Finset ℕ) : Set ℕ) :=
            AddSubmonoid.subset_closure (by simp)
          have hadd := AddSubmonoid.add_mem _ hsub htwo
          rwa [Nat.sub_add_cancel (by omega)] at hadd

/-- The position $\{2, 3\}$ is losing for the player to move, since every integer $\ge 2$ is
already representable and the player is forced to name $1$. -/
@[category test, AMS 11 91]
theorem not_isWinning_two_three : ¬ IsWinning ({2, 3} : Finset ℕ) := by
  rintro ⟨_, m, hm2, hlegal, _⟩
  exact hlegal (mem_closure_two_three hm2)

/-- Opening with $1$ loses immediately by the misère rule. -/
@[category test, AMS 11 91]
theorem not_isWinningOpening_one : ¬ IsWinningOpening 1 := by
  rintro ⟨h, _⟩
  omega

/-- Opening with $2$ is a losing move: the second player replies with $3$, reaching $\{2, 3\}$. -/
@[category test, AMS 11 91]
theorem not_isWinningOpening_two : ¬ IsWinningOpening 2 := by
  rintro ⟨_, hnot⟩
  apply hnot
  refine IsWinning.intro {2} 3 (by omega) ?_ ?_
  · intro hmem
    have hdvd : ∀ x ∈ AddSubmonoid.closure (({2} : Finset ℕ) : Set ℕ), 2 ∣ x := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
      · intro y hy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        subst hy
        exact dvd_refl 2
      · exact dvd_zero 2
      · intro a b _ _ ha hb
        exact dvd_add ha hb
    have h23 : 2 ∣ 3 := hdvd 3 hmem
    omega
  · intro k hk2 hkmem
    exfalso
    have heq : (insert 3 ({2} : Finset ℕ)) = ({2, 3} : Finset ℕ) := by
      ext x
      simp [or_comm]
    rw [heq] at hkmem
    exact hkmem (mem_closure_two_three hk2)

/-- Opening with $3$ is a losing move: the second player replies with $2$, reaching $\{2, 3\}$. -/
@[category test, AMS 11 91]
theorem not_isWinningOpening_three : ¬ IsWinningOpening 3 := by
  rintro ⟨_, hnot⟩
  apply hnot
  refine IsWinning.intro {3} 2 (by omega) ?_ ?_
  · intro hmem
    have hdvd : ∀ x ∈ AddSubmonoid.closure (({3} : Finset ℕ) : Set ℕ), 3 ∣ x := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ ?_ ?_ hx
      · intro y hy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        subst hy
        exact dvd_refl 3
      · exact dvd_zero 3
      · intro a b _ _ ha hb
        exact dvd_add ha hb
    have h32 : 3 ∣ 2 := hdvd 2 hmem
    omega
  · intro k hk2 hkmem
    exfalso
    have heq : (insert 2 ({3} : Finset ℕ)) = ({2, 3} : Finset ℕ) := rfl
    rw [heq] at hkmem
    exact hkmem (mem_closure_two_three hk2)

/--
**Conway's \$1,000 Sylver coinage problem (2017).**

Is $16$ a winning opening move in Sylver coinage? It is the smallest open case among the
$3$-smooth numbers ($1, 2, 3, 4, 6, 8, 9, 12$ are all known to be losing openings) [Co17].
-/
@[category research open, question, AMS 11 91]
theorem isWinningOpening_sixteen : IsWinningOpening 16 := by
  sorry

/--
Does there exist any $3$-smooth number $2^i 3^j$ that is a winning opening move in Sylver coinage
[BCG82, Si02]?
-/
@[category research open, question, AMS 11 91]
theorem exists_three_smooth_winning_opening :
    ∃ i j : ℕ, IsWinningOpening (2 ^ i * 3 ^ j) := by
  sorry

end SylverCoinage
