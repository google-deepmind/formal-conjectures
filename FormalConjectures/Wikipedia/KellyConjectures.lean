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
# Kelly's conjectures on Condorcet winner proportions (1974)

In social choice theory and probabilistic combinatorics, **Kelly's conjectures** are two
monotonicity claims proposed by Jerry S. Kelly [Ke74, Ke86] on the probability $C(m, n)$ that a
Condorcet winner exists among $m$ alternatives when $n$ voters each independently choose a
uniformly random strict linear ranking (the *impartial culture* model):

- **Alternative monotonicity**: $C(m + 1, n) < C(m, n)$ for all $m \ge 3$ and $n = 3$ or $n \ge 5$.
- **Two-voter monotonicity**: $C(m, n + 2) < C(m, n)$ for all $m \ge 3$ and $n = 1$ or $n \ge 3$.

Here $C(m, n)$ uses the parity-dependent tie convention: for odd $n$ a strict majority is
required (no pairwise ties are possible), while for even $n$ weak Condorcet winners (receiving at
least $n / 2$ votes in every pairwise comparison) are counted. Both conventions are unified by the
single inequality $n \le 2 \cdot |\{i : x \succ_i y\}|$.

Fishburn, Gehrlein, and Maskin [FGM79] proved both conjectures for several infinite families of
parameters, including $n = 3$ and $m = 3$ (odd $n$). Kim and Shin [KS26] claim a proof of both
conjectures for every odd number of voters. The cases of even $n$ (weak Condorcet winners) remain
open.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Kelly%27s_conjectures)
* [Ke74] Kelly, J. S. (1974). "Voting anomalies, the number of voters, and the number of
  alternatives." *Econometrica* 42(2), pp. 239--251.
* [FGM79] Fishburn, P. C., Gehrlein, W. V. and Maskin, E. (1979). "Condorcet proportions and
  Kelly's conjectures." *Discrete Applied Mathematics* 1(4), pp. 229--252.
* [Ke86] Kelly, J. S. (1986). "Condorcet winner proportions." *Social Choice and Welfare* 3(4),
  pp. 311--314.
* [Ge06] Gehrlein, W. V. (2006). *Condorcet's Paradox*. Springer, Berlin.
* [KS26] Kim, S. and Shin, H. (2026). "Kelly's conjectures on Condorcet winner probabilities for
  odd electorates." [arXiv:2610.29904](https://arxiv.org/abs/2610.29904)
-/

@[expose] public section

namespace KellyConjectures

/-- A **preference profile** of `n` voters over `m` alternatives. Each voter `i : Fin n` assigns
a strict linear ranking `p i : Equiv.Perm (Fin m)`, where `p i x < p i y` means voter `i` ranks
alternative `x` strictly above alternative `y` (rank `0` is the top choice). -/
abbrev Profile (m n : ℕ) := Fin n → Equiv.Perm (Fin m)

/-- An alternative `x : Fin m` is a **Condorcet winner** in profile `p` (under Kelly's
parity-dependent convention) if for every rival `y ≠ x`, at least half of the voters rank `x`
strictly above `y`. For odd `n` this is equivalent to a strict majority (`n < 2 * count`);
for even `n` it counts weak Condorcet winners (`n ≤ 2 * count`). -/
def IsCondorcetWinner {m n : ℕ} (p : Profile m n) (x : Fin m) : Prop :=
  ∀ y : Fin m, y ≠ x → n ≤ 2 * (Finset.univ.filter fun i : Fin n => p i x < p i y).card

instance {m n : ℕ} (p : Profile m n) (x : Fin m) : Decidable (IsCondorcetWinner p x) := by
  unfold IsCondorcetWinner
  infer_instance

/-- A profile `p` **has a Condorcet winner** if some alternative `x` is a Condorcet winner. -/
def HasCondorcetWinner {m n : ℕ} (p : Profile m n) : Prop :=
  ∃ x : Fin m, IsCondorcetWinner p x

instance {m n : ℕ} (p : Profile m n) : Decidable (HasCondorcetWinner p) := by
  unfold HasCondorcetWinner
  infer_instance

/-- **Kelly's proportion** $C(m, n)$: the fraction of all $(m!)^n$ preference profiles of `n`
voters over `m` alternatives that have a Condorcet winner. -/
noncomputable def condorcetProportion (m n : ℕ) : ℝ :=
  ((Finset.univ.filter fun p : Profile m n => HasCondorcetWinner p).card : ℝ) /
    (Fintype.card (Profile m n) : ℝ)

/--
**Kelly's alternative-monotonicity conjecture (1974), odd number of voters.**

For every $m \ge 3$ and every odd $n$ with $n = 3$ or $n \ge 5$, increasing the number of
alternatives by one strictly decreases the probability that a Condorcet winner exists under
impartial culture:
$$C(m + 1, n) < C(m, n).$$

Kim and Shin [KS26] claim a proof of this case for every odd $n$.

*References:* [Ke74], [KS26].
-/
@[category research solved, AMS 5 91]
theorem kelly_conjecture_alternatives.variants.odd :
    ∀ m n : ℕ, 3 ≤ m → Odd n → (n = 3 ∨ 5 ≤ n) →
      condorcetProportion (m + 1) n < condorcetProportion m n := by
  sorry

/--
**Kelly's alternative-monotonicity conjecture (1974), even number of voters.**

For every $m \ge 3$ and every even $n \ge 5$, increasing the number of alternatives by one
strictly decreases the probability that a (weak) Condorcet winner exists under impartial culture:
$$C(m + 1, n) < C(m, n).$$

This case remains open.

*References:* [Ke74], [FGM79].
-/
@[category research open, AMS 5 91]
theorem kelly_conjecture_alternatives.variants.even :
    ∀ m n : ℕ, 3 ≤ m → Even n → 5 ≤ n →
      condorcetProportion (m + 1) n < condorcetProportion m n := by
  sorry

/--
**Kelly's two-voter-monotonicity conjecture (1974), odd number of voters.**

For every $m \ge 3$ and every odd $n \ge 1$, adding two voters strictly decreases the
probability that a Condorcet winner exists under impartial culture:
$$C(m, n + 2) < C(m, n).$$

Kim and Shin [KS26] claim a proof of this case for every odd $n$.

*References:* [Ke74], [KS26].
-/
@[category research solved, AMS 5 91]
theorem kelly_conjecture_voters.variants.odd :
    ∀ m n : ℕ, 3 ≤ m → Odd n →
      condorcetProportion m (n + 2) < condorcetProportion m n := by
  sorry

/--
**Kelly's two-voter-monotonicity conjecture (1974), even number of voters.**

For every $m \ge 3$ and every even $n \ge 3$, adding two voters strictly decreases the
probability that a (weak) Condorcet winner exists under impartial culture:
$$C(m, n + 2) < C(m, n).$$

This case remains open.

*References:* [Ke74], [FGM79].
-/
@[category research open, AMS 5 91]
theorem kelly_conjecture_voters.variants.even :
    ∀ m n : ℕ, 3 ≤ m → Even n → 3 ≤ n →
      condorcetProportion m (n + 2) < condorcetProportion m n := by
  sorry

/-- For odd `n`, a Condorcet winner is unique: at most one alternative can beat every rival. -/
@[category test, AMS 5 91]
theorem isCondorcetWinner_unique_of_odd {m n : ℕ} (hn : Odd n) (p : Profile m n)
    {x y : Fin m} (hx : IsCondorcetWinner p x) (hy : IsCondorcetWinner p y) : x = y := by
  by_contra hxy
  have h1 := hx y (Ne.symm hxy)
  have h2 := hy x hxy
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => p i x < p i y)
      (Finset.univ.filter fun i : Fin n => p i y < p i x) := by
    rw [Finset.disjoint_filter]
    intro i _ hlt1 hlt2
    exact lt_asymm hlt1 hlt2
  have hsum :
      (Finset.univ.filter fun i : Fin n => p i x < p i y).card +
      (Finset.univ.filter fun i : Fin n => p i y < p i x).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rcases hn with ⟨k, rfl⟩
  omega

/-- With a single voter ($n = 1$) and $m \ge 1$ alternatives, the voter's top-ranked alternative
is always a Condorcet winner, so $C(m, 1) = 1$. -/
@[category test, AMS 5 91]
theorem condorcetProportion_one_voter (m : ℕ) (hm : 1 ≤ m) :
    condorcetProportion m 1 = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold condorcetProportion
  have hall : ∀ p : Profile m 1, HasCondorcetWinner p := by
    intro p
    refine ⟨(p 0).symm ⟨0, hm⟩, fun y hy => ?_⟩
    have hlt : p 0 ((p 0).symm ⟨0, hm⟩) < p 0 y := by
      simp only [Equiv.apply_symm_apply]
      have hne : (⟨0, hm⟩ : Fin m) ≠ p 0 y := by
        intro heq
        apply hy
        have := congrArg (p 0).symm heq
        simpa using this.symm
      exact Nat.pos_of_ne_zero (by simpa [Fin.ext_iff] using hne.symm)
    have hmem : (0 : Fin 1) ∈ Finset.univ.filter (fun i : Fin 1 => p i ((p 0).symm ⟨0, hm⟩) < p i y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hpos : 1 ≤ (Finset.univ.filter (fun i : Fin 1 => p i ((p 0).symm ⟨0, hm⟩) < p i y)).card :=
      Finset.one_le_card.mpr ⟨0, hmem⟩
    omega
  rw [Finset.filter_true_of_mem (fun p _ => hall p), Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card (Profile m 1) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Profile m 1)
  exact div_self hpos.ne'

/-- With two alternatives ($m = 2$) and any $n \ge 1$ voters, at least one of the two alternatives
is ranked first by at least half the voters, so $C(2, n) = 1$. -/
@[category test, AMS 5 91]
theorem condorcetProportion_two_alternatives (n : ℕ) :
    condorcetProportion 2 n = 1 := by
  unfold condorcetProportion
  have hall : ∀ p : Profile 2 n, HasCondorcetWinner p := by
    intro p
    set A := Finset.univ.filter fun i : Fin n => p i 0 < p i 1
    set B := Finset.univ.filter fun i : Fin n => p i 1 < p i 0
    have hunion : A ∪ B = Finset.univ := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : p i 0 ≠ p i 1 := (p i).injective.ne (by decide)
      exact lt_or_gt_of_ne hne
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact lt_asymm h1 h2
    have hsum : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    by_cases hA : n ≤ 2 * A.card
    · refine ⟨0, fun y hy => ?_⟩
      fin_cases y
      · exact (hy rfl).elim
      · exact hA
    · refine ⟨1, fun y hy => ?_⟩
      fin_cases y
      · change n ≤ 2 * B.card; omega
      · exact (hy rfl).elim
  rw [Finset.filter_true_of_mem (fun p _ => hall p), Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card (Profile 2 n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Profile 2 n)
  exact div_self hpos.ne'

/-- The classical three-voter Condorcet paradox profile $(abc, bca, cab)$ on $3$ alternatives. -/
def condorcetCycle3 : Profile 3 3
  | 0 => Equiv.refl (Fin 3)
  | 1 => ⟨fun x => x + 1, fun x => x - 1, fun x => by simp, fun x => by simp⟩
  | 2 => ⟨fun x => x + 2, fun x => x - 2, fun x => by simp, fun x => by simp⟩

/-- The classical Condorcet cycle profile has no Condorcet winner. -/
@[category test, AMS 5 91]
theorem condorcetCycle3_no_winner : ¬ HasCondorcetWinner condorcetCycle3 := by
  decide

/-- Because the Condorcet cycle occurs among 3-voter, 3-alternative profiles, $C(3, 3) < 1$. -/
@[category test, AMS 5 91]
theorem condorcetProportion_three_three_lt_one : condorcetProportion 3 3 < 1 := by
  unfold condorcetProportion
  have hpos : (0 : ℝ) < (Fintype.card (Profile 3 3) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Profile 3 3)
  rw [div_lt_one hpos]
  have hlt : (Finset.univ.filter fun p : Profile 3 3 => HasCondorcetWinner p).card <
      Fintype.card (Profile 3 3) := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
      have hmem : condorcetCycle3 ∈ Finset.univ.filter (fun p : Profile 3 3 => HasCondorcetWinner p) := by
        rw [h]; exact Finset.mem_univ _
      exact condorcetCycle3_no_winner (Finset.mem_filter.mp hmem).2)
  exact_mod_cast hlt

end KellyConjectures
