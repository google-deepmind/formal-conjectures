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
# Erdős Problem 872

This file states Erdős Problem 872 for the primitive-set saturation game on $\{2, \dots, n\}$.
The game value `L n` is defined by a finite minimax recursion: Prolonger moves first and maximizes
the final size of the claimed primitive set, while Shortener minimizes it.

The problem statement does not fix the turn order. This file fixes Prolonger to move first,
following the convention used in the forum discussion of the problem. The choice is not cosmetic:
computational data suggests the Shortener-first value tracks $\pi(n)$ while the Prolonger-first
value grows linearly, and the questions below concern the Prolonger-first quantity.

*References:*
- [erdosproblems.com/872](https://www.erdosproblems.com/872)
- [erdosproblems.com/forum/thread/872](https://www.erdosproblems.com/forum/thread/872)
-/

@[expose] public section

open Filter

namespace Erdos872

noncomputable section

/-- A primitive subset of $\{2, \dots, n\}$ is a set in which no element divides another.
The quantified divisibility condition is one-sided because the variables range over all ordered
pairs of distinct elements. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/- The two-player primitive-set saturation game on `{2, ..., n}`.

A position records the already claimed set and the unclaimed pool. A legal move chooses `x` from
the pool such that adding `x` keeps the claimed set primitive. The next position inserts `x` into
the claimed set and erases `x` from the pool. Elements that have become illegal are left in the
pool, but `legalMoves` filters them out at the next turn. Thus the game ends exactly when no
unclaimed element can be legally added, and the pool cardinality strictly decreases after every
played move.
-/

/-- A game position consists of the already claimed set and the still unclaimed pool. -/
structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

/-- The legal moves from a position: unclaimed elements whose insertion preserves primitiveness. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- Membership in `legalMoves`: a legal move is a pool element whose insertion preserves
primitiveness. -/
@[category API, AMS 5]
lemma mem_legalMoves {n : ℕ} {p : GamePos n} {x : ℕ} :
    x ∈ legalMoves p ↔ x ∈ p.pool ∧ IsPrimitive n (insert x p.claimed) := by
  classical
  simp [legalMoves]

/-- Apply a move by claiming `x` and removing it from the unclaimed pool.

This function is intentionally total: if `x` is not legal, it still returns the formal position
obtained by inserting and erasing `x`. The minimax recursion below only calls it for
`x ∈ legalMoves p`. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- The empty starting position on $\{2, \dots, n\}$. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Auxiliary finite minimax recursion with an explicit fuel bound.

At a Prolonger turn (`turn = true`) the recursion takes the maximum over legal moves; at a
Shortener turn (`turn = false`) it takes the minimum. If there are no legal moves, or the fuel is
exhausted, it returns the current final size `p.claimed.card`. Starting with fuel `p.pool.card` is
sufficient because every played move erases the chosen pool element. -/
def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

/-- Each move claims exactly one pool element, so the minimax value never exceeds the number of
already claimed elements plus the number of still unclaimed elements. -/
@[category API, AMS 5]
lemma gameValueAux_le {n : ℕ} (fuel : ℕ) (turn : Bool) (p : GamePos n) :
    gameValueAux fuel turn p ≤ p.claimed.card + p.pool.card := by
  induction fuel generalizing turn p with
  | zero =>
    simp only [gameValueAux]
    exact Nat.le_add_right _ _
  | succ fuel ih =>
    have key : ∀ x ∈ legalMoves p,
        gameValueAux fuel (!turn) (applyMove p x) ≤ p.claimed.card + p.pool.card := by
      intro x hx
      have hxpool : x ∈ p.pool := (mem_legalMoves.mp hx).1
      have h1 : (insert x p.claimed).card ≤ p.claimed.card + 1 := Finset.card_insert_le _ _
      have h2 : (p.pool.erase x).card = p.pool.card - 1 := Finset.card_erase_of_mem hxpool
      have h3 : 0 < p.pool.card := Finset.card_pos.mpr ⟨x, hxpool⟩
      have h4 : gameValueAux fuel (!turn) (applyMove p x) ≤
          (insert x p.claimed).card + (p.pool.erase x).card := ih (!turn) (applyMove p x)
      omega
    have key' : ∀ v ∈ (legalMoves p).image
        (fun x => gameValueAux fuel (!turn) (applyMove p x)),
        v ≤ p.claimed.card + p.pool.card := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact key x hx
    simp only [gameValueAux]
    split_ifs with h ht
    · exact Finset.max'_le _ _ _ key'
    · exact key' _ (Finset.min'_mem _ _)
    · exact Nat.le_add_right _ _

/-- The minimax value of the primitive-set saturation game from `p`, with Prolonger to move.

This is a genuine game-value definition rather than an uninterpreted placeholder. It unfolds the
finite game tree up to `p.pool.card` moves; at each node Prolonger maximizes and Shortener
minimizes the eventual terminal cardinality. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- The Erdős primitive-set game length on $\{2, \dots, n\}$. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

/- ## Erdős Problem 872

The problem asks for asymptotic lower bounds on `L(n)`. Two specific targets are stated. -/

namespace PartsIArith

/-
# Arithmetic Decomposition into Self-Rough Divisors

We prove `exists_selfRough_cover`: for every `A ≥ 2`, `ε > 0`, and sufficiently large `N`,
there is a finite set `T ⊆ [1..N]` of self-rough tags `t` satisfying
`A ≤ N / t ≤ Nat.sqrt N` and `∀ p, p.Prime → p ∣ t → N / t < p`
whose multiples cover all but at most `ε * N` integers in `[1..N]`.

100% elementary proof (no Selberg sieve):
1. Maximal `K`-dense prefix factorization `x = aPart K x * tPart K x`.
2. Piece 1 (`x ≤ δ N`): floor bound.
3. Piece 2 (`aPart K x ≤ A`): fixed-modulus primorial period bound + finite Euler product.
4. Piece 3 (`aPart K x > δ √N`): `primorial_le_four_pow` → Mertens upper bound
   `∑_{p ≤ N} 1/p ≤ log(log N) + 4` → Turán's 1934 second-moment bound on `ω(x)` + square-bad filter.
-/

/- ### Section 1: Maximal `K`-dense prefix factorization -/

/-- Absorb primes `p` from a sorted prime list while `p ≤ K * acc`. -/
def densePrefix (K : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | acc, [] => (acc, [])
  | acc, p :: ps =>
    if p ≤ K * acc then densePrefix K (acc * p) ps
    else (acc, p :: ps)

@[category API, AMS 5 11 91]
lemma densePrefix_mul_prod (K : ℕ) :
    ∀ (ps : List ℕ) (acc : ℕ),
      (densePrefix K acc ps).1 * (densePrefix K acc ps).2.prod = acc * ps.prod
  | [], acc => by simp [densePrefix]
  | p :: ps, acc => by
    simp only [densePrefix]
    split_ifs with h
    · rw [densePrefix_mul_prod K ps (acc * p), List.prod_cons, mul_assoc]
    · simp [List.prod_cons]

@[category API, AMS 5 11 91]
lemma densePrefix_rough (K : ℕ) :
    ∀ (ps : List ℕ) (acc : ℕ),
      ps.Pairwise (· ≤ ·) → ∀ q ∈ (densePrefix K acc ps).2, K * (densePrefix K acc ps).1 < q
  | [], acc, _, q, hq => by simp [densePrefix] at hq
  | p :: ps, acc, hsort, q, hq => by
    simp only [densePrefix] at hq ⊢
    split_ifs with h
    · rw [if_pos h] at hq
      exact densePrefix_rough K ps (acc * p) (List.pairwise_cons.mp hsort).2 q hq
    · rw [if_neg h] at hq
      have hlt : K * acc < p := Nat.lt_of_not_le h
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hlt
      · exact lt_of_lt_of_le hlt ((List.pairwise_cons.mp hsort).1 q hq')

@[category API, AMS 5 11 91]
lemma densePrefix_mem_subset (K : ℕ) :
    ∀ (ps : List ℕ) (acc : ℕ) (q : ℕ), q ∈ (densePrefix K acc ps).2 → q ∈ ps
  | [], acc, q, hq => by simp [densePrefix] at hq
  | p :: ps, acc, q, hq => by
    simp only [densePrefix] at hq
    split_ifs at hq with h
    · exact List.mem_cons_of_mem p (densePrefix_mem_subset K ps (acc * p) q hq)
    · exact hq

@[category API, AMS 5 11 91]
lemma densePrefix_length_le (K : ℕ) :
    ∀ (ps : List ℕ) (acc : ℕ), (densePrefix K acc ps).2.length ≤ ps.length
  | [], acc => by simp [densePrefix]
  | p :: ps, acc => by
    simp only [densePrefix]
    split_ifs with h
    · exact le_trans (densePrefix_length_le K ps (acc * p)) (Nat.le_succ _)
    · exact le_rfl

@[category API, AMS 5 11 91]
lemma densePrefix_growth (K : ℕ) (hK : 1 ≤ K) :
    ∀ (ps : List ℕ) (acc : ℕ),
      K * (densePrefix K acc ps).1 ≤
        (K * acc) ^ (2 ^ (ps.length - (densePrefix K acc ps).2.length))
  | [], acc => by simp [densePrefix]
  | p :: ps, acc => by
    simp only [densePrefix]
    split_ifs with h
    · have hlen : (densePrefix K (acc * p) ps).2.length ≤ ps.length :=
        densePrefix_length_le K ps (acc * p)
      have hsub : (p :: ps).length - (densePrefix K (acc * p) ps).2.length =
          (ps.length - (densePrefix K (acc * p) ps).2.length) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hsub, pow_succ', pow_mul]
      have hih := densePrefix_growth K hK ps (acc * p)
      have hbase : K * (acc * p) ≤ (K * acc) ^ 2 := by
        calc K * (acc * p) = (K * acc) * p := by ring
          _ ≤ (K * acc) * (K * acc) := Nat.mul_le_mul_left _ h
          _ = (K * acc) ^ 2 := by ring
      exact le_trans hih (Nat.pow_le_pow_left hbase _)
    · simp

/-- The maximal `K`-dense part of `x`. -/
def aPart (K x : ℕ) : ℕ :=
  (densePrefix K 1 x.primeFactorsList).1

/-- The `K`-rough cofactor of `x`. -/
def tPart (K x : ℕ) : ℕ :=
  (densePrefix K 1 x.primeFactorsList).2.prod

@[category API, AMS 5 11 91]
lemma aPart_mul_tPart (K x : ℕ) (hx : x ≠ 0) : aPart K x * tPart K x = x := by
  unfold aPart tPart
  rw [densePrefix_mul_prod, one_mul, Nat.prod_primeFactorsList hx]

@[category API, AMS 5 11 91]
lemma aPart_pos (K x : ℕ) (hx : x ≠ 0) : 1 ≤ aPart K x := by
  by_contra h
  have ha0 : aPart K x = 0 := by omega
  have hmul := aPart_mul_tPart K x hx
  rw [ha0, zero_mul] at hmul
  exact hx hmul.symm

@[category API, AMS 5 11 91]
lemma tPart_pos (K x : ℕ) (hx : x ≠ 0) : 1 ≤ tPart K x := by
  by_contra h
  have ht0 : tPart K x = 0 := by omega
  have hmul := aPart_mul_tPart K x hx
  rw [ht0, mul_zero] at hmul
  exact hx hmul.symm

@[category API, AMS 5 11 91]
lemma tPart_dvd (K x : ℕ) (hx : x ≠ 0) : tPart K x ∣ x :=
  ⟨aPart K x, by rw [mul_comm, aPart_mul_tPart K x hx]⟩

@[category API, AMS 5 11 91]
lemma tPart_le (K x : ℕ) (hx : x ≠ 0) : tPart K x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (tPart_dvd K x hx)

@[category API, AMS 5 11 91]
lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd one_pos h) (not_le_of_gt hp.one_lt)
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases prime_dvd_list_prod hp ht with ⟨q, hq, hdiv⟩
      exact ⟨q, List.mem_cons_of_mem a hq, hdiv⟩

@[category API, AMS 5 11 91]
lemma tPart_prime_gt (K x p : ℕ) (hp : p.Prime) (hdvd : p ∣ tPart K x) :
    K * aPart K x < p := by
  unfold tPart at hdvd
  rcases prime_dvd_list_prod hp hdvd with ⟨q, hq_mem, hpq⟩
  have hq_in : q ∈ x.primeFactorsList := densePrefix_mem_subset K _ 1 q hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq_in
  have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
  subst hp_eq_q
  exact densePrefix_rough K x.primeFactorsList 1 (Nat.primeFactorsList_sorted x).pairwise p hq_mem

@[category API, AMS 5 11 91]
lemma aPart_le_pow_two_pow (K x : ℕ) (hK : 1 ≤ K) :
    aPart K x ≤ K ^ (2 ^ x.primeFactorsList.length) := by
  have h1 := densePrefix_growth K hK x.primeFactorsList 1
  rw [mul_one] at h1
  have h2 : aPart K x ≤ K * aPart K x := Nat.le_mul_of_pos_left _ hK
  have h3 : x.primeFactorsList.length - (densePrefix K 1 x.primeFactorsList).2.length ≤
      x.primeFactorsList.length := Nat.sub_le _ _
  have h4 : 2 ^ (x.primeFactorsList.length - (densePrefix K 1 x.primeFactorsList).2.length) ≤
      2 ^ x.primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) h3
  exact le_trans h2 (le_trans h1 (Nat.pow_le_pow_right hK h4))

/- ### Section 2: Elementary rough-number bound via primorial period & finite Euler product -/

/-- Primes in `[1, z]`. -/
def primesUpTo (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Nat.Prime

@[category API, AMS 5 11 91]
lemma primesUpTo_eq_range (z : ℕ) :
    primesUpTo z = (Finset.range (z + 1)).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hlt⟩, hp⟩

@[category API, AMS 5 11 91]
lemma prod_primesUpTo_eq_primorial (z : ℕ) :
    ∏ p ∈ primesUpTo z, p = primorial z := by
  rw [primesUpTo_eq_range, primorial]

@[category API, AMS 5 11 91]
lemma primorial_pos (z : ℕ) : 0 < primorial z := by
  rw [← prod_primesUpTo_eq_primorial]
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

@[category API, AMS 5 11 91]
lemma totient_prod_primes :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (Nat.totient (∏ p ∈ S, p) : ℝ) / (∏ p ∈ S, p : ℝ) =
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      rw [Nat.Prime.coprime_iff_not_dvd ha_prime]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff ha_prime.prime] at hdvd
      rcases hdvd with ⟨q, hqs, haq⟩
      have hq_prime := hs_prime q hqs
      have := (Nat.prime_dvd_prime_iff_eq ha_prime hq_prime).mp haq
      exact ha (this ▸ hqs)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime ha_prime]
    push_cast
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_prime.pos
    have ha_ge : 1 ≤ a := ha_prime.one_le
    rw [mul_div_mul_comm, ih hs_prime]
    congr 1
    rw [Nat.cast_sub ha_ge, Nat.cast_one, sub_div, div_self (ne_of_gt ha_pos)]

@[category API, AMS 5 11 91]
lemma card_coprime_Icc_le (X M : ℕ) (hM : 1 ≤ M) :
    ((Finset.Icc 1 X).filter (fun t => Nat.Coprime t M)).card ≤
      (X / M + 1) * Nat.totient M := by
  let S := (Finset.Icc 1 X).filter (fun t => Nat.Coprime t M)
  let B : ℕ → Finset ℕ := fun q =>
    (Finset.Ico (q * M) ((q + 1) * M)).filter (fun t => Nat.Coprime t M)
  have hsub : S ⊆ (Finset.range (X / M + 1)).biUnion B := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_biUnion]
    refine ⟨t / M, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.2)
    · simp only [B, Finset.mem_filter, Finset.mem_Ico]
      have hdm := Nat.div_add_mod t M
      have hmod : t % M < M := Nat.mod_lt _ (by omega)
      refine ⟨⟨?_, ?_⟩, ht.2⟩
      · have : M * (t / M) ≤ t := by omega
        rwa [mul_comm] at this
      · have : (t / M + 1) * M = M * (t / M) + M := by ring
        omega
  have hB : ∀ q, (B q).card ≤ Nat.totient M := by
    intro q
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_le_card_of_injOn (fun t => t % M) ?_ ?_
    · intro t ht
      simp only [B, Finset.mem_coe, Finset.mem_filter] at ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt t (by omega), ?_⟩
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      exact ht.2
    · intro t₁ ht₁ t₂ ht₂ hmod
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
      dsimp only at hmod
      have hq1 : t₁ / M = q := by
        have h1 : q ≤ t₁ / M := (Nat.le_div_iff_mul_le (by omega)).mpr ht₁.1.1
        have h2 : t₁ / M < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht₁.1.2
        omega
      have hq2 : t₂ / M = q := by
        have h1 : q ≤ t₂ / M := (Nat.le_div_iff_mul_le (by omega)).mpr ht₂.1.1
        have h2 : t₂ / M < q + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht₂.1.2
        omega
      have hd1 := Nat.div_add_mod t₁ M
      have hd2 := Nat.div_add_mod t₂ M
      rw [hq1] at hd1
      rw [hq2] at hd2
      omega
  calc S.card ≤ ((Finset.range (X / M + 1)).biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (X / M + 1), (B q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (X / M + 1), Nat.totient M := Finset.sum_le_sum fun q _ => hB q
    _ = (X / M + 1) * Nat.totient M := by simp

@[category API, AMS 5 11 91]
lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ h1r]
  have hmul : (∑ j ∈ Finset.range (n + 1), r ^ j) * (1 - r) = 1 - r ^ (n + 1) := by
    have h := geom_sum_mul r (n + 1)
    linarith
  rw [hmul]
  have : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
  linarith

@[category API, AMS 5 11 91]
lemma harmonic_le_euler_prod (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ := by
  let P := primesUpTo z
  -- Step 1: Bound the Euler product below by the finite geometric product
  have hstep1 : ∏ p ∈ P, (∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun j _ => by positivity) ?_
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp_prime.pos)]
      exact_mod_cast hp_prime.one_lt
    exact geom_sum_le_inv_one_sub hr0 hr1 z
  -- Step 2: Expand finite product of sums via Finset.prod_univ_sum
  let F : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range (z + 1))
  have hexpand : ∏ p ∈ P, (∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) =
      ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    rw [← Finset.prod_coe_sort P (fun p => ∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j)]
    exact Finset.prod_univ_sum (t := fun _ : P => Finset.range (z + 1))
      (f := fun (p : P) (j : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ j)
  -- Step 3: Inject `Icc 1 z` into `F` via prime factorization
  let φ : ℕ → (P → ℕ) := fun m p => m.factorization p.1
  have hφ_mem : ∀ m ∈ Finset.Icc 1 z, φ m ∈ F := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [F, Fintype.mem_piFinset, Finset.mem_range, φ]
    intro p
    have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hm0 : m ≠ 0 := by omega
    have hpow : p.1 ^ (m.factorization p.1) ∣ m := Nat.ordProj_dvd m p.1
    have hle1 : p.1 ^ (m.factorization p.1) ≤ m := Nat.le_of_dvd (by omega) hpow
    have hle2 : 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    have hlt3 : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
    omega
  have hφ_val : ∀ m ∈ Finset.Icc 1 z,
      ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) = (1 : ℝ) / (m : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hprod_nat : ∏ p : P, p.1 ^ (m.factorization p.1) = m := by
      rw [Finset.prod_coe_sort P (fun p => p ^ (m.factorization p))]
      have hsub : m.factorization.support ⊆ P := by
        intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        simp only [P, primesUpTo, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.1.one_le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hm.2⟩, hp.1⟩
      rw [← Finset.prod_subset hsub]
      · exact Nat.prod_factorization_pow_eq_self hm0
      · intro p _ hpnot
        have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
        simp [this]
    have h1 : ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) =
        1 / (∏ p : P, ((p.1 : ℝ) ^ (m.factorization p.1))) := by
      simp only [φ, one_div, inv_pow, Finset.prod_inv_distrib]
    rw [h1]
    congr 1
    exact_mod_cast hprod_nat
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 z) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' := Finset.mem_Icc.mp hm₁
    have hm₂' := Finset.mem_Icc.mp hm₂
    have h1 := hφ_val m₁ hm₁
    have h2 := hφ_val m₂ hm₂
    have heq' : (1 : ℝ) / (m₁ : ℝ) = (1 : ℝ) / (m₂ : ℝ) := by
      rw [← h1, ← h2]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [congr_fun heq p]
    have hm₁_pos : (m₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₁ ≠ 0)
    have hm₂_pos : (m₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₂ ≠ 0)
    have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by
      have := congr_arg Inv.inv heq'
      simpa using this
    exact_mod_cast hcast
  have hstep2 : ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    calc ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 z, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) := by
            refine Finset.sum_congr rfl fun m hm => (hφ_val m hm).symm
      _ = ∑ f ∈ (Finset.Icc 1 z).image φ, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
            rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            intro f hf
            rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
            exact hφ_mem m hm
  linarith [hstep1, hexpand, hstep2]

@[category API, AMS 5 11 91]
lemma log_add_one_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hk1)]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have hsimp : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

@[category API, AMS 5 11 91]
lemma prod_one_sub_inv_le_inv_log (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log (z : ℝ) := by
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hH_le : Real.log (z : ℝ) ≤ ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ :=
    le_trans hlog_le (le_trans (log_add_one_le_harmonic z) (harmonic_le_euler_prod z))
  have hprod_pos : 0 < ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp_prime.pos)]
      exact_mod_cast hp_prime.one_lt
    linarith
  have hinv_eq : ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ =
      (∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [Finset.prod_inv_distrib]
  rw [hinv_eq] at hH_le
  rw [one_div]
  have := inv_anti₀ hlog_pos hH_le
  rwa [inv_inv] at this

open scoped Classical in
@[category API, AMS 5 11 91]
lemma card_rough_le (X z : ℕ) (hz : 2 ≤ z) :
    (((Finset.Icc 1 X).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ t → z < p)).card : ℝ) ≤
      (X : ℝ) / Real.log (z : ℝ) + (primorial z : ℝ) := by
  let M := primorial z
  have hM_pos : 1 ≤ M := primorial_pos z
  have hsub : (Finset.Icc 1 X).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ t → z < p) ⊆
      (Finset.Icc 1 X).filter (fun t => Nat.Coprime t M) := by
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hmin_prime : (Nat.gcd t M).minFac.Prime := Nat.minFac_prime hne
    have hmin_dvd : (Nat.gcd t M).minFac ∣ Nat.gcd t M := Nat.minFac_dvd _
    have hdvd_t : (Nat.gcd t M).minFac ∣ t := dvd_trans hmin_dvd (Nat.gcd_dvd_left t M)
    have hdvd_M : (Nat.gcd t M).minFac ∣ M := dvd_trans hmin_dvd (Nat.gcd_dvd_right t M)
    have hgt : z < (Nat.gcd t M).minFac := ht.2 _ hmin_prime hdvd_t
    have hdvd_prod : (Nat.gcd t M).minFac ∣ ∏ p ∈ primesUpTo z, p := by
      rwa [prod_primesUpTo_eq_primorial]
    rw [Prime.dvd_finsetProd_iff hmin_prime.prime] at hdvd_prod
    rcases hdvd_prod with ⟨q, hq_mem, hdiv⟩
    have hq_prime := (Finset.mem_filter.mp hq_mem).2
    have hq_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
    have heq := (Nat.prime_dvd_prime_iff_eq hmin_prime hq_prime).mp hdiv
    omega
  have hcard_nat : ((Finset.Icc 1 X).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ t → z < p)).card ≤
      (X / M + 1) * Nat.totient M :=
    le_trans (Finset.card_le_card hsub) (card_coprime_Icc_le X M hM_pos)
  have hcard_real : (((Finset.Icc 1 X).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ t → z < p)).card : ℝ) ≤
      ((X / M : ℕ) : ℝ) * (Nat.totient M : ℝ) + (Nat.totient M : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard_nat
    push_cast at h
    linarith
  have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
  have htot_le : (Nat.totient M : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.totient_le M
  have hratio : (Nat.totient M : ℝ) / (M : ℝ) = ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) := by
    have hM_eq : M = ∏ p ∈ primesUpTo z, p := (prod_primesUpTo_eq_primorial z).symm
    rw [hM_eq]
    push_cast
    exact totient_prod_primes (primesUpTo z) fun p hp => (Finset.mem_filter.mp hp).2
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hmul_le : ((X / M : ℕ) : ℝ) * (Nat.totient M : ℝ) ≤
      (X : ℝ) * ((Nat.totient M : ℝ) / (M : ℝ)) := by
    calc ((X / M : ℕ) : ℝ) * (Nat.totient M : ℝ)
        ≤ ((X : ℝ) / (M : ℝ)) * (Nat.totient M : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (X : ℝ) * ((Nat.totient M : ℝ) / (M : ℝ)) := by ring
  have hprod_le := prod_one_sub_inv_le_inv_log z hz
  have hmain : (X : ℝ) * ((Nat.totient M : ℝ) / (M : ℝ)) ≤ (X : ℝ) / Real.log (z : ℝ) := by
    rw [hratio]
    calc (X : ℝ) * ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))
        ≤ (X : ℝ) * (1 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (X : ℝ) / Real.log (z : ℝ) := by ring
  linarith

/- ### Section 3: Elementary Mertens upper bound `∑_{p ≤ N} 1/p ≤ log(log N) + 4` -/

@[category API, AMS 5 11 91]
lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at this

@[category API, AMS 5 11 91]
lemma sum_log_primes_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
  have hprod_pos : ∀ p ∈ primesUpTo n, (p : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hprod_pos]
  have hcast : (∏ p ∈ primesUpTo n, (p : ℝ)) = (primorial n : ℝ) := by
    rw [← prod_primesUpTo_eq_primorial, Nat.cast_prod]
  rw [hcast]
  have h4 : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hlog : Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) :=
    Real.log_le_log (by exact_mod_cast primorial_pos n) h4
  rw [Real.log_pow] at hlog
  calc Real.log (primorial n : ℝ) ≤ (n : ℝ) * Real.log 4 := hlog
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left log_four_le_two (by positivity)
    _ = 2 * (n : ℝ) := by ring

@[category API, AMS 5 11 91]
lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  have h1 : n.factorial = ∏ k ∈ Finset.Icc 1 n, k := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
  rw [h1]
  calc ∏ k ∈ Finset.Icc 1 n, k ≤ ∏ _k ∈ Finset.Icc 1 n, n :=
        Finset.prod_le_prod' fun k hk => (Finset.mem_Icc.mp hk).2
    _ = n ^ n := by simp

@[category API, AMS 5 11 91]
lemma sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  -- ∏_{p ≤ n} p^{n/p} divides n!
  have hdvd_fact : (∏ p ∈ primesUpTo n, p ^ (n / p)) ∣ n.factorial := by
    have hprod_ne : (∏ p ∈ primesUpTo n, p ^ (n / p)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      exact pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
    rw [← Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero n)]
    intro q
    by_cases hq : q.Prime
    · have hfact_prod : (∏ p ∈ primesUpTo n, p ^ (n / p)).factorization q =
          if q ∈ primesUpTo n then n / q else 0 := by
        rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)]
        rw [Finsupp.finsetSum_apply]
        have hterm : ∀ p ∈ primesUpTo n, (p ^ (n / p)).factorization q =
            if q = p then n / p else 0 := by
          intro p hp
          have hp_prime := (Finset.mem_filter.mp hp).2
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization]
          simp only [Finsupp.single_apply]
          by_cases hqp : p = q
          · subst hqp; simp
          · have hqp' : q ≠ p := Ne.symm hqp
            simp [hqp, hqp']
        rw [Finset.sum_congr rfl hterm]
        simp only [Finset.sum_ite_eq]
      rw [hfact_prod]
      split_ifs with hq_mem
      · have hff := Nat.factorization_factorial hq (n := n) (b := Nat.log q n + 2) (by omega)
        rw [hff]
        have h1mem : 1 ∈ Finset.Ico 1 (Nat.log q n + 2) := by simp
        have hle := Finset.single_le_sum (f := fun i => n / q ^ i) (fun _ _ => Nat.zero_le _) h1mem
        simpa using hle
      · exact Nat.zero_le _
    · have : (∏ p ∈ primesUpTo n, p ^ (n / p)).factorization q = 0 := by
        rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      rw [this]
      exact Nat.zero_le _
  have hle_nn : (∏ p ∈ primesUpTo n, p ^ (n / p)) ≤ n ^ n :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hdvd_fact) (factorial_le_pow n)
  have hle_real : (∏ p ∈ primesUpTo n, (p : ℝ) ^ (n / p)) ≤ (n : ℝ) ^ n := by
    exact_mod_cast hle_nn
  have hprod_pos : (0 : ℝ) < ∏ p ∈ primesUpTo n, (p : ℝ) ^ (n / p) := by
    refine Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
  have hlog := Real.log_le_log hprod_pos hle_real
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)),
      Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  -- Now: ∑ (n/p : ℝ) * log p ≤ n * log n. Use (n : ℝ)/p - 1 ≤ (n/p : ℕ).
  have hlower : (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ primesUpTo n, Real.log (p : ℝ)) ≤
      ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_lb : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod n p
      have hmod : n % p < p := Nat.mod_lt n hp_prime.pos
      have h1 : (n : ℝ) < ((n / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by
        have : n < p * (n / p) + p := by omega
        have hcast : (n : ℝ) < ((p * (n / p) + p : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have := mul_le_mul_of_nonneg_right hdiv_lb hlogp_nonneg
    calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := this
  have htheta := sum_log_primes_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomb : (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + 2) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

@[category API, AMS 5 11 91]
lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

@[category API, AMS 5 11 91]
lemma abel_step_le_log_diff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a / b = -( (b - a) / b ) + 1 := by field_simp; ring
  have hexp : a / b ≤ Real.exp (-((b - a) / b)) := by
    rw [h1]
    exact Real.add_one_le_exp _
  have hlog := Real.log_le_log (div_pos ha hb) hexp
  rw [Real.log_exp, Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hlog
  linarith

@[category API, AMS 5 11 91]
lemma sum_inv_primes_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (N : ℝ)) + 4 := by
  -- Define T(k) = ∑_{3 ≤ p ≤ k} (log p) / p
  let f : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let T : ℕ → ℝ := fun k => ∑ j ∈ Finset.Icc 3 k, f j
  have hT_le : ∀ k, 3 ≤ k → T k ≤ Real.log (k : ℝ) + 2 := by
    intro k hk
    have hsub : (Finset.Icc 3 k).filter Nat.Prime ⊆ primesUpTo k := by
      intro p hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc T k = ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          simp only [T, f, Finset.sum_filter]
      _ ≤ ∑ p ∈ primesUpTo k, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hp_prime := (Finset.mem_filter.mp hp).2
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
      _ ≤ Real.log (k : ℝ) + 2 := sum_log_div_prime_le k (by omega)
  -- Split p = 2 from p ≥ 3
  have h2mem : 2 ∈ primesUpTo N := by
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
  have hsplit : ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) =
      1 / 2 + ∑ k ∈ Finset.Icc 3 N, f k / Real.log (k : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h2mem]
    have hcast2 : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [hcast2]
    congr 1
    have herase : (primesUpTo N).erase 2 = (Finset.Icc 3 N).filter Nat.Prime := by
      ext p
      simp only [primesUpTo, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hne2, ⟨_, hle⟩, hp⟩
        have h2le : 2 ≤ p := hp.two_le
        exact ⟨⟨by omega, hle⟩, hp⟩
      · rintro ⟨⟨h3le, hle⟩, hp⟩
        exact ⟨by omega, ⟨by omega, hle⟩, hp⟩
    rw [herase]
    have hzero : ∑ k ∈ Finset.Icc 3 N, f k / Real.log (k : ℝ) =
        ∑ k ∈ (Finset.Icc 3 N).filter Nat.Prime, f k / Real.log (k : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f]
      split_ifs <;> simp
    rw [hzero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hp_prime.one_lt))
    simp only [f, if_pos hp_prime]
    field_simp
  -- Exact Abel summation identity by induction on N ≥ 3
  have habel : ∀ m, 3 ≤ m →
      ∑ k ∈ Finset.Icc 3 m, f k / Real.log (k : ℝ) =
        T m / Real.log (m : ℝ) +
          ∑ k ∈ Finset.Ico 3 m, T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
        add_zero, T]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hm]
      have hTsucc : T (m + 1) = T m + f (m + 1) := by
        simp only [T]
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hTsucc]
      ring
  -- Bound the Abel sum
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog3_gt1 : 1 < Real.log ((3 : ℕ) : ℝ) := by simpa using log_three_gt_one
  have hsum_bound : ∑ k ∈ Finset.Ico 3 N,
        T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((3 : ℕ) : ℝ))) +
        2 * (1 / Real.log ((3 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico 3 N,
        T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
          2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
      have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hlk_pos hlk_le
      have h1 : T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hT_le k hk.1) hdiff_nonneg
      have h2 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp
      have h3 := abel_step_le_log_diff hlk_pos hlk_le
      linarith
    calc ∑ k ∈ Finset.Ico 3 N, T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 3 N,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico 3 N, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          2 * (∑ k ∈ Finset.Ico 3 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((3 : ℕ) : ℝ))) +
          2 * (1 / Real.log ((3 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)) := by
          have ht1 := Finset.sum_Ico_sub (f := fun k => Real.log (Real.log (k : ℝ))) hN
          have ht2 := Finset.sum_Ico_sub (f := fun k => - (1 / Real.log (k : ℝ))) hN
          have ht2' : ∑ k ∈ Finset.Ico 3 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log ((3 : ℕ) : ℝ) - 1 / Real.log (N : ℝ) := by
            have : ∀ k : ℕ, 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) =
                (-(1 / Real.log ((k + 1 : ℕ) : ℝ))) - (-(1 / Real.log (k : ℝ))) := by intro k; ring
            simp_rw [this]
            rw [ht2]
            ring
          rw [ht1, ht2']
  have hmain_term : T N / Real.log (N : ℝ) ≤ 1 + 2 / Real.log (N : ℝ) := by
    have hTN := hT_le N hN
    calc T N / Real.log (N : ℝ) ≤ (Real.log (N : ℝ) + 2) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hTN (le_of_lt hlogN_pos)
      _ = 1 + 2 / Real.log (N : ℝ) := by field_simp
  have hinv3_lt1 : 1 / Real.log ((3 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hlog3_gt1
  have hloglog3_nonneg : 0 ≤ Real.log (Real.log ((3 : ℕ) : ℝ)) :=
    Real.log_nonneg (le_of_lt hlog3_gt1)
  rw [hsplit, habel N hN]
  have hcomb : 1 / 2 + (T N / Real.log (N : ℝ) +
      ∑ k ∈ Finset.Ico 3 N, T k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)))
      ≤ 1 / 2 + ((1 + 2 / Real.log (N : ℝ)) +
          ((Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((3 : ℕ) : ℝ))) +
            2 * (1 / Real.log ((3 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)))) :=
    add_le_add le_rfl (add_le_add hmain_term hsum_bound)
  have hring : 1 / 2 + ((1 + 2 / Real.log (N : ℝ)) +
      ((Real.log (Real.log (N : ℝ)) - Real.log (Real.log ((3 : ℕ) : ℝ))) +
        2 * (1 / Real.log ((3 : ℕ) : ℝ) - 1 / Real.log (N : ℝ)))) =
      Real.log (Real.log (N : ℝ)) + 3 / 2 - Real.log (Real.log ((3 : ℕ) : ℝ)) +
        2 * (1 / Real.log ((3 : ℕ) : ℝ)) := by ring
  rw [hring] at hcomb
  have h1 : Real.log (Real.log (N : ℝ)) + 3 / 2 - Real.log (Real.log ((3 : ℕ) : ℝ)) +
      2 * (1 / Real.log ((3 : ℕ) : ℝ)) ≤
      Real.log (Real.log (N : ℝ)) + 3 / 2 - 0 + 2 * 1 :=
    add_le_add (sub_le_sub_left hloglog3_nonneg _)
      (mul_le_mul_of_nonneg_left (le_of_lt hinv3_lt1) (by norm_num))
  have h2 : Real.log (Real.log (N : ℝ)) + 3 / 2 - 0 + 2 * 1 ≤ Real.log (Real.log (N : ℝ)) + 4 := by
    rw [sub_zero, add_assoc]
    exact add_le_add le_rfl (by norm_num)
  exact le_trans hcomb (le_trans h1 h2)

/- ### Section 4: Turán's 1934 second-moment bound on `ω(x)` & square-bad filters -/

@[category API, AMS 5 11 91]
lemma card_multiples_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun x => d ∣ x)).card = N / d := by
  have hbij : (Finset.Icc 1 N).filter (fun x => d ∣ x) =
      (Finset.Icc 1 (N / d)).image (fun k => k * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm k d⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        exact hxN
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, mul_comm k d⟩⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact (Nat.le_div_iff_mul_le (by omega)).mp hkN
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
  simp

/-- Sum of reciprocals of primes up to `N`. -/
noncomputable def primeRecipSum (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ)

@[category API, AMS 5 11 91]
lemma primeRecipSum_nonneg (N : ℕ) : 0 ≤ primeRecipSum N :=
  Finset.sum_nonneg fun _ _ => by positivity

@[category API, AMS 5 11 91]
lemma omega_eq_sum_primes (N x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
    (x.primeFactors.card : ℝ) = ∑ p ∈ primesUpTo N, if p ∣ x then (1 : ℝ) else 0 := by
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  have hxN : x ≤ N := (Finset.mem_Icc.mp hx).2
  have hsub : x.primeFactors = (primesUpTo N).filter (fun p => p ∣ x) := by
    ext p
    simp only [Nat.mem_primeFactors, primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨⟨hp.one_le, le_trans (Nat.le_of_dvd (by omega) hdvd) hxN⟩, hp⟩, hdvd⟩
    · rintro ⟨⟨_, hp⟩, hdvd⟩
      exact ⟨hp, hdvd, by omega⟩
  rw [hsub, ← Finset.sum_filter]
  simp

@[category API, AMS 5 11 91]
lemma turan_second_moment (N : ℕ) :
    ∑ x ∈ Finset.Icc 1 N, ((x.primeFactors.card : ℝ) - primeRecipSum N) ^ 2 ≤
      3 * (N : ℝ) * primeRecipSum N := by
  let S := primeRecipSum N
  let P := primesUpTo N
  have hS_nonneg : 0 ≤ S := primeRecipSum_nonneg N
  -- First moment lower bound: ∑ ω(x) ≥ N * S - N
  have hfirst_eq : ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) =
      ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
    calc ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ)
        = ∑ x ∈ Finset.Icc 1 N, ∑ p ∈ P, if p ∣ x then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x hx => omega_eq_sum_primes N x hx
      _ = ∑ p ∈ P, ∑ x ∈ Finset.Icc 1 N, if p ∣ x then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [card_multiples_Icc N p (Finset.mem_filter.mp hp).2.one_le]
  have hfirst_lb : (N : ℝ) * S - (N : ℝ) ≤ ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) := by
    rw [hfirst_eq]
    have hP_card : (P.card : ℝ) ≤ (N : ℝ) := by
      have hle : P.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
      simpa using (Nat.cast_le (α := ℝ)).mpr hle
    have hterm : ∑ p ∈ P, ((N : ℝ) / (p : ℝ) - 1) ≤ ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hdm := Nat.div_add_mod N p
      have hmod := Nat.mod_lt N hp_prime.pos
      have h1 : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by
        have : N < p * (N / p) + p := by omega
        have hcast : (N : ℝ) < ((p * (N / p) + p : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hterm
    have hNS : ∑ p ∈ P, (N : ℝ) / (p : ℝ) = (N : ℝ) * S := by
      simp only [S, primeRecipSum, P, Finset.mul_sum, mul_one_div]
    linarith
  -- Second moment upper bound: ∑ ω(x)^2 ≤ N * S + N * S^2
  have hsecond_ub : ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) ^ 2 ≤
      (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
    have hsq : ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ) := by
      calc ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) ^ 2
          = ∑ x ∈ Finset.Icc 1 N, (∑ p ∈ P, if p ∣ x then (1 : ℝ) else 0) *
              (∑ q ∈ P, if q ∣ x then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [sq, omega_eq_sum_primes N x hx]
        _ = ∑ x ∈ Finset.Icc 1 N, ∑ p ∈ P, ∑ q ∈ P,
              if (p ∣ x ∧ q ∣ x) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> simp_all
        _ = ∑ p ∈ P, ∑ x ∈ Finset.Icc 1 N, ∑ q ∈ P,
              if (p ∣ x ∧ q ∣ x) then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ Finset.Icc 1 N,
              if (p ∣ x ∧ q ∣ x) then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsq]
    have hinner : ∀ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ) ≤
        (N : ℝ) / (p : ℝ) + ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      intro p hp
      have hp_prime := (Finset.mem_filter.mp hp).2
      have hterm : ∀ q ∈ P,
          (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ) ≤
          (if q = p then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        intro q hq
        have hq_prime := (Finset.mem_filter.mp hq).2
        by_cases hqp : q = p
        · subst hqp
          rw [if_pos rfl]
          have hfilt : (Finset.Icc 1 N).filter (fun x => q ∣ x ∧ q ∣ x) =
              (Finset.Icc 1 N).filter (fun x => q ∣ x) := by ext x; simp
          rw [hfilt, card_multiples_Icc N q hq_prime.one_le]
          have h1 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
          have h2 : (0 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * (q : ℝ)) := by positivity
          linarith
        · rw [if_neg hqp, zero_add]
          have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hqp)
          have hfilt : (Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x) =
              (Finset.Icc 1 N).filter (fun x => p * q ∣ x) := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hx, hp', hq'⟩ => ⟨hx, hcop.mul_dvd_of_dvd_of_dvd hp' hq'⟩,
              fun ⟨hx, hpq⟩ => ⟨hx, dvd_trans (dvd_mul_right p q) hpq,
                dvd_trans (dvd_mul_left q p) hpq⟩⟩
          rw [hfilt, card_multiples_Icc N (p * q) (Nat.mul_pos hp_prime.pos hq_prime.pos)]
          have h1 : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
          push_cast at h1
          exact h1
      calc ∑ q ∈ P, (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ)
          ≤ ∑ q ∈ P, ((if q = p then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (N : ℝ) / (p : ℝ) + ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hp]
    calc ∑ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 N).filter (fun x => p ∣ x ∧ q ∣ x)).card : ℝ)
        ≤ ∑ p ∈ P, ((N : ℝ) / (p : ℝ) + ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = (∑ p ∈ P, (N : ℝ) / (p : ℝ)) + ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ)) :=
          Finset.sum_add_distrib
      _ = (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
          have h1 : ∑ p ∈ P, (N : ℝ) / (p : ℝ) = (N : ℝ) * S := by
            simp only [S, primeRecipSum, P, Finset.mul_sum, mul_one_div]
          have h2 : ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ)) = (N : ℝ) * S ^ 2 := by
            simp only [S, primeRecipSum, P, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            ring
          rw [h1, h2]
  -- Expand ∑ (ω(x) - S)^2
  have hexpand : ∑ x ∈ Finset.Icc 1 N, ((x.primeFactors.card : ℝ) - S) ^ 2 =
      (∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) ^ 2) -
        2 * S * (∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ)) + (N : ℝ) * S ^ 2 := by
    have h1 : ∀ x ∈ Finset.Icc 1 N,
        ((x.primeFactors.card : ℝ) - S) ^ 2 =
        (x.primeFactors.card : ℝ) ^ 2 - 2 * S * (x.primeFactors.card : ℝ) + S ^ 2 := by
      intro x _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hexpand]
  have hmid : 2 * S * ((N : ℝ) * S - (N : ℝ)) ≤
      2 * S * ∑ x ∈ Finset.Icc 1 N, (x.primeFactors.card : ℝ) :=
    mul_le_mul_of_nonneg_left hfirst_lb (by linarith)
  linarith

@[category API, AMS 5 11 91]
lemma card_high_omega_le (N : ℕ) (M : ℝ) (hM : primeRecipSum N < M) :
    (((Finset.Icc 1 N).filter (fun x => M ≤ (x.primeFactors.card : ℝ))).card : ℝ) ≤
      3 * (N : ℝ) * primeRecipSum N / (M - primeRecipSum N) ^ 2 := by
  let S := primeRecipSum N
  let Bad := (Finset.Icc 1 N).filter (fun x => M ≤ (x.primeFactors.card : ℝ))
  have hdiff : 0 < M - S := sub_pos.mpr hM
  have hsq_pos : 0 < (M - S) ^ 2 := sq_pos_of_pos hdiff
  have hcheb : (Bad.card : ℝ) * (M - S) ^ 2 ≤
      ∑ x ∈ Finset.Icc 1 N, ((x.primeFactors.card : ℝ) - S) ^ 2 := by
    calc (Bad.card : ℝ) * (M - S) ^ 2
        = ∑ _x ∈ Bad, (M - S) ^ 2 := by simp
      _ ≤ ∑ x ∈ Bad, ((x.primeFactors.card : ℝ) - S) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hMx : M ≤ (x.primeFactors.card : ℝ) := (Finset.mem_filter.mp hx).2
          have : M - S ≤ (x.primeFactors.card : ℝ) - S := by linarith
          nlinarith
      _ ≤ ∑ x ∈ Finset.Icc 1 N, ((x.primeFactors.card : ℝ) - S) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
  rw [le_div_iff₀ hsq_pos]
  exact le_trans hcheb (turan_second_moment N)

open scoped Classical in
@[category API, AMS 5 11 91]
lemma card_sqHi_le (N B : ℕ) (hB : 1 ≤ B) :
    (((Finset.Icc 1 N).filter (fun x => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ x)).card : ℝ) ≤
      (N : ℝ) / (B : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun x => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ x)
  have hsub : S ⊆ (Finset.Icc (B + 1) N).biUnion (fun p => (Finset.Icc 1 N).filter (fun x => p ^ 2 ∣ x)) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2 with ⟨p, hp, hBp, hdvd⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hdvd⟩⟩
    have hle1 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
    have hle2 : p ^ 2 ≤ x := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ Finset.Icc (B + 1) N, (N : ℝ) / ((p : ℝ) ^ 2) := by
    have h1 : S.card ≤ ∑ p ∈ Finset.Icc (B + 1) N, N / p ^ 2 := by
      calc S.card ≤ ((Finset.Icc (B + 1) N).biUnion
              (fun p => (Finset.Icc 1 N).filter (fun x => p ^ 2 ∣ x))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ Finset.Icc (B + 1) N, ((Finset.Icc 1 N).filter (fun x => p ^ 2 ∣ x)).card :=
            Finset.card_biUnion_le
        _ = ∑ p ∈ Finset.Icc (B + 1) N, N / p ^ 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by have := (Finset.mem_Icc.mp hp).1; omega)
            exact card_multiples_Icc N (p ^ 2) hp1
    have h2 : (S.card : ℝ) ≤ ∑ p ∈ Finset.Icc (B + 1) N, ((N / p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine le_trans h2 (Finset.sum_le_sum fun p _ => ?_)
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ 2)
    simpa using this
  have htele : ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
    by_cases hBN : B + 1 ≤ N
    · have hterm : ∀ p ∈ Finset.Icc (B + 1) N,
          (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := by
        intro p hp
        have hp2 : 2 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have : 1 ≤ p - 1 := by omega
          exact_mod_cast this
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        rw [hcast] at hp1_pos ⊢
        rw [div_sub_div _ _ (ne_of_gt hp1_pos) (ne_of_gt hp_pos)]
        have hnum : 1 * (p : ℝ) - ((p : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        refine one_div_le_one_div_of_le (mul_pos hp1_pos hp_pos) ?_
        nlinarith
      calc ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ p ∈ Finset.Icc (B + 1) N, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ k ∈ Finset.Ico B N, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_Icc, Finset.mem_Ico] at hp ⊢; omega
            · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_Icc] at hp₁ hp₂; omega
            · intro k hk; simp only [Finset.mem_Ico] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro p hp
              have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
              have : p - 1 + 1 = p := by omega
              rw [this]
        _ = 1 / (B : ℝ) - 1 / (N : ℝ) := by
            have h := Finset.sum_Ico_sub (f := fun k => -(1 / (k : ℝ))) (by omega : B ≤ N)
            have hrew : ∀ k : ℕ, 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                (-(1 / ((k + 1 : ℕ) : ℝ))) - (-(1 / (k : ℝ))) := by intro k; ring
            simp_rw [hrew]
            rw [h]
            ring
        _ ≤ 1 / (B : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
            linarith
    · have hempty : Finset.Icc (B + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  calc (S.card : ℝ) ≤ ∑ p ∈ Finset.Icc (B + 1) N, (N : ℝ) / ((p : ℝ) ^ 2) := hcard
    _ = (N : ℝ) * ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left htele (by positivity)
    _ = (N : ℝ) / (B : ℝ) := by ring

@[category API, AMS 5 11 91]
lemma card_sqLo_le (N B E : ℕ) :
    (((Finset.Icc 1 N).filter (fun x => ∃ p ∈ primesUpTo B, p ^ (E + 1) ∣ x)).card : ℝ) ≤
      (N : ℝ) * (B : ℝ) / (2 : ℝ) ^ (E + 1) := by
  let S := (Finset.Icc 1 N).filter (fun x => ∃ p ∈ primesUpTo B, p ^ (E + 1) ∣ x)
  have hsub : S ⊆ (primesUpTo B).biUnion (fun p => (Finset.Icc 1 N).filter (fun x => p ^ (E + 1) ∣ x)) := by
    intro x hx
    simp only [S, Finset.mem_filter] at hx
    rcases hx.2 with ⟨p, hp, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hx.1, hdvd⟩⟩
  have h1 : S.card ≤ ∑ p ∈ primesUpTo B, N / p ^ (E + 1) := by
    calc S.card ≤ ((primesUpTo B).biUnion
            (fun p => (Finset.Icc 1 N).filter (fun x => p ^ (E + 1) ∣ x))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ primesUpTo B, ((Finset.Icc 1 N).filter (fun x => p ^ (E + 1) ∣ x)).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ primesUpTo B, N / p ^ (E + 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact card_multiples_Icc N (p ^ (E + 1)) (Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.one_le)
  have h2 : (S.card : ℝ) ≤ ∑ p ∈ primesUpTo B, ((N / p ^ (E + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  have hterm : ∀ p ∈ primesUpTo B, ((N / p ^ (E + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (E + 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hpow : (2 : ℝ) ^ (E + 1) ≤ (p : ℝ) ^ (E + 1) := pow_le_pow_left₀ (by norm_num) hp2 _
    have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ (E + 1))
    push_cast at hdiv
    exact le_trans hdiv (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
  have hPcard : ((primesUpTo B).card : ℝ) ≤ (B : ℝ) := by
    have : (primesUpTo B).card ≤ (Finset.Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
    simpa using (Nat.cast_le (α := ℝ)).mpr this
  calc (S.card : ℝ) ≤ ∑ _p ∈ primesUpTo B, (N : ℝ) / (2 : ℝ) ^ (E + 1) :=
        le_trans h2 (Finset.sum_le_sum hterm)
    _ = ((primesUpTo B).card : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (E + 1)) := by simp
    _ ≤ (B : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (E + 1)) :=
        mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = (N : ℝ) * (B : ℝ) / (2 : ℝ) ^ (E + 1) := by ring

@[category API, AMS 5 11 91]
lemma list_pow_count_dvd_prod (p : ℕ) : ∀ l : List ℕ, p ^ (l.count p) ∣ l.prod
  | [] => by simp
  | a :: t => by
    rw [List.prod_cons, List.count_cons]
    split_ifs with h
    · have ha : a = p := eq_of_beq h
      rw [ha, pow_succ']
      exact mul_dvd_mul_left p (list_pow_count_dvd_prod p t)
    · exact dvd_trans (list_pow_count_dvd_prod p t) (dvd_mul_left t.prod a)

@[category API, AMS 5 11 91]
lemma list_length_eq_sum_count : ∀ l : List ℕ, l.length = ∑ p ∈ l.toFinset, l.count p
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, List.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hcount : ∀ p ∈ t.toFinset, (a :: t).count p = t.count p + if p = a then 1 else 0 := by
        intro p _
        rw [List.count_cons]
        by_cases hpa : p = a
        · subst hpa; simp
        · have hbeq : (a == p) = false := beq_false_of_ne (Ne.symm hpa)
          simp [hpa, hbeq]
      rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha,
          list_length_eq_sum_count t]
    · rw [Finset.sum_insert ha]
      have ha_not : a ∉ t := by simpa using ha
      have ha_cnt : (a :: t).count a = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr ha_not]
      rw [ha_cnt]
      have hother : ∀ p ∈ t.toFinset, (a :: t).count p = t.count p := by
        intro p hp
        have hne : a ≠ p := fun heq => ha (heq ▸ hp)
        rw [List.count_cons, beq_false_of_ne hne]
        simp
      rw [Finset.sum_congr rfl hother, ← list_length_eq_sum_count t]
      omega

@[category API, AMS 5 11 91]
lemma primeFactorsList_length_le (x B E : ℕ) (hx : x ≠ 0)
    (hhi : ¬ ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ x)
    (hlo : ¬ ∃ p ∈ primesUpTo B, p ^ (E + 1) ∣ x) :
    x.primeFactorsList.length ≤ x.primeFactors.card + B * E := by
  let l := x.primeFactorsList
  have htoFin : l.toFinset ⊆ x.primeFactors := by
    intro p hp
    have hmem : p ∈ l := List.mem_toFinset.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
    have hdvd : p ∣ x := by
      rw [← Nat.prod_primeFactorsList hx]
      exact List.dvd_prod hmem
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hx⟩
  rw [list_length_eq_sum_count l]
  have hbound : ∀ p ∈ l.toFinset, l.count p ≤ 1 + if p ∈ primesUpTo B then E else 0 := by
    intro p hp
    have hmem : p ∈ l := List.mem_toFinset.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
    have hpow_dvd : p ^ (l.count p) ∣ x := by
      rw [← Nat.prod_primeFactorsList hx]
      exact list_pow_count_dvd_prod p l
    by_cases hpB : p ≤ B
    · have hp_in : p ∈ primesUpTo B :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hpB⟩, hp_prime⟩
      rw [if_pos hp_in]
      by_contra hgt
      have hge : E + 1 ≤ l.count p := by omega
      exact hlo ⟨p, hp_in, dvd_trans (Nat.pow_dvd_pow p hge) hpow_dvd⟩
    · rw [if_neg (by
        intro hmemB
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmemB).1).2
        omega)]
      by_contra hgt
      have hge : 2 ≤ l.count p := by omega
      exact hhi ⟨p, hp_prime, by omega, dvd_trans (Nat.pow_dvd_pow p hge) hpow_dvd⟩
  calc ∑ p ∈ l.toFinset, l.count p
      ≤ ∑ p ∈ l.toFinset, (1 + if p ∈ primesUpTo B then E else 0) := Finset.sum_le_sum hbound
    _ = l.toFinset.card + ∑ p ∈ l.toFinset, if p ∈ primesUpTo B then E else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = l.toFinset.card + (l.toFinset.filter (· ∈ primesUpTo B)).card * E := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ x.primeFactors.card + B * E := by
        have h1 : l.toFinset.card ≤ x.primeFactors.card := Finset.card_le_card htoFin
        have h2 : (l.toFinset.filter (· ∈ primesUpTo B)).card ≤ B := by
          have hsubB : l.toFinset.filter (· ∈ primesUpTo B) ⊆ Finset.Icc 1 B := by
            intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).1
          have := Finset.card_le_card hsubB
          simpa using this
        exact Nat.add_le_add h1 (Nat.mul_le_mul_right E h2)

/- ### Section 5: Main Theorem `exists_selfRough_cover` -/

/-- Every sufficiently large `N` admits a finite set `T ⊆ [1..N]` of self-rough tags
with quotients in `[A, √N]` whose multiples cover all but `≤ ε N` integers in `[1..N]`. -/
@[category API, AMS 5 11 91]
theorem exists_selfRough_cover (A : ℕ) (_hA : 2 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ T : Finset ℕ,
        (∀ t ∈ T, 1 ≤ t ∧ t ≤ N ∧ A ≤ N / t ∧ N / t ≤ Nat.sqrt N ∧
          ∀ p : ℕ, p.Prime → p ∣ t → N / t < p) ∧
        (((Finset.Icc 1 N).filter (fun x => ∀ t ∈ T, ¬ t ∣ x)).card : ℝ) ≤ ε * (N : ℝ) := by
  -- 1. Choose fixed parameters δ, K, B, E depending only on A and ε
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  let H_A : ℝ := ∑ a ∈ Finset.Icc 1 A, (1 : ℝ) / (a : ℝ)
  have hHA_nonneg : 0 ≤ H_A := Finset.sum_nonneg fun _ _ => by positivity
  -- Choose K ≥ 4 with 1/δ ≤ K and H_A / log K ≤ ε / 8
  obtain ⟨K, hK4, hKδ, hKlog⟩ : ∃ K : ℕ, 4 ≤ K ∧ 1 ≤ (K : ℝ) * δ ∧
      H_A / Real.log (K : ℝ) ≤ ε / 8 := by
    let M₁ : ℝ := max 4 (max (1 / δ) (Real.exp (8 * H_A / ε + 1)))
    obtain ⟨K, hK⟩ := exists_nat_gt M₁
    have hK_ge4 : (4 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have hK_ge_invδ : 1 / δ < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_ge_exp : Real.exp (8 * H_A / ε + 1) < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have hlogK_gt : 8 * H_A / ε + 1 < Real.log (K : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hK_ge_exp
      rwa [Real.log_exp] at this
    have hlogK_pos : 0 < Real.log (K : ℝ) := by
      have : 0 ≤ 8 * H_A / ε := by positivity
      linarith
    refine ⟨K, by exact_mod_cast le_of_lt hK_ge4, ?_, ?_⟩
    · have := (div_lt_iff₀ hδ_pos).mp hK_ge_invδ
      linarith
    · rw [div_le_iff₀ hlogK_pos]
      have h1 : 8 * H_A / ε ≤ Real.log (K : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (by linarith : (0 : ℝ) < ε / 8))
      have hsimp : ε / 8 * (8 * H_A / ε) = H_A := by field_simp
      linarith
  have hK1 : 1 ≤ K := by omega
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  -- Primorial constant for Piece 2
  let C_prim : ℝ := ∑ a ∈ Finset.Icc 1 A, (primorial (K * a) : ℝ)
  have hCprim_nonneg : 0 ≤ C_prim := Finset.sum_nonneg fun _ _ => by positivity
  -- Choose B ≥ 1 with 1 / B ≤ ε / 16
  obtain ⟨B, hB1, hBε⟩ : ∃ B : ℕ, 1 ≤ B ∧ (1 : ℝ) / (B : ℝ) ≤ ε / 16 := by
    obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (16 / ε))
    have hB_gt1 : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    have hB_gtε : 16 / ε < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    refine ⟨B, by exact_mod_cast le_of_lt hB_gt1, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))]
    have := (div_lt_iff₀ hε).mp hB_gtε
    linarith
  -- Choose E with B / 2^(E+1) ≤ ε / 16
  obtain ⟨E, hEε⟩ : ∃ E : ℕ, (B : ℝ) / (2 : ℝ) ^ (E + 1) ≤ ε / 16 := by
    obtain ⟨E, hE⟩ := exists_nat_gt (16 * (B : ℝ) / ε)
    have hpow_gt : (E : ℝ) < (2 : ℝ) ^ (E + 1) := by
      have : E < 2 ^ (E + 1) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self E))
      exact_mod_cast this
    have h2E_gt : 16 * (B : ℝ) / ε < (2 : ℝ) ^ (E + 1) := lt_trans hE hpow_gt
    refine ⟨E, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (E + 1))]
    have := (div_lt_iff₀ hε).mp h2E_gt
    linarith
  -- Threshold on L = log(log N) for Piece 3
  let C_shift : ℝ := max 0 (Real.log (3 * Real.log (K : ℝ))) + (B : ℝ) * (E : ℝ)
  let L_req : ℝ := max 40 (max (1000 / ε) (20 * C_shift + 10))
  -- Choose N₀ large enough for all asymptotic bounds
  let N_req : ℝ := max 16 (max (8 * C_prim / ε + 1)
    (max (64 / δ ^ 6 + 1) (Real.exp (Real.exp L_req) + 1)))
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt N_req
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_gt : N_req < (N : ℝ) := lt_of_lt_of_le hN₀_gt (by exact_mod_cast hN)
  have hN16 : 16 ≤ N := by
    have : (16 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast le_of_lt this
  have hN3 : 3 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Threshold consequences
  have hCprim_bound : C_prim ≤ (ε / 8) * (N : ℝ) := by
    have h1 : 8 * C_prim / ε + 1 < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
    have h2 : 8 * C_prim / ε < (N : ℝ) := by linarith
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  have hN_delta6 : 64 / δ ^ 6 < (N : ℝ) := by
    have h1 : 64 / δ ^ 6 + 1 < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_gt
    linarith
  have hL_ge : L_req ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp (Real.exp L_req) < (N : ℝ) := by
      have := lt_of_le_of_lt
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_gt
      linarith
    have h2 : Real.exp L_req < Real.log (N : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 : L_req < Real.log (Real.log (N : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    exact le_of_lt h3
  -- Define Good set and tag set T
  let Good := (Finset.Icc 1 N).filter (fun x : ℕ =>
    δ * (N : ℝ) < (x : ℝ) ∧ A ≤ aPart K x ∧ (aPart K x : ℝ) ≤ δ * (Nat.sqrt N : ℝ))
  let T := Good.image (tPart K)
  refine ⟨T, ?_, ?_⟩
  · -- Part 1: Verify all 5 self-rough properties for every t ∈ T
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hxGood, rfl⟩
    simp only [Good, Finset.mem_filter, Finset.mem_Icc] at hxGood
    rcases hxGood with ⟨⟨hx1, hxN⟩, hxd, hAa, ha_le⟩
    have hx0 : x ≠ 0 := by omega
    have hmul : aPart K x * tPart K x = x := aPart_mul_tPart K x hx0
    have ht1 : 1 ≤ tPart K x := tPart_pos K x hx0
    have htN : tPart K x ≤ N := le_trans (tPart_le K x hx0) hxN
    have hA_le_div : A ≤ N / tPart K x := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc A * tPart K x ≤ aPart K x * tPart K x := Nat.mul_le_mul_right _ hAa
        _ = x := hmul
        _ ≤ N := hxN
    have hdiv_le_sqrt : N / tPart K x ≤ Nat.sqrt N := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hreal : (N : ℝ) < (Nat.sqrt N : ℝ) * (tPart K x : ℝ) := by
        have h1 : δ * (N : ℝ) < (aPart K x : ℝ) * (tPart K x : ℝ) := by
          have : (aPart K x : ℝ) * (tPart K x : ℝ) = (x : ℝ) := by exact_mod_cast hmul
          linarith
        have h2 : (aPart K x : ℝ) * (tPart K x : ℝ) ≤
            (δ * (Nat.sqrt N : ℝ)) * (tPart K x : ℝ) :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
        have h3 : δ * (N : ℝ) < δ * ((Nat.sqrt N : ℝ) * (tPart K x : ℝ)) := by linarith
        exact lt_of_mul_lt_mul_left h3 (le_of_lt hδ_pos)
      have hnat : N < Nat.sqrt N * tPart K x := by exact_mod_cast hreal
      rw [mul_comm] at hnat
      omega
    have hrough : ∀ p : ℕ, p.Prime → p ∣ tPart K x → N / tPart K x < p := by
      intro p hp hdvd
      have hKa_lt_p : K * aPart K x < p := tPart_prime_gt K x p hp hdvd
      have hKa_lt_pR : (K : ℝ) * (aPart K x : ℝ) < (p : ℝ) := by exact_mod_cast hKa_lt_p
      have ht_posR : (0 : ℝ) < (tPart K x : ℝ) := by exact_mod_cast ht1
      have hmulR : (aPart K x : ℝ) * (tPart K x : ℝ) = (x : ℝ) := by exact_mod_cast hmul
      have hdiv_lt : (N : ℝ) / (tPart K x : ℝ) < (K : ℝ) * (aPart K x : ℝ) := by
        rw [div_lt_iff₀ ht_posR]
        have h1 : δ * (N : ℝ) < (aPart K x : ℝ) * (tPart K x : ℝ) := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (by exact_mod_cast hK1 : (0 : ℝ) < (K : ℝ))
        have h3 : (N : ℝ) ≤ (K : ℝ) * δ * (N : ℝ) := by nlinarith
        linarith
      have hfloor_le : ((N / tPart K x : ℕ) : ℝ) ≤ (N : ℝ) / (tPart K x : ℝ) := Nat.cast_div_le
      have hltR : ((N / tPart K x : ℕ) : ℝ) < (p : ℝ) := lt_trans (lt_of_le_of_lt hfloor_le hdiv_lt) hKa_lt_pR
      exact_mod_cast hltR
    exact ⟨ht1, htN, hA_le_div, hdiv_le_sqrt, hrough⟩
  · -- Part 2: Bound the uncovered set by Piece 1 + Piece 2 + Piece 3 ≤ (3/4) * ε * N ≤ ε * N
    let Uncov := (Finset.Icc 1 N).filter (fun x => ∀ t ∈ T, ¬ t ∣ x)
    let Piece1 := (Finset.Icc 1 N).filter (fun x : ℕ => (x : ℝ) ≤ δ * (N : ℝ))
    let Piece2 := (Finset.Icc 1 N).filter (fun x => aPart K x ≤ A)
    let Piece3 := (Finset.Icc 1 N).filter (fun x => δ * (Nat.sqrt N : ℝ) < (aPart K x : ℝ))
    have huncov_sub : Uncov ⊆ Piece1 ∪ (Piece2 ∪ Piece3) := by
      intro x hx
      simp only [Uncov, Finset.mem_filter] at hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx.1).1
      have hx0 : x ≠ 0 := by omega
      by_cases h1 : (x : ℝ) ≤ δ * (N : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h1⟩)
      · by_cases h2 : aPart K x ≤ A
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h2⟩))
        · by_cases h3 : δ * (Nat.sqrt N : ℝ) < (aPart K x : ℝ)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, h3⟩))
          · -- Otherwise x ∈ Good, so tPart K x ∈ T and tPart K x ∣ x, contradiction!
            have hxGood : x ∈ Good := by
              simp only [Good, Finset.mem_filter]
              exact ⟨hx.1, lt_of_not_ge h1, by omega, le_of_not_gt h3⟩
            have htMem : tPart K x ∈ T := Finset.mem_image_of_mem (tPart K) hxGood
            exact absurd (tPart_dvd K x hx0) (hx.2 _ htMem)
    -- Bound Piece 1: ≤ (ε / 4) * N
    have hP1 : (Piece1.card : ℝ) ≤ (ε / 4) * (N : ℝ) := by
      have hsub1 : Piece1 ⊆ Finset.Icc 1 (Nat.floor (δ * (N : ℝ))) := by
        intro x hx
        simp only [Piece1, Finset.mem_filter, Finset.mem_Icc] at hx
        exact Finset.mem_Icc.mpr ⟨hx.1.1, Nat.le_floor hx.2⟩
      have hcard1 : (Piece1.card : ℝ) ≤ (Nat.floor (δ * (N : ℝ)) : ℝ) := by
        have := Finset.card_le_card hsub1
        simpa using (Nat.cast_le (α := ℝ)).mpr this
      have hfl : (Nat.floor (δ * (N : ℝ)) : ℝ) ≤ δ * (N : ℝ) :=
        Nat.floor_le (by positivity)
      have hδN : δ * (N : ℝ) ≤ (ε / 4) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hδ_le_eps (by positivity)
      linarith
    -- Bound Piece 2: ≤ (ε / 4) * N
    have hP2 : (Piece2.card : ℝ) ≤ (ε / 4) * (N : ℝ) := by
      have hsub2 : Piece2 ⊆ (Finset.Icc 1 A).biUnion
          (fun a => (Finset.Icc 1 N).filter (fun x => aPart K x = a)) := by
        intro x hx
        simp only [Piece2, Finset.mem_filter, Finset.mem_Icc] at hx
        have ha1 : 1 ≤ aPart K x := aPart_pos K x (by omega)
        exact Finset.mem_biUnion.mpr ⟨aPart K x, Finset.mem_Icc.mpr ⟨ha1, hx.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, rfl⟩⟩
      have hper_a : ∀ a ∈ Finset.Icc 1 A,
          (((Finset.Icc 1 N).filter (fun x => aPart K x = a)).card : ℝ) ≤
            ((N : ℝ) / (a : ℝ)) / Real.log (K : ℝ) + (primorial (K * a) : ℝ) := by
        intro a ha
        classical
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        -- Inject x ↦ tPart K x into Rough(N / a, K * a)
        let R := (Finset.Icc 1 (N / a)).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ t → K * a < p)
        have hinj : ((Finset.Icc 1 N).filter (fun x => aPart K x = a)).card ≤ R.card := by
          refine Finset.card_le_card_of_injOn (tPart K) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
            have hx0 : x ≠ 0 := by omega
            have hmul := aPart_mul_tPart K x hx0
            rw [hx.2] at hmul
            simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨tPart_pos K x hx0, ?_⟩, ?_⟩
            · rw [Nat.le_div_iff_mul_le (by omega), mul_comm, hmul]
              exact hx.1.2
            · intro p hp hdvd
              have := tPart_prime_gt K x p hp hdvd
              rwa [hx.2] at this
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
            have h1 := aPart_mul_tPart K x₁ (by omega)
            have h2 := aPart_mul_tPart K x₂ (by omega)
            rw [hx₁.2] at h1; rw [hx₂.2] at h2
            rw [← h1, ← h2, heq]
        have hR : (R.card : ℝ) ≤ ((N / a : ℕ) : ℝ) / Real.log ((K * a : ℕ) : ℝ) + (primorial (K * a) : ℝ) :=
          card_rough_le (N / a) (K * a) (by nlinarith)
        have hinjR : (((Finset.Icc 1 N).filter (fun x => aPart K x = a)).card : ℝ) ≤ (R.card : ℝ) := by
          exact_mod_cast hinj
        have hKa_ge_K : (K : ℝ) ≤ ((K * a : ℕ) : ℝ) := by
          have : K ≤ K * a := Nat.le_mul_of_pos_right K (by omega)
          exact_mod_cast this
        have hlog_le : Real.log (K : ℝ) ≤ Real.log ((K * a : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hKa_ge_K
        have hdiv_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hstep : ((N / a : ℕ) : ℝ) / Real.log ((K * a : ℕ) : ℝ) ≤
            ((N : ℝ) / (a : ℝ)) / Real.log (K : ℝ) := by
          calc ((N / a : ℕ) : ℝ) / Real.log ((K * a : ℕ) : ℝ)
              ≤ ((N : ℝ) / (a : ℝ)) / Real.log ((K * a : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hdiv_le (le_of_lt (lt_of_lt_of_le hlogK_pos hlog_le))
            _ ≤ ((N : ℝ) / (a : ℝ)) / Real.log (K : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlogK_pos hlog_le
        linarith only [hinjR, hR, hstep]
      have hcard2 : (Piece2.card : ℝ) ≤
          ∑ a ∈ Finset.Icc 1 A, (((Finset.Icc 1 N).filter (fun x => aPart K x = a)).card : ℝ) := by
        have h1 : Piece2.card ≤
            ∑ a ∈ Finset.Icc 1 A, ((Finset.Icc 1 N).filter (fun x => aPart K x = a)).card :=
          le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le
        exact_mod_cast h1
      calc (Piece2.card : ℝ)
          ≤ ∑ a ∈ Finset.Icc 1 A, (((N : ℝ) / (a : ℝ)) / Real.log (K : ℝ) + (primorial (K * a) : ℝ)) :=
            le_trans hcard2 (Finset.sum_le_sum hper_a)
        _ = (N : ℝ) * (H_A / Real.log (K : ℝ)) + C_prim := by
            rw [Finset.sum_add_distrib]
            congr 1
            simp only [H_A, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (N : ℝ) * (ε / 8) + (ε / 8) * (N : ℝ) := by
            have := mul_le_mul_of_nonneg_left hKlog (le_of_lt hN_pos)
            linarith
        _ = (ε / 4) * (N : ℝ) := by ring
    -- Bound Piece 3: ≤ (ε / 4) * N via SqHi ∪ SqLo ∪ HighOmega
    have hP3 : (Piece3.card : ℝ) ≤ (ε / 4) * (N : ℝ) := by
      classical
      let L : ℝ := Real.log (Real.log (N : ℝ))
      let SqHi := (Finset.Icc 1 N).filter (fun x => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ x)
      let SqLo := (Finset.Icc 1 N).filter (fun x => ∃ p ∈ primesUpTo B, p ^ (E + 1) ∣ x)
      let HighOm := (Finset.Icc 1 N).filter (fun x => (13 / 10 : ℝ) * L ≤ (x.primeFactors.card : ℝ))
      have hL_ge40 : 40 ≤ L := le_trans (le_max_left _ _) hL_ge
      have hL_ge_eps : 1000 / ε ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
      have hL_ge_shift : 20 * C_shift + 10 ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
      -- Show Piece3 ⊆ SqHi ∪ SqLo ∪ HighOm
      have hP3_sub : Piece3 ⊆ SqHi ∪ (SqLo ∪ HighOm) := by
        intro x hx
        simp only [Piece3, Finset.mem_filter] at hx
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx.1).1
        by_cases h1 : ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h1⟩)
        · by_cases h2 : ∃ p ∈ primesUpTo B, p ^ (E + 1) ∣ x
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, h2⟩))
          · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, ?_⟩))
            -- Derive ω(x) ≥ 1.3 * L from δ * √N < aPart K x ≤ K^(2^(ω(x) + B*E))
            have hlen := primeFactorsList_length_le x B E (by omega) h1 h2
            have ha_le1 : aPart K x ≤ K ^ (2 ^ (x.primeFactors.card + B * E)) :=
              le_trans (aPart_le_pow_two_pow K x hK1)
                (Nat.pow_le_pow_right hK1 (Nat.pow_le_pow_right (by norm_num) hlen))
            have ha_leR : (aPart K x : ℝ) ≤ (K : ℝ) ^ (2 ^ (x.primeFactors.card + B * E)) := by
              exact_mod_cast ha_le1
            -- Show N ≤ (δ * √N)^3 (so (1/3) log N ≤ log(δ √N))
            have hsqrt_lb : (N : ℝ) / 4 ≤ ((Nat.sqrt N : ℝ)) ^ 2 := by
              have hsq : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
              have hsq1 : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
              have h2s : Nat.sqrt N + 1 ≤ 2 * Nat.sqrt N := by omega
              have h4s : N ≤ 4 * (Nat.sqrt N) ^ 2 := by nlinarith only [hsq, h2s]
              have h4sR : (N : ℝ) ≤ 4 * (Nat.sqrt N : ℝ) ^ 2 := by exact_mod_cast h4s
              linarith only [h4sR]
            have hcube : (N : ℝ) ≤ (δ * (Nat.sqrt N : ℝ)) ^ 3 := by
              have h6 : (N : ℝ) ^ 2 ≤ (δ * (Nat.sqrt N : ℝ)) ^ 6 := by
                have h64 : 64 ≤ δ ^ 6 * (N : ℝ) := by
                  have htmp := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 6)).mp hN_delta6
                  linarith only [htmp]
                have hpow3 : ((N : ℝ) / 4) ^ 3 ≤ ((Nat.sqrt N : ℝ) ^ 2) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) hsqrt_lb 3
                have hpow3' : (N : ℝ) ^ 3 / 64 ≤ (Nat.sqrt N : ℝ) ^ 6 := by
                  have h1' : ((N : ℝ) / 4) ^ 3 = (N : ℝ) ^ 3 / 64 := by ring
                  have h2' : ((Nat.sqrt N : ℝ) ^ 2) ^ 3 = (Nat.sqrt N : ℝ) ^ 6 := by ring
                  linarith only [hpow3, h1', h2']
                have hmul' : (N : ℝ) ^ 2 ≤ δ ^ 6 * ((N : ℝ) ^ 3 / 64) := by
                  have htmp : (N : ℝ) ^ 2 * 64 ≤ (N : ℝ) ^ 2 * (δ ^ 6 * (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left h64 (by positivity)
                  linarith only [htmp]
                have hmul'' : δ ^ 6 * ((N : ℝ) ^ 3 / 64) ≤ δ ^ 6 * (Nat.sqrt N : ℝ) ^ 6 :=
                  mul_le_mul_of_nonneg_left hpow3' (by positivity)
                have hrhs : δ ^ 6 * (Nat.sqrt N : ℝ) ^ 6 = (δ * (Nat.sqrt N : ℝ)) ^ 6 := by ring
                linarith only [hmul', hmul'', hrhs]
              have hnonneg : 0 ≤ (δ * (Nat.sqrt N : ℝ)) ^ 3 := by positivity
              nlinarith only [h6, hnonneg, hN_pos]
            have hδsqrt_pos : 0 < δ * (Nat.sqrt N : ℝ) :=
              mul_pos hδ_pos (by exact_mod_cast Nat.sqrt_pos.mpr (by omega))
            have hlog1 : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (δ * (Nat.sqrt N : ℝ)) := by
              have h := Real.log_le_log hN_pos hcube
              rw [Real.log_pow] at h
              push_cast at h
              linarith only [h]
            have hlog2 : Real.log (δ * (Nat.sqrt N : ℝ)) <
                ((2 : ℝ) ^ (x.primeFactors.card + B * E)) * Real.log (K : ℝ) := by
              have h := Real.log_lt_log hδsqrt_pos (lt_of_lt_of_le hx.2 ha_leR)
              rw [Real.log_pow] at h
              push_cast at h
              exact h
            have hlogN_pos : 0 < Real.log (N : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < N))
            have hratio : Real.log (N : ℝ) / (3 * Real.log (K : ℝ)) <
                (2 : ℝ) ^ (x.primeFactors.card + B * E) := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log (K : ℝ))]
              linarith only [hlog1, hlog2]
            have hlog3 := Real.log_lt_log (by positivity : (0 : ℝ) < Real.log (N : ℝ) / (3 * Real.log (K : ℝ))) hratio
            rw [Real.log_div (ne_of_gt hlogN_pos) (by positivity), Real.log_pow] at hlog3
            push_cast at hlog3
            have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
            have hBE_nonneg : (0 : ℝ) ≤ (B : ℝ) * (E : ℝ) := by positivity
            have hCshift_ge : Real.log (3 * Real.log (K : ℝ)) + (B : ℝ) * (E : ℝ) ≤ C_shift := by
              have hmax := le_max_right (0 : ℝ) (Real.log (3 * Real.log (K : ℝ)))
              change Real.log (3 * Real.log (K : ℝ)) + (B : ℝ) * (E : ℝ) ≤
                max 0 (Real.log (3 * Real.log (K : ℝ))) + (B : ℝ) * (E : ℝ)
              linarith only [hmax]
            have hω_cast : L - Real.log (3 * Real.log (K : ℝ)) <
                ((x.primeFactors.card : ℝ) + (B : ℝ) * (E : ℝ)) * (7 / 10 : ℝ) := by
              have hnn : 0 ≤ (x.primeFactors.card : ℝ) + (B : ℝ) * (E : ℝ) := by positivity
              have hmul : ((x.primeFactors.card : ℝ) + (B : ℝ) * (E : ℝ)) * Real.log 2 ≤
                  ((x.primeFactors.card : ℝ) + (B : ℝ) * (E : ℝ)) * (7 / 10 : ℝ) :=
                mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) hnn
              change L - Real.log (3 * Real.log (K : ℝ)) < _ at hlog3
              linarith only [hlog3, hmul]
            -- From 0.7 * (ω + BE) > L - log(3 log K), log(3 log K) + BE ≤ C_shift,
            -- BE ≥ 0, and 20 * C_shift + 10 ≤ L, get ω ≥ 1.3 * L
            linarith only [hω_cast, hCshift_ge, hBE_nonneg, hL_ge_shift, hL_ge40]
      -- Bound each of SqHi, SqLo, HighOm
      have hSqHi : (SqHi.card : ℝ) ≤ (ε / 16) * (N : ℝ) := by
        have h1 : (SqHi.card : ℝ) ≤ (N : ℝ) / (B : ℝ) := card_sqHi_le N B hB1
        have h2 : (N : ℝ) / (B : ℝ) = (N : ℝ) * (1 / (B : ℝ)) := by ring
        have h3 := mul_le_mul_of_nonneg_left hBε (le_of_lt hN_pos)
        linarith only [h1, h2, h3]
      have hSqLo : (SqLo.card : ℝ) ≤ (ε / 16) * (N : ℝ) := by
        have h1 : (SqLo.card : ℝ) ≤ (N : ℝ) * (B : ℝ) / (2 : ℝ) ^ (E + 1) := card_sqLo_le N B E
        have h2 : (N : ℝ) * (B : ℝ) / (2 : ℝ) ^ (E + 1) = (N : ℝ) * ((B : ℝ) / (2 : ℝ) ^ (E + 1)) := by ring
        have h3 := mul_le_mul_of_nonneg_left hEε (le_of_lt hN_pos)
        linarith only [h1, h2, h3]
      have hHighOm : (HighOm.card : ℝ) ≤ (ε / 8) * (N : ℝ) := by
        have hSN : primeRecipSum N ≤ L + 4 := sum_inv_primes_le N hN3
        have hSN_le : primeRecipSum N ≤ (11 / 10 : ℝ) * L := by linarith only [hSN, hL_ge40]
        have hM_gt : primeRecipSum N < (13 / 10 : ℝ) * L := by linarith only [hSN_le, hL_ge40]
        have hdiff_ge : (2 / 10 : ℝ) * L ≤ (13 / 10 : ℝ) * L - primeRecipSum N := by linarith only [hSN_le]
        have hcheb : (HighOm.card : ℝ) ≤
            3 * (N : ℝ) * primeRecipSum N / ((13 / 10 : ℝ) * L - primeRecipSum N) ^ 2 :=
          card_high_omega_le N ((13 / 10 : ℝ) * L) hM_gt
        have hnum : 3 * (N : ℝ) * primeRecipSum N ≤ 3 * (N : ℝ) * ((11 / 10 : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hSN_le (by positivity)
        have hden_pos : 0 < ((2 / 10 : ℝ) * L) ^ 2 := by positivity
        have hden : ((2 / 10 : ℝ) * L) ^ 2 ≤ ((13 / 10 : ℝ) * L - primeRecipSum N) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff_ge 2
        have hquot : 3 * (N : ℝ) * primeRecipSum N / ((13 / 10 : ℝ) * L - primeRecipSum N) ^ 2 ≤
            3 * (N : ℝ) * ((11 / 10 : ℝ) * L) / ((2 / 10 : ℝ) * L) ^ 2 :=
          div_le_div₀ (by positivity) hnum hden_pos hden
        have hsimp : 3 * (N : ℝ) * ((11 / 10 : ℝ) * L) / ((2 / 10 : ℝ) * L) ^ 2 =
            (330 / 4 : ℝ) * (N : ℝ) / L := by
          have hL_ne : L ≠ 0 := by linarith only [hL_ge40]
          field_simp
          ring
        have hfinal : (330 / 4 : ℝ) * (N : ℝ) / L ≤ (ε / 8) * (N : ℝ) := by
          rw [div_le_iff₀ (by linarith only [hL_ge40] : (0 : ℝ) < L)]
          have hLε : 1000 ≤ L * ε := (div_le_iff₀ hε).mp hL_ge_eps
          nlinarith only [hLε, hN_pos]
        linarith only [hcheb, hquot, hsimp, hfinal]
      have hcard3 : (Piece3.card : ℝ) ≤ (SqHi.card : ℝ) + (SqLo.card : ℝ) + (HighOm.card : ℝ) := by
        have h1 : Piece3.card ≤ SqHi.card + (SqLo.card + HighOm.card) :=
          le_trans (Finset.card_le_card hP3_sub)
            (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have h2 : (Piece3.card : ℝ) ≤ ((SqHi.card + (SqLo.card + HighOm.card) : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h2
        linarith only [h2]
      linarith only [hcard3, hSqHi, hSqLo, hHighOm]
    -- Combine Piece 1 + Piece 2 + Piece 3 ≤ (3/4) * ε * N ≤ ε * N
    have hcard_uncov : (Uncov.card : ℝ) ≤ (Piece1.card : ℝ) + (Piece2.card : ℝ) + (Piece3.card : ℝ) := by
      have h1 : Uncov.card ≤ Piece1.card + (Piece2.card + Piece3.card) :=
        le_trans (Finset.card_le_card huncov_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have h2 : (Uncov.card : ℝ) ≤ ((Piece1.card + (Piece2.card + Piece3.card) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      linarith only [h2]
    have hεN_pos : 0 ≤ ε * (N : ℝ) := by positivity
    linarith only [hcard_uncov, hP1, hP2, hP3, hεN_pos]

end PartsIArith

/-
# Robust Game Envelope and Density Recursion for Erdős Problem 872

This file formalizes the game-theoretic and density-recursion half of the proof that
`Erdos872.L n = o(n)`, disproving `Erdos872.erdos_872.parts.i`.

Given the self-rough covering hypothesis `SelfRoughCoverHyp` (proved in `ArithDecomp.lean`),
we establish:
1. Laminarity of self-rough tags (`selfRough_comparable_of_lcm_le`) and pairwise
   incomparability of minimal root cones (`minimalRoots_cone_incomparable`).
2. A compact inductive robust game envelope `SWin L p k` (with opening Prolonger moves,
   adaptive divisibility-upset erasures, and Prolonger passing) dominating `Erdos872.L n`.
3. A direct potential-function induction (without explicit game-trace machinery) implementing
   Shortener's greedy root-cone sweep, yielding the density recursion `c b ≤ c (b + 1) / 2`.
4. Deduction of `c 1 = 0`, hence `¬ ∃ ε > 0, ∀ᶠ n in atTop, (Erdos872.L n : ℝ) ≥ ε * n`.

Mathematical credit: the robust game envelope and self-rough root-cone sweep follow
Om Buddhdev (2026).
-/

namespace PartsIDisproof

open Filter Finset

/-- Shared arithmetic interface: for every `A ≥ 2` and `ε > 0`, all sufficiently large `N`
have a set `T` of self-rough tags `t ≤ N` with `A ≤ N / t ≤ √N` and least prime factor
strictly exceeding `N / t`, covering all but at most `ε * N` elements of `{1, ..., N}`. -/
def SelfRoughCoverHyp : Prop :=
  ∀ (A : ℕ), 2 ≤ A → ∀ (ε : ℝ), 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ T : Finset ℕ,
        (∀ t ∈ T, 1 ≤ t ∧ t ≤ N ∧ A ≤ N / t ∧ N / t ≤ Nat.sqrt N ∧
          ∀ p : ℕ, p.Prime → p ∣ t → N / t < p) ∧
        (((Finset.Icc 1 N).filter (fun x => ∀ t ∈ T, ¬ t ∣ x)).card : ℝ) ≤ ε * (N : ℝ)

/- ### Section 1: Self-rough tags and minimal root cones -/

/-- Lemma 3.1: Two self-rough tags with a common multiple `≤ N` are comparable under
divisibility. -/
@[category API, AMS 5 11 91]
lemma selfRough_comparable_of_lcm_le {N s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hrough_s : ∀ p : ℕ, p.Prime → p ∣ s → N / s < p)
    (hrough_t : ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    (hlcm : Nat.lcm s t ≤ N) :
    s ∣ t ∨ t ∣ s := by
  suffices h : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ a →
      (∀ p : ℕ, p.Prime → p ∣ b → N / b < p) →
      Nat.lcm a b ≤ N → b ∣ a by
    rcases le_total t s with hts | hst
    · exact Or.inr (h s t hs ht hts hrough_t hlcm)
    · exact Or.inl (h t s ht hs hst hrough_s (by rwa [Nat.lcm_comm]))
  intro a b ha hb hba hrough_b hlab
  by_contra hndvd
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hnotle : ¬ b.factorization ≤ a.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hb0 ha0).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  obtain ⟨p, hp_lt⟩ := hnotle
  have hp_pos : 0 < b.factorization p := lt_of_le_of_lt (Nat.zero_le _) hp_lt
  have hp_mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hp_pos)),
      Nat.dvd_of_factorization_pos (Nat.ne_of_gt hp_pos), hb0⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
  have hlt_p : N / b < p := hrough_b p hp_prime hp_dvd_b
  have hdiv_le : N / a ≤ N / b := Nat.div_le_div_left hba hb
  have hNa_lt_p : N / a < p := lt_of_le_of_lt hdiv_le hlt_p
  have hN_lt_ap : N < a * p := by
    have h1 : N < a * (N / a + 1) := by
      have hmod : N % a < a := Nat.mod_lt N ha
      have hdm := Nat.div_add_mod N a
      nlinarith
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hNa_lt_p)
  have hap_dvd : a * p ∣ Nat.lcm a b := by
    have hap0 : a * p ≠ 0 := Nat.mul_ne_zero ha0 hp_prime.ne_zero
    have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
    rw [← Nat.factorization_le_iff_dvd hap0 hlcm0, Finsupp.le_def]
    intro q
    rw [Nat.factorization_mul ha0 hp_prime.ne_zero, Finsupp.add_apply,
      Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [hp_prime.factorization_self]
      exact le_trans (Nat.succ_le_of_lt hp_lt) (le_max_right _ _)
    · rw [hp_prime.factorization, Finsupp.single_eq_of_ne hqp, add_zero]
      exact le_max_left _ _
  have hap_le : a * p ≤ Nat.lcm a b :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0 hb0)) hap_dvd
  omega

/-- The divisibility-minimal elements of a finite set of positive integers. -/
def minimalRoots (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun t => ∀ s ∈ T, s ∣ t → s = t)

@[category API, AMS 5 11 91]
lemma minimalRoots_subset (T : Finset ℕ) : minimalRoots T ⊆ T :=
  Finset.filter_subset _ _

/-- Every element of a set of positive integers is divisible by some minimal element. -/
@[category API, AMS 5 11 91]
lemma exists_minimalRoot_dvd {T : Finset ℕ} (hpos : ∀ t ∈ T, 1 ≤ t) {t : ℕ} (ht : t ∈ T) :
    ∃ r ∈ minimalRoots T, r ∣ t := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmin : ∀ s ∈ T, s ∣ n → s = n
    · exact ⟨n, Finset.mem_filter.mpr ⟨ht, hmin⟩, dvd_refl n⟩
    · push Not at hmin
      obtain ⟨s, hsT, hsn, hsne⟩ := hmin
      have hnpos : 0 < n := hpos n ht
      have hslt : s < n := lt_of_le_of_ne (Nat.le_of_dvd hnpos hsn) hsne
      obtain ⟨r, hr, hrs⟩ := ih s hslt hsT
      exact ⟨r, hr, dvd_trans hrs hsn⟩

/-- Distinct minimal self-rough tags have `lcm > N`. -/
@[category API, AMS 5 11 91]
lemma minimalRoots_lcm_gt {N : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, 1 ≤ t ∧ ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ minimalRoots T) (hr₂ : r₂ ∈ minimalRoots T) (hne : r₁ ≠ r₂) :
    N < Nat.lcm r₁ r₂ := by
  by_contra hle
  push Not at hle
  have hr₁T := minimalRoots_subset T hr₁
  have hr₂T := minimalRoots_subset T hr₂
  rcases selfRough_comparable_of_lcm_le (hT r₁ hr₁T).1 (hT r₂ hr₂T).1
      (hT r₁ hr₁T).2 (hT r₂ hr₂T).2 hle with h12 | h21
  · exact hne ((Finset.mem_filter.mp hr₂).2 r₁ hr₁T h12)
  · exact hne ((Finset.mem_filter.mp hr₁).2 r₂ hr₂T h21).symm

/-- Elements of distinct minimal root cones in `{1, ..., N}` are incomparable under
divisibility (and in particular disjoint). -/
@[category API, AMS 5 11 91]
lemma minimalRoots_cone_incomparable {N : ℕ} {R : Finset ℕ}
    (hlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {r₁ r₂ x y : ℕ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂)
    (hx : r₁ ∣ x) (hy : r₂ ∣ y) (hyN : y ≤ N) (hy0 : 0 < y) :
    ¬ x ∣ y := by
  intro hxy
  have hdvd : Nat.lcm r₁ r₂ ∣ y := Nat.lcm_dvd (dvd_trans hx hxy) hy
  have hle : Nat.lcm r₁ r₂ ≤ y := Nat.le_of_dvd hy0 hdvd
  have hgt := hlcm r₁ hr₁ r₂ hr₂ hne
  omega

/-- The quotient cone `C_r = {x ∈ Icc 1 N | r ∣ x}` has cardinality `N / r`. -/
@[category API, AMS 5 11 91]
lemma card_cone_eq_div {N r : ℕ} (hr : 1 ≤ r) :
    ((Finset.Icc 1 N).filter (r ∣ ·)).card = N / r := by
  have heq : (Finset.Icc 1 N).filter (r ∣ ·) = (Finset.Icc 1 (N / r)).image (r * ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      · exact (Nat.le_div_iff_mul_le hr).mpr (by linarith)
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right r m⟩
      · nlinarith
      · exact (Nat.le_div_iff_mul_le hr).mp hmN |> fun h => by linarith
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hr hab)]
  simp

/-- Disjointness of minimal root cones gives `∑ r ∈ R, (N / r) ≤ N`. -/
@[category API, AMS 5 11 91]
lemma sum_div_le_of_lcm_gt {N : ℕ} {R : Finset ℕ}
    (hpos : ∀ r ∈ R, 1 ≤ r)
    (hlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂) :
    ∑ r ∈ R, N / r ≤ N := by
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) (fun r => (Finset.Icc 1 N).filter (r ∣ ·)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    exact minimalRoots_cone_incomparable hlcm hr₁ hr₂ hne hx₁.2 hx₂.2 hx₂.1.2 hx₂.1.1 (dvd_refl x)
  calc
    ∑ r ∈ R, N / r
        = ∑ r ∈ R, ((Finset.Icc 1 N).filter (r ∣ ·)).card :=
          Finset.sum_congr rfl (fun r hr => (card_cone_eq_div (hpos r hr)).symm)
    _ = (R.biUnion (fun r => (Finset.Icc 1 N).filter (r ∣ ·))).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 1 N).card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
          exact (Finset.mem_filter.mp hxr).1
    _ = N := by simp

/- ### Section 2: Sub-downsets, moves, and quotient cone projections -/

/-- `L'` is obtained from `L` by erasing a divisibility-upset of `L`. -/
def IsSubDownset (L' L : Finset ℕ) : Prop :=
  L' ⊆ L ∧ ∀ y ∈ L', ∀ x ∈ L, x ∣ y → x ∈ L'

@[category API, AMS 5 11 91]
lemma isSubDownset_refl (L : Finset ℕ) : IsSubDownset L L :=
  ⟨Subset.refl L, fun _ _ _ hx _ => hx⟩

@[category API, AMS 5 11 91]
lemma isSubDownset_trans {L₁ L₂ L₃ : Finset ℕ}
    (h12 : IsSubDownset L₁ L₂) (h23 : IsSubDownset L₂ L₃) :
    IsSubDownset L₁ L₃ :=
  ⟨Subset.trans h12.1 h23.1, fun y hy x hx hxy => h12.2 y hy x (h23.2 y (h12.1 hy) x hx hxy) hxy⟩

@[category API, AMS 5 11 91]
lemma isSubDownset_empty (L : Finset ℕ) : IsSubDownset ∅ L :=
  ⟨Finset.empty_subset L, fun _ hy => absurd hy (Finset.notMem_empty _)⟩

/-- Selecting `x` removes all elements comparable with `x` under divisibility. -/
def afterMove (L : Finset ℕ) (x : ℕ) : Finset ℕ :=
  L.filter (fun y => ¬ y ∣ x ∧ ¬ x ∣ y)

@[category API, AMS 5 11 91]
lemma afterMove_subset (L : Finset ℕ) (x : ℕ) : afterMove L x ⊆ L :=
  Finset.filter_subset _ _

@[category API, AMS 5 11 91]
lemma notMem_afterMove_self (L : Finset ℕ) (x : ℕ) : x ∉ afterMove L x := by
  simp [afterMove]

@[category API, AMS 5 11 91]
lemma card_afterMove_lt {L : Finset ℕ} {x : ℕ} (hx : x ∈ L) :
    (afterMove L x).card < L.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨afterMove_subset L x, fun heq => notMem_afterMove_self L x (heq.symm ▸ hx)⟩

/-- Quotient projection of `L` onto the cone of `r`: `m ∈ proj r L ↔ r * m ∈ L` (for `r ≥ 1`). -/
def proj (r : ℕ) (L : Finset ℕ) : Finset ℕ :=
  (L.filter (r ∣ ·)).image (· / r)

@[category API, AMS 5 11 91]
lemma mem_proj_iff {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {m : ℕ} :
    m ∈ proj r L ↔ r * m ∈ L := by
  simp only [proj, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxL, ⟨k, rfl⟩⟩, rfl⟩
    rwa [Nat.mul_div_cancel_left k hr]
  · intro hrm
    exact ⟨r * m, ⟨hrm, dvd_mul_right r m⟩, Nat.mul_div_cancel_left m hr⟩

@[category API, AMS 5 11 91]
lemma proj_mono {r : ℕ} {L₁ L₂ : Finset ℕ} (h : L₁ ⊆ L₂) : proj r L₁ ⊆ proj r L₂ := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
  rw [Finset.mem_filter] at hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨h hx.1, hx.2⟩, rfl⟩

@[category API, AMS 5 11 91]
lemma proj_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ} (h : IsSubDownset L' L) :
    IsSubDownset (proj r L') (proj r L) := by
  refine ⟨proj_mono h.1, ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  exact h.2 (r * m₂) hm₂ (r * m₁) hm₁ (mul_dvd_mul_left r hm12)

/-- An external selection `x` (not divisible by `r`) acts on `proj r L` as an upset erasure! -/
@[category API, AMS 5 11 91]
lemma proj_afterMove_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ} (hndvd : ¬ r ∣ x) :
    IsSubDownset (proj r (afterMove L x)) (proj r L) := by
  refine ⟨proj_mono (afterMove_subset L x), ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  rw [afterMove, Finset.mem_filter] at hm₂ ⊢
  refine ⟨hm₁, ?_, ?_⟩
  · intro h
    exact hndvd (dvd_trans (dvd_mul_right r m₁) h)
  · intro h
    exact hm₂.2.2 (dvd_trans h (mul_dvd_mul_left r hm12))

/-- An internal selection `r * m` acts on `proj r L` exactly as `afterMove (proj r L) m`. -/
@[category API, AMS 5 11 91]
lemma proj_afterMove_internal {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) (m : ℕ) :
    proj r (afterMove L (r * m)) = afterMove (proj r L) m := by
  ext k
  simp only [mem_proj_iff hr, afterMove, Finset.mem_filter]
  have h1 : r * k ∣ r * m ↔ k ∣ m := mul_dvd_mul_iff_left (by omega)
  have h2 : r * m ∣ r * k ↔ m ∣ k := mul_dvd_mul_iff_left (by omega)
  rw [h1, h2]

/-- Selecting the root tag `r` clears its entire cone. -/
@[category API, AMS 5 11 91]
lemma proj_afterMove_root {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) :
    proj r (afterMove L r) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
  exact hm.2.2 (dvd_mul_right r m)

/-- Unprocessed cone invariant: if `r ∉ L → proj r L = ∅`, this is preserved by upset
erasures and by external selections `x` with `¬ r ∣ x`. -/
@[category API, AMS 5 11 91]
lemma root_dead_of_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ}
    (hsub : IsSubDownset L' L) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ L') :
    proj r L' = ∅ := by
  by_cases hrL : r ∈ L
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr] at hm
    exact hr' (hsub.2 (r * m) hm r hrL (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono hsub.1)

@[category API, AMS 5 11 91]
lemma root_dead_of_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ}
    (hndvd : ¬ r ∣ x) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ afterMove L x) :
    proj r (afterMove L x) = ∅ := by
  by_cases hrL : r ∈ L
  · rw [afterMove, Finset.mem_filter] at hr'
    have hxr : x ∣ r := by
      by_contra hnx
      exact hr' ⟨hrL, hndvd, hnx⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
    exact hm.2.2 (dvd_trans hxr (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono (afterMove_subset L x))

@[category API, AMS 5 11 91]
lemma proj_isSubDownset_Icc {N r : ℕ} (hr : 1 ≤ r) {D : Finset ℕ}
    (hD : IsSubDownset D (Finset.Icc 1 N)) :
    IsSubDownset (proj r D) (Finset.Icc 1 (N / r)) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_proj_iff hr] at hm
    have hrm := Finset.mem_Icc.mp (hD.1 hm)
    rw [Finset.mem_Icc]
    refine ⟨?_, (Nat.le_div_iff_mul_le hr).mpr (by linarith)⟩
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  · intro m₂ hm₂ m₁ hm₁ hm12
    rw [mem_proj_iff hr] at hm₂ ⊢
    rw [Finset.mem_Icc] at hm₁
    have hrm₁ : r * m₁ ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      refine ⟨by nlinarith, ?_⟩
      have := (Nat.le_div_iff_mul_le hr).mp hm₁.2
      linarith
    exact hD.2 (r * m₂) hm₂ (r * m₁) hrm₁ (mul_dvd_mul_left r hm12)

/- ### Section 3: The inductive robust game envelope `SWin` -/

/-- Phases of the robust game: Prolonger opening with `b` moves left, Shortener turn, or
regular Prolonger turn (with pass option). -/
inductive Phase where
  | openP (b : ℕ)
  | shortener
  | prolonger

/-- Phase tie-breaker for well-founded recursion: `0` for Shortener, `1` for Prolonger/opening. -/
def Phase.nonShort : Phase → ℕ
  | .shortener => 0
  | .prolonger => 1
  | .openP _ => 1

/-- `SWin L p k` holds when Shortener can guarantee at most `k` total selections from live
set `L` in phase `p`, against all adaptive upset erasures and Prolonger choices. -/
def SWin (L : Finset ℕ) (p : Phase) (k : ℕ) : Prop :=
  if L = ∅ then True
  else match p with
  | .openP 0 =>
      ∀ L', IsSubDownset L' L → SWin L' .shortener k
  | .openP (b + 1) =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k'
  | .prolonger =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k'
  | .shortener =>
      ∀ L', IsSubDownset L' L →
        L' = ∅ ∨ ∃ x : {y // y ∈ L'}, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x.1) .prolonger k'
termination_by 2 * L.card + p.nonShort
decreasing_by
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt x.2
    simp only [Phase.nonShort]
    omega

@[category API, AMS 5 11 91]
lemma SWin.empty (p : Phase) (k : ℕ) : SWin ∅ p k := by
  rw [SWin.eq_def]
  simp

@[category API, AMS 5 11 91]
lemma SWin.openP_zero {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L → SWin L' .shortener k) :
    SWin L (.openP 0) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

@[category API, AMS 5 11 91]
lemma SWin.openP_succ {L : Finset ℕ} {b k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k') :
    SWin L (.openP (b + 1)) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

@[category API, AMS 5 11 91]
lemma SWin.prolonger {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k') :
    SWin L .prolonger k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

@[category API, AMS 5 11 91]
lemma SWin.shortener {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      L' = ∅ ∨ ∃ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .prolonger k') :
    SWin L .shortener k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, hx, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, k', hk', hsw⟩

@[category API, AMS 5 11 91]
private lemma SWin.mono_k_shortener {L : Finset ℕ} {k₁ k₂ : ℕ}
    (h : SWin L .shortener k₁) (hle : k₁ ≤ k₂) :
    SWin L .shortener k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k₂
  · rw [SWin.eq_def] at h ⊢
    simp only [hL, ↓reduceIte] at h ⊢
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, k', le_trans hk' hle, hsw⟩

@[category API, AMS 5 11 91]
lemma SWin.mono_k {L : Finset ℕ} {p : Phase} {k₁ k₂ : ℕ} (h : SWin L p k₁) (hle : k₁ ≤ k₂) :
    SWin L p k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty p k₂
  · cases p with
    | shortener => exact h.mono_k_shortener hle
    | prolonger =>
      rw [SWin.eq_def] at h ⊢
      simp only [hL, ↓reduceIte] at h ⊢
      intro L' hL'
      refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
      obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
      exact ⟨k', le_trans hk' hle, hsw⟩
    | openP b =>
      cases b with
      | zero =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        exact fun L' hL' => (h L' hL').mono_k_shortener hle
      | succ b =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        intro L' hL'
        refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
        obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
        exact ⟨k', le_trans hk' hle, hsw⟩

@[category API, AMS 5 11 91]
lemma SWin.of_isSubDownset {L' L : Finset ℕ} {p : Phase} {k : ℕ}
    (h : SWin L p k) (hsub : IsSubDownset L' L) :
    SWin L' p k := by
  by_cases hL' : L' = ∅
  · subst hL'; exact SWin.empty p k
  · have hL : L ≠ ∅ := fun hemp => hL' (Finset.subset_empty.mp (hemp ▸ hsub.1))
    rw [SWin.eq_def] at h ⊢
    simp only [hL, hL', ↓reduceIte] at h ⊢
    cases p with
    | shortener => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | prolonger => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | openP b =>
      cases b with
      | zero => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
      | succ b => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)

@[category API, AMS 5 11 91]
lemma SWin.to_shortener_of_openP_zero {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 0) k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact h L (isSubDownset_refl L)

@[category API, AMS 5 11 91]
lemma SWin.to_shortener_of_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact (h L (isSubDownset_refl L)).1

@[category API, AMS 5 11 91]
lemma SWin.to_prolonger_of_openP_one {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 1) k) :
    SWin L .prolonger k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .prolonger k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    refine SWin.prolonger (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
    obtain ⟨k', hk', h0⟩ := (h L' hL').2 x hx
    exact ⟨k', hk', h0.to_shortener_of_openP_zero⟩

@[category API, AMS 5 11 91]
lemma SWin.openP_pred {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k) :
    SWin L (.openP b) k := by
  induction b generalizing L k with
  | zero =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP 0) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      exact SWin.openP_zero (fun L' hL' => (h L' hL').1)
  | succ b ih =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP (b + 1)) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      refine SWin.openP_succ (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
      obtain ⟨k', hk', hnext⟩ := (h L' hL').2 x hx
      exact ⟨k', hk', ih hnext⟩

@[category API, AMS 5 11 91]
lemma SWin.openP_of_le {L : Finset ℕ} {b₁ b₂ k : ℕ} (hle : b₁ ≤ b₂)
    (h : SWin L (.openP b₂) k) : SWin L (.openP b₁) k := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.openP_pred

@[category API, AMS 5 11 91]
lemma SWin.elim_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .shortener k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

@[category API, AMS 5 11 91]
lemma SWin.elim_openP_succ {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) (.openP b) k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

@[category API, AMS 5 11 91]
lemma SWin.elim_shortener {L : Finset ℕ} {k : ℕ} (h : SWin L .shortener k)
    (hne : L.Nonempty) :
    ∃ x ∈ L, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .prolonger k' := by
  have hL : L ≠ ∅ := hne.ne_empty
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  rcases h L (isSubDownset_refl L) with hemp | ⟨⟨x, hx⟩, k', hk', hsw⟩
  · exact absurd hemp hL
  · exact ⟨x, hx, k', hk', hsw⟩

/-- Trivial upper bound: Shortener always guarantees at most `L.card` selections. -/
@[category API, AMS 5 11 91]
lemma SWin_card (L : Finset ℕ) (p : Phase) : SWin L p L.card := by
  suffices h : ∀ n : ℕ, ∀ L : Finset ℕ, L.card ≤ n →
      SWin L .shortener L.card ∧ SWin L .prolonger L.card ∧ ∀ b, SWin L (.openP b) L.card by
    have := h L.card L (le_refl _)
    cases p with
    | shortener => exact this.1
    | prolonger => exact this.2.1
    | openP b => exact this.2.2 b
  intro n
  induction n with
  | zero =>
    intro L hL
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hL)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _, fun b => SWin.empty _ _⟩
  | succ n ih =>
    intro L hL
    have hshort : SWin L .shortener L.card := by
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact Or.inr ⟨x, hx, (afterMove L' x).card, by omega, (ih _ hsmall).2.1⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hshort_sub : ∀ L', IsSubDownset L' L → SWin L' .shortener L.card :=
      fun L' hL' => hshort.of_isSubDownset hL'
    have hprol : SWin L .prolonger L.card := by
      refine SWin.prolonger (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
      have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
      have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
      have hsmall : (afterMove L' x).card ≤ n := by omega
      exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).1⟩
    have hopen : ∀ b, SWin L (.openP b) L.card := by
      intro b
      induction b with
      | zero => exact SWin.openP_zero hshort_sub
      | succ b _ =>
        refine SWin.openP_succ (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).2.2 b⟩
    exact ⟨hshort, hprol, hopen⟩

/-- Exact minimax value of the robust game from `(L, p)`. -/
noncomputable def robustVal (L : Finset ℕ) (p : Phase) : ℕ :=
  sInf {k : ℕ | SWin L p k}

@[category API, AMS 5 11 91]
lemma SWin_robustVal (L : Finset ℕ) (p : Phase) : SWin L p (robustVal L p) :=
  Nat.sInf_mem ⟨L.card, SWin_card L p⟩

@[category API, AMS 5 11 91]
lemma robustVal_le_of_SWin {L : Finset ℕ} {p : Phase} {k : ℕ} (h : SWin L p k) :
    robustVal L p ≤ k :=
  Nat.sInf_le h

@[category API, AMS 5 11 91]
lemma robustVal_le_card (L : Finset ℕ) (p : Phase) : robustVal L p ≤ L.card :=
  robustVal_le_of_SWin (SWin_card L p)

/-- `V b N` is the maximum robust game value over all divisibility downsets `D ⊆ {1, ..., N}`
with at most `b` opening Prolonger moves. -/
noncomputable def V (b N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N))).sup
    (fun D => robustVal D (.openP b))

@[category API, AMS 5 11 91]
lemma robustVal_le_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    robustVal D (.openP b) ≤ V b N := by
  classical
  unfold V
  exact Finset.le_sup (f := fun D => robustVal D (.openP b))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.1, hD⟩)

@[category API, AMS 5 11 91]
lemma SWin_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    SWin D (.openP b) (V b N) :=
  (SWin_robustVal D (.openP b)).mono_k (robustVal_le_V hD)

@[category API, AMS 5 11 91]
lemma V_le_N (b N : ℕ) : V b N ≤ N := by
  classical
  unfold V
  apply Finset.sup_le
  intro D hD
  have hsub : D ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  calc
    robustVal D (.openP b) ≤ D.card := robustVal_le_card D (.openP b)
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

/- ### Section 4: Bridge from `Erdos872.L n` to `V 1 n` -/

@[category API, AMS 5 11 91]
lemma legalMoves_applyMove_eq_afterMove {n : ℕ} {p : Erdos872.GamePos n} {x : ℕ}
    (hx : x ∈ Erdos872.legalMoves p) :
    Erdos872.legalMoves (Erdos872.applyMove p x) = afterMove (Erdos872.legalMoves p) x := by
  ext y
  rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter, Erdos872.mem_legalMoves]
  simp only [Erdos872.applyMove, Finset.mem_erase, Erdos872.IsPrimitive]
  have hx' := Erdos872.mem_legalMoves.mp hx
  have hxprim := hx'.2
  constructor
  · rintro ⟨⟨hyx, hypool⟩, hsub, hantichain⟩
    refine ⟨⟨hypool, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      exact hsub (by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac))
    · intro a ha b hb hab
      have ha' : a ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac)
      have hb' : b ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp hb with rfl | hbc
        · exact Finset.mem_insert_self b _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbc)
      exact hantichain a ha' b hb' hab
    · exact hantichain y (Finset.mem_insert_self y _) x
        (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) hyx
    · exact hantichain x (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) y
        (Finset.mem_insert_self y _) (Ne.symm hyx)
  · rintro ⟨⟨hypool, hysub, hyanti⟩, hnyx, hnxy⟩
    have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
    refine ⟨⟨hyx, hypool⟩, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hysub (Finset.mem_insert_self a _)
      · exact hxprim.1 ha'
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp hb' with rfl | hbc
          · exact hnyx
          · exact hyanti a (Finset.mem_insert_self a _) b (Finset.mem_insert_of_mem hbc) hab
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rcases Finset.mem_insert.mp ha' with rfl | hac
          · exact hnxy
          · exact hyanti a (Finset.mem_insert_of_mem hac) b (Finset.mem_insert_self b _) hab
        · exact hxprim.2 a ha' b hb' hab

@[category API, AMS 5 11 91]
lemma gameValueAux_le_of_SWin {n : ℕ} (fuel : ℕ) (turn : Bool) (p : Erdos872.GamePos n) (k : ℕ)
    (hdisj : Disjoint p.claimed p.pool)
    (hwin : SWin (Erdos872.legalMoves p) (if turn then .prolonger else .shortener) k) :
    Erdos872.gameValueAux fuel turn p ≤ p.claimed.card + k := by
  induction fuel generalizing turn p k with
  | zero =>
    simp only [Erdos872.gameValueAux]
    omega
  | succ fuel ih =>
    simp only [Erdos872.gameValueAux]
    split_ifs with hne hturn
    · subst hturn
      simp only [↓reduceIte] at hwin
      apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      obtain ⟨k', hk', hnext⟩ := hwin.elim_prolonger hx
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih false (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      simp only [Bool.not_true]
      omega
    · have hfalse : turn = false := Bool.eq_false_iff.mpr hturn
      subst hfalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      obtain ⟨x, hx, k', hk', hnext⟩ := hwin.elim_shortener hne
      have hmem : Erdos872.gameValueAux fuel true (Erdos872.applyMove p x) ∈
          (Erdos872.legalMoves p).image
            (fun y => Erdos872.gameValueAux fuel (!false) (Erdos872.applyMove p y)) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmin := Finset.min'_le _ _ hmem
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih true (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      omega
    · omega

/-- The original Erdős 872 game value `Erdos872.L n` is dominated by `V 1 n`. -/
@[category API, AMS 5 11 91]
lemma erdos872_L_le_V_one (n : ℕ) : Erdos872.L n ≤ V 1 n := by
  have hwin : SWin (Finset.Icc 1 n) (.openP 1) (V 1 n) := SWin_V (isSubDownset_refl _)
  by_cases hn : n < 2
  · have hemp : (Erdos872.startPos n).pool = ∅ := by
      simp [Erdos872.startPos]
      omega
    have hL0 : Erdos872.L n = 0 := by
      unfold Erdos872.L Erdos872.gameLength
      rw [hemp, Finset.card_empty]
      simp [Erdos872.gameValueAux, Erdos872.startPos]
    omega
  · push Not at hn
    have hcard_pos : 0 < (Erdos872.startPos n).pool.card := by
      simp only [Erdos872.startPos, Nat.card_Icc]
      omega
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
    unfold Erdos872.L Erdos872.gameLength
    rw [hfuel]
    simp only [Erdos872.gameValueAux]
    split_ifs with hne
    · apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxpool : x ∈ Finset.Icc 2 n := (Erdos872.mem_legalMoves.mp hx).1
      have hxIcc : x ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc] at hxpool ⊢
        omega
      obtain ⟨k', hk', hnext0⟩ := hwin.elim_openP_succ hxIcc
      have hnext : SWin (afterMove (Finset.Icc 1 n) x) .shortener k' :=
        hnext0.to_shortener_of_openP_zero
      have hlm_eq : Erdos872.legalMoves (Erdos872.applyMove (Erdos872.startPos n) x) =
          afterMove (Finset.Icc 1 n) x := by
        ext y
        rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter]
        simp only [Erdos872.applyMove, Erdos872.startPos, Finset.mem_erase, Finset.mem_Icc,
          Erdos872.IsPrimitive]
        have hx2 : 2 ≤ x ∧ x ≤ n := Finset.mem_Icc.mp hxpool
        constructor
        · rintro ⟨⟨hyx, hy2, hyn⟩, _, hanti⟩
          refine ⟨⟨by omega, hyn⟩, ?_, ?_⟩
          · exact hanti y (Finset.mem_insert_self y _) x
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) hyx
          · exact hanti x (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) y
              (Finset.mem_insert_self y _) (Ne.symm hyx)
        · rintro ⟨⟨hy1, hyn⟩, hnyx, hnxy⟩
          have hy2 : 2 ≤ y := by
            by_contra hy1'
            have : y = 1 := by omega
            subst this
            exact hnyx (one_dvd x)
          have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
          refine ⟨⟨hyx, hy2, hyn⟩, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | hax
            · exact Finset.mem_Icc.mpr ⟨hy2, hyn⟩
            · rw [Finset.mem_singleton.mp hax]
              exact Finset.mem_Icc.mpr hx2
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | hax
            · rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact absurd rfl hab
              · rw [Finset.mem_singleton.mp hbx]
                exact hnyx
            · have hax' := Finset.mem_singleton.mp hax
              subst hax'
              rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact hnxy
              · have hbx' := Finset.mem_singleton.mp hbx
                subst hbx'
                exact absurd rfl hab
      have hdisj : Disjoint (Erdos872.applyMove (Erdos872.startPos n) x).claimed
          (Erdos872.applyMove (Erdos872.startPos n) x).pool := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      have hrec := gameValueAux_le_of_SWin fuel false
        (Erdos872.applyMove (Erdos872.startPos n) x) k' hdisj
        (by simpa [hlm_eq] using hnext)
      have hcard1 : (Erdos872.applyMove (Erdos872.startPos n) x).claimed.card = 1 := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      simp only [Bool.not_true]
      omega
    · simp [Erdos872.startPos]

/- ### Section 5: Greedy root-cone sweep via potential-function induction -/

section RootSweep

variable {N : ℕ} {R : Finset ℕ} {M : ℝ}

/-- Sum over `Act` after updating the budget of a single active cone `r₀ ∈ Act`. -/
@[category API, AMS 5 11 91]
lemma sum_update_of_mem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∈ Act) :
    ∑ r ∈ Act, Function.update lbud r₀ k' r + lbud r₀ = ∑ r ∈ Act, lbud r + k' := by
  have h1 := Finset.add_sum_erase Act (Function.update lbud r₀ k') hr₀
  have h2 := Finset.add_sum_erase Act lbud hr₀
  have heq : ∑ r ∈ Act.erase r₀, Function.update lbud r₀ k' r = ∑ r ∈ Act.erase r₀, lbud r :=
    Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k' lbud)
  rw [Function.update_self] at h1
  omega

/-- Sum over `insert r₀ Act` after adding a newly activated cone `r₀ ∉ Act`. -/
@[category API, AMS 5 11 91]
lemma sum_insert_update_of_notMem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∉ Act) :
    ∑ r ∈ insert r₀ Act, Function.update lbud r₀ k' r = k' + ∑ r ∈ Act, lbud r := by
  rw [Finset.sum_insert hr₀, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun r hr => Function.update_of_ne (by rintro rfl; exact hr₀ hr) k' lbud)

/-- Helper: `Nat.floor` monotonicity with exact `+ 1` step. -/
@[category API, AMS 5 11 91]
lemma floor_add_one_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 ≤ y) :
    Nat.floor x + 1 ≤ Nat.floor y := by
  rw [← Nat.floor_add_one hx]
  exact Nat.floor_mono hxy

/-- Maximum cone weight `N / r` over `U`. -/
def maxW (N : ℕ) (U : Finset ℕ) : ℕ :=
  U.sup (fun r => N / r)

@[category API, AMS 5 11 91]
lemma div_le_maxW {U : Finset ℕ} {r : ℕ} (hr : r ∈ U) : N / r ≤ maxW N U :=
  Finset.le_sup (f := fun r => N / r) hr

@[category API, AMS 5 11 91]
lemma maxW_mono {U₁ U₂ : Finset ℕ} (h : U₁ ⊆ U₂) : maxW N U₁ ≤ maxW N U₂ :=
  Finset.sup_mono h

/-- Potential at a free Shortener turn (no pending active-cone immediate response). -/
noncomputable def potShort (N : ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * ((∑ r ∈ U, N / r : ℕ) : ℝ)

/-- Potential at a regular Prolonger turn. -/
noncomputable def potProl (N : ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, N / r : ℕ) : ℝ) + (maxW N U : ℝ))

/-- Potential during Prolonger's opening phase with `rem` opening selections left. -/
noncomputable def potOpen (N : ℕ) (R E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, N / r : ℕ) : ℝ) + (rem : ℝ) * (maxW N R : ℝ))

@[category API, AMS 5 11 91]
lemma potShort_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potShort N E M L Act U lbud := by
  unfold potShort
  positivity

@[category API, AMS 5 11 91]
lemma potProl_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potProl N E M L Act U lbud := by
  unfold potProl
  positivity

@[category API, AMS 5 11 91]
lemma potOpen_nonneg (hM : 0 ≤ M) (R E L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) :
    0 ≤ potOpen N R E M L Act U lbud rem := by
  unfold potOpen
  positivity

@[category API, AMS 5 11 91]
lemma potShort_le_potProl (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    potShort N E M L Act U lbud ≤ potProl N E M L Act U lbud := by
  unfold potShort potProl
  have h : 0 ≤ (M / 2) * (maxW N U : ℝ) := by positivity
  linarith

@[category API, AMS 5 11 91]
lemma potShort_mono_L (_ : 0 ≤ M) {E L' L Act U : Finset ℕ} {lbud : ℕ → ℕ} (hsub : L' ⊆ L) :
    potShort N E M L' Act U lbud ≤ potShort N E M L Act U lbud := by
  unfold potShort
  have hc : (L' ∩ E).card ≤ (L ∩ E).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hcR : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) := Nat.cast_le.mpr hc
  linarith

@[category API, AMS 5 11 91]
lemma potProl_mono_L (_ : 0 ≤ M) {E L' L Act U : Finset ℕ} {lbud : ℕ → ℕ} (hsub : L' ⊆ L) :
    potProl N E M L' Act U lbud ≤ potProl N E M L Act U lbud := by
  unfold potProl
  have hc : (L' ∩ E).card ≤ (L ∩ E).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hcR : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) := Nat.cast_le.mpr hc
  linarith

/-- Post-opening invariant linking `L`, active cones `Act`, and unprocessed cones `U`. -/
structure PostInv (N b : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) .prolonger (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

@[category API, AMS 5 11 91]
lemma PostInv.of_isSubDownset {N b : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : PostInv N b R L Act U lbud) (hsub : IsSubDownset L' L) :
    PostInv N b R L' Act U lbud where
  hL_sub := Subset.trans hsub.1 inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => (inv.hact r hr).of_isSubDownset
    (proj_isSubDownset (hRpos r (inv.hAct_sub hr)) hsub)
  hU_down := fun r hr => isSubDownset_trans
    (proj_isSubDownset (hRpos r (inv.hU_sub hr)) hsub) (inv.hU_down r hr)
  hU_dead := fun r hr => root_dead_of_isSubDownset (hRpos r (inv.hU_sub hr)) hsub (inv.hU_dead r hr)
  hcleared := fun r hr hna hnu =>
    Finset.subset_empty.mp ((inv.hcleared r hr hna hnu) ▸ proj_mono hsub.1)

/-- Core simultaneous strong induction on `L.card` proving both `FreeShortener` and
`Prolonger` bounds with zero trace machinery. -/
@[category API, AMS 5 11 91]
lemma sweep_post_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b + 1) (N / r) : ℝ) ≤ M * ((N / r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ n : ℕ, ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      L.card ≤ n → PostInv N b R L Act U lbud →
      SWin L .shortener (Nat.floor (potShort N E M L Act U lbud)) ∧
      SWin L .prolonger (Nat.floor (potProl N E M L Act U lbud)) := by
  intro E n
  induction n with
  | zero =>
    intro L Act U lbud hcard _
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _⟩
  | succ n ih =>
    -- Helper: for any `x ∈ L'` with `r₀ ∈ R` and `r₀ ∣ x`, no other `r ∈ R` divides `x`.
    have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
        ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
      intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
      by_contra hne
      have hxIcc := Finset.mem_Icc.mp (hL' hx)
      exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
    -- Step 1: prove `FreeShortener` for any `L` with `L.card ≤ n + 1`.
    have hShort : ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
        L.card ≤ n + 1 → PostInv N b R L Act U lbud →
        SWin L .shortener (Nat.floor (potShort N E M L Act U lbud)) := by
      intro L Act U lbud hcard inv
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · have inv' := inv.of_isSubDownset hRpos hL'
        have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
        let Ulive := U.filter (· ∈ L')
        by_cases hUlive : Ulive.Nonempty
        · -- Clause 2: Root sweep! Pick `r* ∈ Ulive` maximizing `N / r`.
          obtain ⟨rstar, hrstar_mem, hrstar_max⟩ :=
            Finset.exists_max_image Ulive (fun r => N / r) hUlive
          have hrstarU : rstar ∈ U := (Finset.mem_filter.mp hrstar_mem).1
          have hrstarL' : rstar ∈ L' := (Finset.mem_filter.mp hrstar_mem).2
          have hrstarR : rstar ∈ R := inv'.hU_sub hrstarU
          have hrstar_pos : 1 ≤ rstar := hRpos rstar hrstarR
          let Lnext := afterMove L' rstar
          let Unext := Ulive.erase rstar
          have hUnext_sub : Unext ⊆ U :=
            Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _)
          have inv_next : PostInv N b R Lnext Act Unext lbud := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, Subset.trans hUnext_sub inv'.hU_sub,
              Disjoint.mono_right hUnext_sub inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              have hne_r : r ≠ rstar := fun h =>
                Finset.disjoint_left.mp inv'.hdisj hr (h ▸ hrstarU)
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hAct_sub hr) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact (inv'.hact r hr).of_isSubDownset
                (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              by_cases hrU : r ∈ U
              · by_cases hreq : r = rstar
                · subst hreq
                  exact proj_afterMove_root hrstar_pos L'
                · have hnotlive : r ∉ Ulive := fun hl =>
                    hnu (Finset.mem_erase.mpr ⟨hreq, hl⟩)
                  have hrnotL' : r ∉ L' := fun h =>
                    hnotlive (Finset.mem_filter.mpr ⟨hrU, h⟩)
                  have hemp := inv'.hU_dead r hrU hrnotL'
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono (afterMove_subset L' rstar))
              · exact Finset.subset_empty.mp
                  ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' rstar))
          have hlt : Lnext.card ≤ n := by
            have := card_afterMove_lt hrstarL'
            dsimp only [Lnext]
            omega
          have hprol_next := (ih Lnext Act Unext lbud hlt inv_next).2
          -- Potential inequality: `potProl(Lnext, Act, Unext) + 1 ≤ potShort(L, Act, U)`
          have hpot : potProl N E M Lnext Act Unext lbud + 1 ≤ potShort N E M L Act U lbud := by
            unfold potProl potShort
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : Unext.card + 1 ≤ U.card := by
              have h1 : Unext.card + 1 = Ulive.card := by
                have := Finset.card_erase_add_one hrstar_mem
                omega
              have h2 : Ulive.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            have hUcardR : (Unext.card : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hUcard
            have hmax_le : maxW N Unext ≤ N / rstar := by
              unfold maxW
              apply Finset.sup_le
              intro r hr
              exact hrstar_max r (Finset.erase_subset _ _ hr)
            have hsum_le : ∑ r ∈ Unext, N / r + maxW N Unext ≤ ∑ r ∈ U, N / r := by
              have h1 : ∑ r ∈ Unext, N / r + N / rstar = ∑ r ∈ Ulive, N / r :=
                Finset.sum_erase_add Ulive (fun r => N / r) hrstar_mem
              have h2 : ∑ r ∈ Ulive, N / r ≤ ∑ r ∈ U, N / r :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              omega
            have hsum_leR : ((∑ r ∈ Unext, N / r : ℕ) : ℝ) + (maxW N Unext : ℝ) ≤
                ((∑ r ∈ U, N / r : ℕ) : ℝ) := by exact_mod_cast hsum_le
            have hM2 : 0 ≤ M / 2 := by positivity
            nlinarith
          exact Or.inr ⟨rstar, hrstarL', Nat.floor (potProl N E M Lnext Act Unext lbud),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
        · -- `Ulive = ∅`: every unprocessed cone is dead! Drop `U := ∅`.
          have hUdead_all : ∀ r ∈ U, proj r L' = ∅ := by
            intro r hrU
            have hrnotL' : r ∉ L' := fun h =>
              hUlive ⟨r, Finset.mem_filter.mpr ⟨hrU, h⟩⟩
            exact inv'.hU_dead r hrU hrnotL'
          by_cases hAct_live : ∃ r ∈ Act, (proj r L').Nonempty
          · -- Clause 3: Advance an active cone!
            obtain ⟨r₀, hr₀Act, hr₀ne⟩ := hAct_live
            have hr₀R : r₀ ∈ R := inv'.hAct_sub hr₀Act
            have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
            have hsw_short : SWin (proj r₀ L') .shortener (lbud r₀) :=
              (inv'.hact r₀ hr₀Act).to_shortener_of_prolonger
            obtain ⟨m₀, hm₀, k', hk', hnext_r₀⟩ := hsw_short.elim_shortener hr₀ne
            have hxL' : r₀ * m₀ ∈ L' := (mem_proj_iff hr₀pos).mp hm₀
            let Lnext := afterMove L' (r₀ * m₀)
            let lbud' := Function.update lbud r₀ k'
            have inv_next : PostInv N b R Lnext Act ∅ lbud' := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                by_cases hreq : r = r₀
                · subst hreq
                  simp only [lbud', Function.update_self]
                  rwa [proj_afterMove_internal hr₀pos L' m₀]
                · simp only [lbud', Function.update_of_ne hreq]
                  have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  exact (inv'.hact r hr).of_isSubDownset
                    (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hxL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud' hlt inv_next).2
            have hpot : potProl N E M Lnext Act ∅ lbud' + 1 ≤ potShort N E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card
                  (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
              have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
                have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                dsimp only [lbud']
                omega
              have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                  ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, N / r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨r₀ * m₀, hxL', Nat.floor (potProl N E M Lnext Act ∅ lbud'),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
          · -- Clause 4: Every cone in `R` is empty; pick any `y ∈ L'` (must lie in `E`).
            push Not at hAct_live
            obtain ⟨y, hyL'⟩ := hne
            have hy_ndvd : ∀ r ∈ R, ¬ r ∣ y := by
              intro r hrR hry
              obtain ⟨m, rfl⟩ := hry
              have hm : m ∈ proj r L' := (mem_proj_iff (hRpos r hrR)).mpr hyL'
              by_cases hrAct : r ∈ Act
              · exact Finset.notMem_empty m (hAct_live r hrAct ▸ hm)
              · by_cases hrU : r ∈ U
                · exact Finset.notMem_empty m (hUdead_all r hrU ▸ hm)
                · exact Finset.notMem_empty m (inv'.hcleared r hrR hrAct hrU ▸ hm)
            have hyE : y ∈ L' ∩ E :=
              Finset.mem_inter.mpr ⟨hyL', Finset.mem_filter.mpr ⟨inv'.hL_sub hyL', hy_ndvd⟩⟩
            let Lnext := afterMove L' y
            have inv_next : PostInv N b R Lnext Act ∅ lbud := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                exact (inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hy_ndvd r (inv'.hAct_sub hr)))
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' y))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' y))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hyL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud hlt inv_next).2
            have hpot : potProl N E M Lnext Act ∅ lbud + 1 ≤ potShort N E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
                have := heq.symm ▸ hyE
                exact notMem_afterMove_self L' y (Finset.mem_inter.mp this).1
              have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
                Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
              have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
                exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, N / r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨y, hyL', Nat.floor (potProl N E M Lnext Act ∅ lbud),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    -- Step 2: prove `Prolonger` for any `L` with `L.card ≤ n + 1`.
    intro L Act U lbud hcard inv
    refine ⟨hShort L Act U lbud hcard inv, ?_⟩
    refine SWin.prolonger (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
    refine ⟨?_, ?_⟩
    · -- Prolonger passes: enters `FreeShortener` on `L'`.
      exact (hShort L' Act U lbud hcard' inv').mono_k
        (Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
          (potProl_mono_L hM hL'.1)))
    · -- Prolonger selects `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Case 1: `r₀` is ALREADY active -> Clause 1 immediate local response!
          obtain ⟨k', hk', hloc_short⟩ := (inv'.hact r₀ hr₀Act).elim_prolonger hm₀
          let L₁ := afterMove L' (r₀ * m₀)
          let lbud₁ := Function.update lbud r₀ k'
          have hL₁_card : L₁.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [L₁]
            omega
          have hsw_L₁ : SWin L₁ .shortener (Nat.floor (potProl N E M L₁ Act U lbud₁)) := by
            refine SWin.shortener (fun L₂ hL₂ => ?_)
            have hL₂_sub : L₂ ⊆ Finset.Icc 1 N :=
              Subset.trans hL₂.1 (Subset.trans (afterMove_subset _ _) inv'.hL_sub)
            have hL₂_card : L₂.card ≤ n := le_trans (Finset.card_le_card hL₂.1) hL₁_card
            have hloc₂ : SWin (proj r₀ L₂) .shortener k' := by
              have hsub2 : IsSubDownset (proj r₀ L₂) (afterMove (proj r₀ L') m₀) := by
                have h1 := proj_isSubDownset hr₀pos hL₂
                rwa [proj_afterMove_internal hr₀pos L' m₀] at h1
              exact hloc_short.of_isSubDownset hsub2
            by_cases hcone_ne : (proj r₀ L₂).Nonempty
            · -- Subcase 1b: local cone `r₀` is still nonempty -> Shortener responds inside `r₀`!
              obtain ⟨m₂, hm₂, k'', hk'', hloc_prol⟩ := hloc₂.elim_shortener hcone_ne
              have hyL₂ : r₀ * m₂ ∈ L₂ := (mem_proj_iff hr₀pos).mp hm₂
              let L₃ := afterMove L₂ (r₀ * m₂)
              let lbud₂ := Function.update lbud r₀ k''
              have hL₃_card : L₃.card ≤ n := by
                have := card_afterMove_lt hyL₂
                dsimp only [L₃]
                omega
              have inv₃ : PostInv N b R L₃ Act U lbud₂ := by
                refine ⟨Subset.trans (afterMove_subset _ _) hL₂_sub,
                  inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    simp only [lbud₂, Function.update_self]
                    rwa [proj_afterMove_internal hr₀pos L₂ m₂]
                  · simp only [lbud₂, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                      hreq (unique_root hL₂_sub hyL₂ (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₂))
                    have h1 := (inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₁)
                    have h2 := h1.of_isSubDownset (proj_isSubDownset (hRpos r (inv'.hAct_sub hr)) hL₂)
                    exact h2.of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_afterMove_external hrp hndvd₂)
                    (isSubDownset_trans (proj_isSubDownset hrp hL₂)
                      (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr)))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  have hd₁ := root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr)
                  have hd₂ := root_dead_of_isSubDownset hrp hL₂ hd₁
                  exact root_dead_of_external hrp hndvd₂ hd₂
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  have hsub3 : L₃ ⊆ L' :=
                    Subset.trans (afterMove_subset _ _)
                      (Subset.trans hL₂.1 (afterMove_subset _ _))
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono hsub3)
              have hprol₃ := (ih L₃ Act U lbud₂ hL₃_card inv₃).2
              have hpot₃ : potProl N E M L₃ Act U lbud₂ + 1 ≤
                  potProl N E M L₁ Act U lbud₁ := by
                unfold potProl
                have hE_le : ((L₃ ∩ E).card : ℝ) ≤ ((L₁ ∩ E).card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card
                    (Finset.inter_subset_inter_right
                      (Subset.trans (afterMove_subset _ _) hL₂.1)))
                have hsum_step : ∑ r ∈ Act, lbud₂ r + 1 ≤ ∑ r ∈ Act, lbud₁ r := by
                  have h1 := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                  have h2 := sum_update_of_mem (lbud := lbud) (k' := k'') hr₀Act
                  dsimp only [lbud₁, lbud₂]
                  omega
                have hsum_stepR : ((∑ r ∈ Act, lbud₂ r : ℕ) : ℝ) + 1 ≤
                    ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) := by exact_mod_cast hsum_step
                linarith
              exact Or.inr ⟨r₀ * m₂, hyL₂, Nat.floor (potProl N E M L₃ Act U lbud₂),
                floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₃, hprol₃⟩
            · -- Subcase 1a: local cone `r₀` became empty! Fall through to `FreeShortener` on `L₂`!
              have hcone_emp : proj r₀ L₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcone_ne
              have inv₂ : PostInv N b R L₂ Act U lbud₁ := by
                refine ⟨hL₂_sub, inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    rw [hcone_emp]
                    exact SWin.empty _ _
                  · simp only [lbud₁, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hrp := hRpos r (inv'.hAct_sub hr)
                    exact ((inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external hrp hndvd₁)).of_isSubDownset
                        (proj_isSubDownset hrp hL₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_isSubDownset hrp hL₂)
                    (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact root_dead_of_isSubDownset hrp hL₂
                    (root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr))
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  exact Finset.subset_empty.mp
                    (hemp ▸ proj_mono (Subset.trans hL₂.1 (afterMove_subset _ _)))
              have hshort₂ := (ih L₂ Act U lbud₁ hL₂_card inv₂).1
              have hle_floor : Nat.floor (potShort N E M L₂ Act U lbud₁) ≤
                  Nat.floor (potProl N E M L₁ Act U lbud₁) :=
                Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
                  (potProl_mono_L hM hL₂.1))
              have hshort₂' := hshort₂.mono_k hle_floor
              by_cases hL₂ne : L₂.Nonempty
              · exact Or.inr (hshort₂'.elim_shortener hL₂ne)
              · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hL₂ne)
          -- Step potential from `L` to `L₁`
          have hpot₁ : potProl N E M L₁ Act U lbud₁ + 1 ≤ potProl N E M L Act U lbud := by
            unfold potProl
            have hE_le : ((L₁ ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud₁ r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud₁]
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            linarith
          exact ⟨Nat.floor (potProl N E M L₁ Act U lbud₁),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₁, hsw_L₁⟩
        · -- `r₀ ∉ Act`: must be in `U` (since `m₀ ∈ proj r₀ L'` is nonempty!).
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          -- Activate `r₀`! `V (b + 1) (N / r₀)` gives `SWin (proj r₀ L') (.openP 2) (V (b+1) (N/r₀))`.
          have hsw_open2 : SWin (proj r₀ L') (.openP 2) (V (b + 1) (N / r₀)) :=
            (SWin_V (inv'.hU_down r₀ hr₀U)).openP_of_le (by omega)
          obtain ⟨k', hk', hnext_open1⟩ := hsw_open2.elim_openP_succ hm₀
          have hnext_prol : SWin (afterMove (proj r₀ L') m₀) .prolonger k' :=
            hnext_open1.to_prolonger_of_openP_one
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have hLnext_card : Lnext.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [Lnext]
            omega
          have inv_next : PostInv N b R Lnext Act' U' lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              Finset.insert_subset hr₀R inv'.hAct_sub,
              Subset.trans (Finset.erase_subset _ _) inv'.hU_sub,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase r₀ U,
                Disjoint.mono_right (Finset.erase_subset _ _) inv'.hdisj⟩
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrAct
              · simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · have hne_r : r ≠ r₀ := fun h => hr₀Act (h ▸ hrAct)
                simp only [lbud', Function.update_of_ne hne_r]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hne_r (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hrAct) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact (inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              have hne_r : r ≠ r₀ := fun h => hna (h ▸ Finset.mem_insert_self r₀ Act)
              have hna' : r ∉ Act := fun h => hna (Finset.mem_insert_of_mem h)
              have hnu' : r ∉ U := fun h => hnu (Finset.mem_erase.mpr ⟨hne_r, h⟩)
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna' hnu') ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hshort_next := (ih Lnext Act' U' lbud' hLnext_card inv_next).1
          -- Potential inequality: `potShort(Lnext, Act', U', lbud') + 1 ≤ potProl(L, Act, U, lbud)`
          have hpot : potShort N E M Lnext Act' U' lbud' + 1 ≤ potProl N E M L Act U lbud := by
            unfold potShort potProl
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((N / r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (V (b + 1) (N / r₀) : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', N / r + N / r₀ = ∑ r ∈ U, N / r :=
              Finset.sum_erase_add U (fun r => N / r) hr₀U
            have hsum_UR : ((∑ r ∈ U', N / r : ℕ) : ℝ) + ((N / r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, N / r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((N / r₀ : ℕ) : ℝ) ≤ (maxW N U : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀U)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            nlinarith
          exact ⟨Nat.floor (potShort N E M Lnext Act' U' lbud'),
            floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩
      · -- Case 3: `x ∈ E` (outside all root cones).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have hLnext_card : Lnext.card ≤ n := by
          have := card_afterMove_lt hxL'
          dsimp only [Lnext]
          omega
        have inv_next : PostInv N b R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact (inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hexR r (inv'.hAct_sub hr)))
          · intro r hr
            exact isSubDownset_trans
              (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr)))
              (inv'.hU_down r hr)
          · intro r hr
            exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr))
              (inv'.hU_dead r hr)
          · intro r hr hna hnu
            exact Finset.subset_empty.mp
              ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' x))
        have hshort_next := (ih Lnext Act U lbud hLnext_card inv_next).1
        have hpot : potShort N E M Lnext Act U lbud + 1 ≤ potProl N E M L Act U lbud := by
          unfold potShort potProl
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW N U : ℝ) := by positivity
          linarith
        exact ⟨Nat.floor (potShort N E M Lnext Act U lbud),
          floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩

/-- Opening-phase invariant with `rem` opening selections remaining (`rem ≤ b`). -/
structure OpenInv (N b rem : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) (.openP (rem + 1)) (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

@[category API, AMS 5 11 91]
lemma OpenInv.toPostInv {N b rem : ℕ} {R L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) :
    PostInv N b R L Act U lbud where
  hL_sub := inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => ((inv.hact r hr).openP_of_le (by omega)).to_prolonger_of_openP_one
  hU_down := inv.hU_down
  hU_dead := inv.hU_dead
  hcleared := inv.hcleared

@[category API, AMS 5 11 91]
lemma OpenInv.of_isSubDownset {N b rem : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) (hsub : IsSubDownset L' L) :
    OpenInv N b rem R L' Act U lbud where
  hL_sub := Subset.trans hsub.1 inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => (inv.hact r hr).of_isSubDownset
    (proj_isSubDownset (hRpos r (inv.hAct_sub hr)) hsub)
  hU_down := fun r hr => isSubDownset_trans
    (proj_isSubDownset (hRpos r (inv.hU_sub hr)) hsub) (inv.hU_down r hr)
  hU_dead := fun r hr => root_dead_of_isSubDownset (hRpos r (inv.hU_sub hr)) hsub (inv.hU_dead r hr)
  hcleared := fun r hr hna hnu =>
    Finset.subset_empty.mp ((inv.hcleared r hr hna hnu) ▸ proj_mono hsub.1)

/-- Induction on `rem ≤ b` handling Prolonger's opening phase. -/
@[category API, AMS 5 11 91]
lemma sweep_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b + 1) (N / r) : ℝ) ≤ M * ((N / r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ rem : ℕ, rem ≤ b → ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      OpenInv N b rem R L Act U lbud →
      SWin L (.openP rem) (Nat.floor (potOpen N R E M L Act U lbud rem)) := by
  intro E rem
  have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
      ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
    intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
    by_contra hne
    have hxIcc := Finset.mem_Icc.mp (hL' hx)
    exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
  induction rem with
  | zero =>
    intro _ L Act U lbud inv
    refine SWin.openP_zero (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
      L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
    refine hshort.mono_k (Nat.floor_mono ?_)
    unfold potShort potOpen
    have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ rem ih =>
    intro hremb L Act U lbud inv
    refine SWin.openP_succ (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    refine ⟨?_, ?_⟩
    · -- Prolonger ends opening early -> enters `FreeShortener`.
      have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
        L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
      refine hshort.mono_k (Nat.floor_mono ?_)
      unfold potShort potOpen
      have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
      have hrem0 : 0 ≤ (M / 2) * (((rem + 1 : ℕ) : ℝ) * (maxW N R : ℝ)) := by positivity
      linarith
    · -- Prolonger makes an opening selection `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Selection inside already-active cone `r₀`.
          obtain ⟨k', hk', hnext_r₀⟩ := (inv'.hact r₀ hr₀Act).elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act U lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              by_cases hreq : r = r₀
              · subst hreq
                simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · simp only [lbud', Function.update_of_ne hreq]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact ((inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)).openP_pred
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) hndvd)
                (inv'.hU_down r hr)
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) hndvd (inv'.hU_dead r hr)
            · intro r hr hna hnu
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hnext := ih (by omega) Lnext Act U lbud' inv_next
          have hpot : potOpen N R E M Lnext Act U lbud' rem + 1 ≤
              potOpen N R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud']
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            have hmax0 : 0 ≤ (M / 2) * (maxW N R : ℝ) := by positivity
            push_cast at hsum_stepR ⊢
            linarith
          exact ⟨Nat.floor (potOpen N R E M Lnext Act U lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
        · -- Selection activates an unprocessed cone `r₀ ∈ U`.
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          have hsw_open : SWin (proj r₀ L') (.openP (rem + 2)) (V (b + 1) (N / r₀)) :=
            (SWin_V (inv'.hU_down r₀ hr₀U)).openP_of_le (by omega)
          obtain ⟨k', hk', hnext_r₀⟩ := hsw_open.elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act' U' lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              Finset.insert_subset hr₀R inv'.hAct_sub,
              Subset.trans (Finset.erase_subset _ _) inv'.hU_sub,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase r₀ U,
                Disjoint.mono_right (Finset.erase_subset _ _) inv'.hdisj⟩
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrAct
              · simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · have hne_r : r ≠ r₀ := fun h => hr₀Act (h ▸ hrAct)
                simp only [lbud', Function.update_of_ne hne_r]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hne_r (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hrAct) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact ((inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)).openP_pred
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              have hne_r : r ≠ r₀ := fun h => hna (h ▸ Finset.mem_insert_self r₀ Act)
              have hna' : r ∉ Act := fun h => hna (Finset.mem_insert_of_mem h)
              have hnu' : r ∉ U := fun h => hnu (Finset.mem_erase.mpr ⟨hne_r, h⟩)
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna' hnu') ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hnext := ih (by omega) Lnext Act' U' lbud' inv_next
          have hpot : potOpen N R E M Lnext Act' U' lbud' rem + 1 ≤
              potOpen N R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((N / r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (V (b + 1) (N / r₀) : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', N / r + N / r₀ = ∑ r ∈ U, N / r :=
              Finset.sum_erase_add U (fun r => N / r) hr₀U
            have hsum_UR : ((∑ r ∈ U', N / r : ℕ) : ℝ) + ((N / r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, N / r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((N / r₀ : ℕ) : ℝ) ≤ (maxW N R : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀R)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            push_cast at hsum_UR ⊢
            nlinarith
          exact ⟨Nat.floor (potOpen N R E M Lnext Act' U' lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
      · -- Selection outside all root cones (`x ∈ E`).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have inv_next : OpenInv N b rem R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact ((inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr))
                (hexR r (inv'.hAct_sub hr)))).openP_pred
          · intro r hr
            exact isSubDownset_trans
              (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr)))
              (inv'.hU_down r hr)
          · intro r hr
            exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr))
              (inv'.hU_dead r hr)
          · intro r hr hna hnu
            exact Finset.subset_empty.mp
              ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' x))
        have hnext := ih (by omega) Lnext Act U lbud inv_next
        have hpot : potOpen N R E M Lnext Act U lbud rem + 1 ≤
            potOpen N R E M L Act U lbud (rem + 1) := by
          unfold potOpen
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW N R : ℝ) := by positivity
          push_cast
          linarith
        exact ⟨Nat.floor (potOpen N R E M Lnext Act U lbud rem),
          floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩

/-- Master finite bound on `V b N` from a self-rough cover `T`. -/
@[category API, AMS 5 11 91]
lemma V_bound_of_cover {N b A : ℕ} (hb : 1 ≤ b) (hA : 2 ≤ A)
    {T : Finset ℕ} {ε M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ t ∈ T, 1 ≤ t ∧ t ≤ N ∧ A ≤ N / t ∧ N / t ≤ Nat.sqrt N ∧
      ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    (hE_card : (((Finset.Icc 1 N).filter (fun x => ∀ t ∈ T, ¬ t ∣ x)).card : ℝ) ≤ ε * (N : ℝ))
    (hM_bound : ∀ m : ℕ, A ≤ m → (V (b + 1) m : ℝ) ≤ M * (m : ℝ)) :
    (V b N : ℝ) ≤ ε * (N : ℝ) + (N : ℝ) / (A : ℝ) +
      (M / 2) * ((N : ℝ) + (b : ℝ) * (Nat.sqrt N : ℝ)) := by
  let R := minimalRoots T
  have hRsub : R ⊆ T := minimalRoots_subset T
  have hRpos : ∀ r ∈ R, 1 ≤ r := fun r hr => (hT r (hRsub hr)).1
  have hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂ :=
    fun _ hr₁ _ hr₂ hne =>
      minimalRoots_lcm_gt (fun t ht => ⟨(hT t ht).1, (hT t ht).2.2.2.2⟩) hr₁ hr₂ hne
  let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
  have hE_sub : E ⊆ (Finset.Icc 1 N).filter (fun x => ∀ t ∈ T, ¬ t ∣ x) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, fun t ht htx => ?_⟩
    obtain ⟨r, hrR, hrt⟩ := exists_minimalRoot_dvd (fun s hs => (hT s hs).1) ht
    exact hx.2 r hrR (dvd_trans hrt htx)
  have hE_le : (E.card : ℝ) ≤ ε * (N : ℝ) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card hE_sub)) hE_card
  have hsum_R : ∑ r ∈ R, N / r ≤ N := sum_div_le_of_lcm_gt hRpos hRlcm
  have hRcard_mul : R.card * A ≤ N := by
    calc
      R.card * A = ∑ _r ∈ R, A := by simp
      _ ≤ ∑ r ∈ R, N / r := Finset.sum_le_sum (fun r hr => (hT r (hRsub hr)).2.2.1)
      _ ≤ N := hsum_R
  have hRcard_le : (R.card : ℝ) ≤ (N : ℝ) / (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by positivity
    rw [le_div_iff₀ hApos]
    exact_mod_cast hRcard_mul
  have hmaxW_le : maxW N R ≤ Nat.sqrt N := by
    unfold maxW
    apply Finset.sup_le
    intro r hr
    exact (hT r (hRsub hr)).2.2.2.1
  have hV_le : ∀ D : Finset ℕ, IsSubDownset D (Finset.Icc 1 N) →
      (robustVal D (.openP b) : ℝ) ≤ ε * (N : ℝ) + (N : ℝ) / (A : ℝ) +
        (M / 2) * ((N : ℝ) + (b : ℝ) * (Nat.sqrt N : ℝ)) := by
    intro D hD
    have inv0 : OpenInv N b b R D ∅ R (fun _ => 0) := by
      refine ⟨hD.1, Finset.empty_subset R, Subset.refl R, Finset.disjoint_empty_left R,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun r hr => proj_isSubDownset_Icc (hRpos r hr) hD,
        ?_, fun r hr _ hnu => absurd hr hnu⟩
      intro r hr hrD
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_proj_iff (hRpos r hr)] at hm
      have hrIcc : r ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨(hT r (hRsub hr)).1, (hT r (hRsub hr)).2.1⟩
      exact hrD (hD.2 (r * m) hm r hrIcc (dvd_mul_right r m))
    have hsw := sweep_opening hb hRpos hRlcm hM
      (fun r hr => hM_bound (N / r) (hT r (hRsub hr)).2.2.1)
      b (le_refl b) D ∅ R (fun _ => 0) inv0
    have hrv : robustVal D (.openP b) ≤
        Nat.floor (potOpen N R E M D ∅ R (fun _ => 0) b) :=
      robustVal_le_of_SWin hsw
    have hrvR : (robustVal D (.openP b) : ℝ) ≤ potOpen N R E M D ∅ R (fun _ => 0) b :=
      le_trans (Nat.cast_le.mpr hrv)
        (Nat.floor_le (potOpen_nonneg hM _ _ _ _ _ _ _))
    refine le_trans hrvR ?_
    unfold potOpen
    simp only [Finset.sum_empty, Nat.cast_zero, add_zero]
    have hDE : ((D ∩ E).card : ℝ) ≤ (E.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hsumR : ((∑ r ∈ R, N / r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsum_R
    have hmaxR : (maxW N R : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hmaxW_le
    have hM2 : 0 ≤ M / 2 := by positivity
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hbm : (b : ℝ) * (maxW N R : ℝ) ≤ (b : ℝ) * (Nat.sqrt N : ℝ) :=
      mul_le_mul_of_nonneg_left hmaxR hb0
    have hprod : (M / 2) * (((∑ r ∈ R, N / r : ℕ) : ℝ) + (b : ℝ) * (maxW N R : ℝ)) ≤
        (M / 2) * ((N : ℝ) + (b : ℝ) * (Nat.sqrt N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hM2
    linarith
  -- Conclude for `V b N = sup_D robustVal D (.openP b)`.
  classical
  unfold V
  have hsup : ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N))).sup
      (fun D => robustVal D (.openP b)) =
      robustVal (Finset.Icc 1 N) (.openP b) ∨
      ∃ D ∈ (Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N)),
        ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N))).sup
          (fun D => robustVal D (.openP b)) = robustVal D (.openP b) := by
    have hne : ((Finset.Icc 1 N).powerset.filter
        (fun D => IsSubDownset D (Finset.Icc 1 N))).Nonempty :=
      ⟨Finset.Icc 1 N, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, isSubDownset_refl _⟩⟩
    obtain ⟨D, hD, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun D => robustVal D (.openP b))
    exact Or.inr ⟨D, hD, hmax⟩
  rcases hsup with heq | ⟨D, hD, heq⟩
  · rw [heq]
    exact hV_le (Finset.Icc 1 N) (isSubDownset_refl _)
  · rw [heq]
    exact hV_le D (Finset.mem_filter.mp hD).2

end RootSweep

/- ### Section 6: Density recursion `c b ≤ c (b + 1) / 2` and disproof of `erdos_872.parts.i` -/

/-- Upper tail density `M_b(A) = sup_{m ≥ A, m > 0} V_b(m) / m`. -/
noncomputable def tailSup (b A : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ m : ℕ, A ≤ m ∧ 0 < m ∧ r = (V b m : ℝ) / (m : ℝ)}

@[category API, AMS 5 11 91]
lemma tailSup_nonempty (b A : ℕ) :
    {r : ℝ | ∃ m : ℕ, A ≤ m ∧ 0 < m ∧ r = (V b m : ℝ) / (m : ℝ)}.Nonempty :=
  ⟨(V b (max A 1) : ℝ) / ((max A 1 : ℕ) : ℝ), max A 1, le_max_left _ _, by omega, rfl⟩

@[category API, AMS 5 11 91]
lemma tailSup_bddAbove (b A : ℕ) :
    BddAbove {r : ℝ | ∃ m : ℕ, A ≤ m ∧ 0 < m ∧ r = (V b m : ℝ) / (m : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨m, _, hm, rfl⟩
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_one hmR]
  exact_mod_cast V_le_N b m

@[category API, AMS 5 11 91]
lemma div_le_tailSup {b A m : ℕ} (hAm : A ≤ m) (hm : 0 < m) :
    (V b m : ℝ) / (m : ℝ) ≤ tailSup b A :=
  le_csSup (tailSup_bddAbove b A) ⟨m, hAm, hm, rfl⟩

@[category API, AMS 5 11 91]
lemma V_le_tailSup_mul {b A m : ℕ} (hAm : A ≤ m) (hm : 0 < m) :
    (V b m : ℝ) ≤ tailSup b A * (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact (div_le_iff₀ hmR).mp (div_le_tailSup hAm hm)

@[category API, AMS 5 11 91]
lemma tailSup_nonneg (b A : ℕ) : 0 ≤ tailSup b A := by
  have h := div_le_tailSup (b := b) (A := A) (m := max A 1) (le_max_left _ _) (by omega)
  have h0 : (0 : ℝ) ≤ (V b (max A 1) : ℝ) / ((max A 1 : ℕ) : ℝ) := by positivity
  linarith

@[category API, AMS 5 11 91]
lemma tailSup_le_one (b A : ℕ) : tailSup b A ≤ 1 :=
  csSup_le (tailSup_nonempty b A) (fun _ ⟨m, _, hm, hr⟩ => by
    rw [hr, div_le_one (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ))]
    exact_mod_cast V_le_N b m)

@[category API, AMS 5 11 91]
lemma tailSup_anti {b A₁ A₂ : ℕ} (h : A₁ ≤ A₂) : tailSup b A₂ ≤ tailSup b A₁ :=
  csSup_le_csSup (tailSup_bddAbove b A₁) (tailSup_nonempty b A₂)
    (fun _ ⟨m, hmA, hm0, hr⟩ => ⟨m, le_trans h hmA, hm0, hr⟩)

/-- Upper asymptotic density `c b = limsup_{N → ∞} V_b(N) / N = inf_{A ≥ 2} tailSup b A`. -/
noncomputable def cDens (b : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ A : ℕ, 2 ≤ A ∧ r = tailSup b A}

@[category API, AMS 5 11 91]
lemma cDens_nonempty (b : ℕ) :
    {r : ℝ | ∃ A : ℕ, 2 ≤ A ∧ r = tailSup b A}.Nonempty :=
  ⟨tailSup b 2, 2, le_refl 2, rfl⟩

@[category API, AMS 5 11 91]
lemma cDens_bddBelow (b : ℕ) :
    BddBelow {r : ℝ | ∃ A : ℕ, 2 ≤ A ∧ r = tailSup b A} :=
  ⟨0, fun _ ⟨A, _, hr⟩ => hr ▸ tailSup_nonneg b A⟩

@[category API, AMS 5 11 91]
lemma cDens_le_tailSup {b A : ℕ} (hA : 2 ≤ A) : cDens b ≤ tailSup b A :=
  csInf_le (cDens_bddBelow b) ⟨A, hA, rfl⟩

@[category API, AMS 5 11 91]
lemma cDens_nonneg (b : ℕ) : 0 ≤ cDens b :=
  le_csInf (cDens_nonempty b) (fun _ ⟨A, _, hr⟩ => hr ▸ tailSup_nonneg b A)

@[category API, AMS 5 11 91]
lemma cDens_le_one (b : ℕ) : cDens b ≤ 1 :=
  le_trans (cDens_le_tailSup (le_refl 2)) (tailSup_le_one b 2)

@[category API, AMS 5 11 91]
lemma exists_tailSup_lt {b : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 2 ≤ A ∧ tailSup b A < cDens b + δ := by
  have hlt : cDens b < cDens b + δ := by linarith
  obtain ⟨r, ⟨A, hA, rfl⟩, hr⟩ := (csInf_lt_iff (cDens_bddBelow b) (cDens_nonempty b)).mp hlt
  exact ⟨A, hA, hr⟩

/-- Elementary bound: for `N ≥ (k + 1)^2`, `k * Nat.sqrt N ≤ N`. -/
@[category API, AMS 5 11 91]
lemma mul_sqrt_le_of_sq_le {b k N : ℕ} (hk : 1 ≤ k) (hN : (b * k + 1) ^ 2 ≤ N) :
    (b : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
  have hsq : b * k + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [pow_two] using hN)
  have hmul : (b * k) * Nat.sqrt N ≤ Nat.sqrt N * Nat.sqrt N :=
    Nat.mul_le_mul_right _ (by omega)
  have hle : b * k * Nat.sqrt N ≤ N := le_trans hmul (Nat.sqrt_le N)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hkR]
  have hleR : (b : ℝ) * (k : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  linarith

/-- The recursive density inequality `c b ≤ c (b + 1) / 2` for every `b ≥ 1`. -/
@[category API, AMS 5 11 91]
lemma cDens_step (hcover : SelfRoughCoverHyp) {b : ℕ} (hb : 1 ≤ b) :
    cDens b ≤ cDens (b + 1) / 2 := by
  suffices h : ∀ δ : ℝ, 0 < δ → cDens b ≤ cDens (b + 1) / 2 + δ by
    by_contra hlt
    push Not at hlt
    have hδ : 0 < (cDens b - cDens (b + 1) / 2) / 2 := by linarith
    have := h _ hδ
    linarith
  intro δ hδ
  obtain ⟨A₀, hA₀, htail₀⟩ := exists_tailSup_lt (b := b + 1) hδ
  let kA : ℕ := Nat.ceil (4 / δ) + 2
  let A : ℕ := max A₀ kA
  have hA2 : 2 ≤ A := le_trans (by omega : 2 ≤ kA) (le_max_right _ _)
  have hA_inv : (1 : ℝ) / (A : ℝ) ≤ δ / 4 := by
    have h4 : 4 / δ ≤ (A : ℝ) := by
      calc
        4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
        _ ≤ (kA : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ kA)
        _ ≤ (A : ℝ) := by exact_mod_cast le_max_right A₀ kA
    have hApos : (0 : ℝ) < (A : ℝ) := by positivity
    rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ) < 4)]
    have := (div_le_iff₀ hδ).mp h4
    linarith
  have htailA : tailSup (b + 1) A < cDens (b + 1) + δ :=
    lt_of_le_of_lt (tailSup_anti (le_max_left A₀ kA)) htail₀
  let ε : ℝ := δ / 8
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := hcover A hA2 ε hε
  let k : ℕ := Nat.ceil (1 / ε) + 1
  have hk1 : 1 ≤ k := by omega
  have hk_inv : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (k : ℝ) := by
      calc
        1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ k)
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_iff₀ hkpos]
    have := (div_le_iff₀ hε).mp h1
    linarith
  let N₁ : ℕ := max (max N₀ 2) ((b * k + 1) ^ 2)
  have hN₁2 : 2 ≤ N₁ := le_trans (le_max_right N₀ 2) (le_max_left _ _)
  have htail_N₁ : tailSup b N₁ ≤ cDens (b + 1) / 2 + δ := by
    apply csSup_le (tailSup_nonempty b N₁)
    rintro r ⟨N, hN_ge, hN_pos, rfl⟩
    have hN_ge_N₀ : N₀ ≤ N := le_trans (le_trans (le_max_left N₀ 2) (le_max_left _ _)) hN_ge
    have hN_ge_sq : (b * k + 1) ^ 2 ≤ N := le_trans (le_max_right _ _) hN_ge
    obtain ⟨T, hT, hE_card⟩ := hN₀ N hN_ge_N₀
    have hV := V_bound_of_cover hb hA2 (tailSup_nonneg (b + 1) A) hT hE_card
      (fun m hm => V_le_tailSup_mul hm (by omega))
    have hsqrt : (b : ℝ) * (Nat.sqrt N : ℝ) ≤ ε * (N : ℝ) := by
      have h1 := mul_sqrt_le_of_sq_le (b := b) hk1 hN_ge_sq
      have h2 : (N : ℝ) / (k : ℝ) = (N : ℝ) * ((1 : ℝ) / (k : ℝ)) := by ring
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      rw [h2] at h1
      nlinarith
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hM0 : 0 ≤ tailSup (b + 1) A := tailSup_nonneg (b + 1) A
    have hM1 : tailSup (b + 1) A ≤ 1 := tailSup_le_one (b + 1) A
    rw [div_le_iff₀ hNR]
    have hstep1 : (V b N : ℝ) ≤
        (ε + 1 / (A : ℝ) + tailSup (b + 1) A / 2 * (1 + ε)) * (N : ℝ) := by
      have h1 : (N : ℝ) / (A : ℝ) = (1 / (A : ℝ)) * (N : ℝ) := by ring
      nlinarith
    have hcoeff : ε + 1 / (A : ℝ) + tailSup (b + 1) A / 2 * (1 + ε) ≤
        cDens (b + 1) / 2 + δ := by
      have hε_eq : ε = δ / 8 := rfl
      nlinarith
    nlinarith
  exact le_trans (cDens_le_tailSup hN₁2) htail_N₁

@[category API, AMS 5 11 91]
lemma cDens_one_eq_zero (hcover : SelfRoughCoverHyp) : cDens 1 = 0 := by
  have hpow : ∀ k : ℕ, cDens 1 ≤ 1 / (2 : ℝ) ^ k := by
    intro k
    suffices h : ∀ b : ℕ, 1 ≤ b → cDens b ≤ cDens (b + k) / (2 : ℝ) ^ k by
      have h1 := h 1 (le_refl 1)
      have h2 := cDens_le_one (1 + k)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact le_trans h1 ((div_le_div_iff_of_pos_right hpos).mpr h2)
    induction k with
    | zero =>
      intro b _
      simp
    | succ k ih =>
      intro b hb
      have h1 : cDens b ≤ cDens (b + 1) / 2 := cDens_step hcover hb
      have h2 : cDens (b + 1) ≤ cDens (b + 1 + k) / (2 : ℝ) ^ k := ih (b + 1) (by omega)
      have h3 : b + 1 + k = b + (k + 1) := by omega
      rw [h3] at h2
      rw [pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        cDens b ≤ cDens (b + 1) / 2 := h1
        _ ≤ (cDens (b + (k + 1)) / (2 : ℝ) ^ k) / 2 := by linarith
        _ = cDens (b + (k + 1)) / ((2 : ℝ) ^ k * 2) := by ring
  have hle0 : cDens 1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hpow k
    rw [one_div_pow] at hk
    linarith
  exact le_antisymm hle0 (cDens_nonneg 1)

/-- Main disproof of `Erdos872.erdos_872.parts.i`, conditional on `SelfRoughCoverHyp`. -/
@[category API, AMS 5 11 91]
theorem not_erdos_872_parts_i_of_hyp (hCov : SelfRoughCoverHyp) :
    ¬ (∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (Erdos872.L n : ℝ) ≥ ε * n) := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨A, hA2, htail⟩ := exists_tailSup_lt (b := 1) hε
  rw [cDens_one_eq_zero hCov, zero_add] at htail
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let n : ℕ := max N₀ A
  have hnN₀ : N₀ ≤ n := le_max_left _ _
  have hnA : A ≤ n := le_max_right _ _
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hL_ge : ε * (n : ℝ) ≤ (Erdos872.L n : ℝ) := hN₀ n hnN₀
  have hL_le : (Erdos872.L n : ℝ) ≤ (V 1 n : ℝ) := by exact_mod_cast erdos872_L_le_V_one n
  have hV_le : (V 1 n : ℝ) ≤ tailSup 1 A * (n : ℝ) := V_le_tailSup_mul hnA hn_pos
  have hlt : tailSup 1 A * (n : ℝ) < ε * (n : ℝ) := (mul_lt_mul_iff_left₀ hnR).mpr htail
  linarith

/-- Alias matching the earlier name `erdos_872_parts_i_disproof_of_cover`. -/
@[category API, AMS 5 11 91]
theorem erdos_872_parts_i_disproof_of_cover (hcover : SelfRoughCoverHyp) :
    ¬ (∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (Erdos872.L n : ℝ) ≥ ε * n) :=
  not_erdos_872_parts_i_of_hyp hcover

end PartsIDisproof

/-- Erdős Problem 872, part (i) (weak form): there exists a constant $\epsilon > 0$ such that the
game length is at least $\epsilon \cdot n$ for all sufficiently large $n$.

The answer is no: $L(n) = o(n)$ (Om Buddhdev, 2026). -/
@[category research solved, question, AMS 5 11 91]
theorem erdos_872.parts.i :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n :=
  PartsIDisproof.not_erdos_872_parts_i_of_hyp PartsIArith.exists_selfRough_cover

set_option linter.style.formal_proof_palomar false in
/-- Erdős Problem 872, part (ii) (strong form): for every $\epsilon > 0$, the game length is at
least $(1-\epsilon) \cdot n / 2$ for all sufficiently large $n$.

The forum thread (April-May 2026) records Shortener strategies giving
$L(n) \leq (23/48 + o(1)) \cdot n$ (described in the thread as accepted as correct, with a Lean
formalization in progress) and a claimed $L(n) \leq 0.19 \cdot n$, either of which would answer this
question negatively under the Prolonger-first convention.

The $23/48$ upper bound for `C`-respecting plays (following old-bielefelder's strategy in the
forum thread) was formalized in Lean 4 by Pommeret using Aristotle and Claude Opus 4.7, and
completed to a proof for the full minimax game value `L n` by Ilia Pauzner using Gemini 4 Argon. -/
@[category research solved, question, AMS 5 11 91, formal_proof using formal_conjectures at "https://github.com/ilpauzner/formal-conjectures/blob/d9299da16287d2347e375d9eec253eec455bae75/FormalConjectures/ErdosProblems/872.lean#L1180"]
theorem erdos_872.parts.ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  sorry

/-- A trivial upper bound: a play can claim at most the $n - 1$ elements of $\{2, \dots, n\}$, so
$L(n) \leq n - 1$. -/
@[category textbook, AMS 5 11 91]
theorem erdos_872.trivial_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    L n ≤ n - 1 := by
  calc L n ≤ (startPos n).claimed.card + (startPos n).pool.card :=
        gameValueAux_le (startPos n).pool.card true (startPos n)
    _ = n - 1 := by
        simp only [startPos, Finset.card_empty, Nat.card_Icc]
        omega

set_option linter.style.formal_proof_palomar false in
/-- Forum-related variant: how small can a maximal primitive subset of $\{2, \dots, n\}$ be?
The set of primes in $\{2, \dots, n\}$ is a maximal primitive subset of size $\pi(n)$, and the forum
thread asks whether this is the smallest possible for all $n \geq 2$. Equivalently: must every
completed play of the saturation game, by both players and regardless of strategy, claim at least
$\pi(n)$ elements? (Terminal positions of the game are exactly the maximal primitive subsets.)

The answer is yes. For each prime $q \le n$, let $q^k$ be the largest power of $q$ that is at most
$n$. Maximality gives an element of $A$ comparable with $q^k$ under divisibility, and no element is
comparable with two such prime powers, so $|A| \ge \pi(n)$. This argument was posted on the forum
by old-bielefelder (May 2026); the statement also appears as Theorem 2.3(i) of
[El23] S. Elsakhawy, *Independence and domination in divisor graph and mod-difference graphs*,
J. Egyptian Math. Soc. 31 (2023). -/
@[category research solved, question, AMS 5 11 91, formal_proof using lean4 at
  "https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos872.lean#L114"]
theorem erdos_872.variants.prime_question :
    ∀ n ≥ 2, ∀ A : Finset ℕ, Maximal (IsPrimitive n) A →
      ((Finset.Icc 2 n).filter Nat.Prime).card ≤ A.card := by
  sorry

end

end Erdos872
