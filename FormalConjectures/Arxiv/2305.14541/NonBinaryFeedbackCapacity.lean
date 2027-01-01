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
# Capacity-Error Function of Non-Binary Feedback Codes

Consider a $q$-ary adversarial channel with noiseless causal feedback, fixed blocklength $n$, and
at most $t$ arbitrary symbol substitutions. At each channel use, the encoder knows the message and
all previously received channel outputs, while neither encoder nor decoder knows the error
positions in advance. Let $M_q^f(n, t)$ be the maximum number of messages transmissible with zero
error, and define the capacity-error function
$$
C_q^f(\tau) = \liminf_{n \to \infty} \frac{1}{n} \log_q M_q^f(n, \lfloor \tau n \rfloor).
$$
Let $h_q(\tau) = \tau \log_q(q - 1) - \tau \log_q \tau - (1 - \tau) \log_q(1 - \tau)$ denote the
$q$-ary entropy function, so that $1 - h_q(\tau)$ is the Hamming (sphere-packing) upper bound.

The binary case $q = 2$ was completely solved by Berlekamp (1964) and Zigangirov (1976). For
$q \ge 3$, Ahlswede, Deppe, and Lebedev (2006) determined $C_q^f(\tau) = (1 - 2\tau)\log_q(q - 1)$
for $1/q \le \tau \le 1/2$ and $C_q^f(\tau) = 0$ for $1/2 \le \tau \le 1$, leaving the small-error
regime $0 < \tau < 1/q$ open. Ruzomberka, Jang, Love, and Poor (2023, Corollary 1.1) proved that
$C_q^f(\tau) = 1 - h_q(\tau)$ for $0 \le \tau \le p_q^*$ (even using only $O(1)$ bits of
feedback), where $p_q^* \in [0, (q - 1)/(2q)]$ is the unique solution of
$$
p_q^* (1 - p_q^*)^{\frac{q + 1}{q - 1}} = (q - 1) q^{-\frac{2q}{q - 1}}.
$$
The remaining open conjecture asks whether $C_q^f(\tau) = 1 - h_q(\tau)$ holds throughout the
interval $p_q^* < \tau < 1/q$ for every integer $q \ge 3$, and in particular for $q = 3$ on
$(2 - \sqrt{3})/3 < \tau < 1/3$.

*References:*
* E. Ruzomberka, Y. Jang, D. J. Love, and H. V. Poor,
  [Adversarial Channels with O(1)-Bit Partial Feedback](https://arxiv.org/abs/2305.14541),
  2023, Corollary 1.1 and Section I-C.
* R. Ahlswede, C. Deppe, and V. Lebedev,
  *Non-binary error correcting codes with noiseless feedback, localized errors, or both*,
  ISIT 2006,
  [extended version](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/181.pdf).
* C. Deppe and V. Lebedev,
  *Algorithms for $q$-ary error-correcting codes with limited magnitude and feedback*,
  Discrete Mathematics 344 (2021), 112199, [arXiv:2010.14257](https://arxiv.org/abs/2010.14257).
* E. R. Berlekamp, *Block Coding with Noiseless Feedback*, Ph.D. Thesis, MIT, 1964.
* K. S. Zigangirov, *On the number of correctable errors for transmission over a binary
  symmetrical channel with feedback*, Problems of Information Transmission 12(2) (1976), 85–97.
-/

@[expose] public section

namespace Arxiv.«2305.14541»

/- ### Feedback coding model -/

/-- A fixed-length, deterministic $q$-ary causal feedback encoder of blocklength $n$ with $M$
messages. At step $i$, the transmitted symbol depends on the message and the strictly preceding
received symbols. -/
abbrev FeedbackEncoder (q n M : ℕ) :=
  (i : Fin n) → Fin M → (Fin i.val → Fin q) → Fin q

/-- The number of symbol substitutions required to transform the transmissions of feedback encoder
`f` on message `m` into the received word `y`. -/
def errorCount {q n M : ℕ} (f : FeedbackEncoder q n M)
    (m : Fin M) (y : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    f i m (fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ y i).card

/-- A feedback encoder `f` corrects up to `t` adversarial symbol substitutions if no received word
is compatible with two distinct messages using at most `t` substitutions each. -/
def Corrects {q n M : ℕ} (f : FeedbackEncoder q n M) (t : ℕ) : Prop :=
  ∀ (m₁ m₂ : Fin M) (y : Fin n → Fin q),
    errorCount f m₁ y ≤ t → errorCount f m₂ y ≤ t → m₁ = m₂

instance {q n M : ℕ} (f : FeedbackEncoder q n M) (t : ℕ) : Decidable (Corrects f t) := by
  unfold Corrects
  infer_instance

/-- Existence of a $q$-ary causal feedback code of blocklength $n$ with $M$ messages correcting up
to $t$ adversarial symbol substitutions. -/
def CodeExists (q n t M : ℕ) : Prop :=
  ∃ f : FeedbackEncoder q n M, Corrects f t

/-- The maximum number of messages $M_q^f(n, t)$ transmissible with zero error over a $q$-ary
adversarial channel with noiseless causal feedback of blocklength $n$ and at most $t$
substitutions. -/
noncomputable def maxMessages (q n t : ℕ) : ℕ :=
  sSup {M : ℕ | CodeExists q n t M}

/-- The finite-blocklength rate $\frac{1}{n} \log_q M_q^f(n, t)$ in $q$-ary symbols per channel
use. -/
noncomputable def finiteRate (q n t : ℕ) : ℝ :=
  Real.logb (q : ℝ) (maxMessages q n t : ℝ) / (n : ℝ)

/-- The asymptotic capacity-error function
$C_q^f(\tau) = \liminf_{n \to \infty} \frac{1}{n} \log_q M_q^f(n, \lfloor \tau n \rfloor)$. -/
noncomputable def feedbackCapacity (q : ℕ) (τ : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => finiteRate q n ⌊τ * (n : ℝ)⌋₊) Filter.atTop

/-- The $q$-ary entropy function
$h_q(\tau) = \tau \log_q(q - 1) - \tau \log_q \tau - (1 - \tau) \log_q(1 - \tau)$. -/
noncomputable def qAryEntropy (q : ℕ) (τ : ℝ) : ℝ :=
  τ * Real.logb (q : ℝ) ((q : ℝ) - 1) - τ * Real.logb (q : ℝ) τ -
    (1 - τ) * Real.logb (q : ℝ) (1 - τ)

/-- The Hamming (sphere-packing) upper bound $1 - h_q(\tau)$, denoted $H_q(\tau)$ in
Ahlswede--Deppe--Lebedev. -/
noncomputable def hammingBound (q : ℕ) (τ : ℝ) : ℝ :=
  1 - qAryEntropy q τ

/-- Characterization of the Ruzomberka--Jang--Love--Poor threshold $p_q^* \in [0, (q - 1)/(2q)]$
satisfying $p_q^* (1 - p_q^*)^{\frac{q + 1}{q - 1}} = (q - 1) q^{-\frac{2q}{q - 1}}$. -/
def IsRuzomberkaThreshold (q : ℕ) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ ((q : ℝ) - 1) / (2 * (q : ℝ)) ∧
    p * (1 - p) ^ (((q : ℝ) + 1) / ((q : ℝ) - 1)) =
      ((q : ℝ) - 1) * (q : ℝ) ^ (-(2 * (q : ℝ) / ((q : ℝ) - 1)))

/-- Volume $\sum_{k=0}^{t} \binom{n}{k} (q - 1)^k$ of a $q$-ary Hamming ball of radius $t$ in
blocklength $n$. -/
def hammingBallVol (q n t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (t + 1), n.choose k * (q - 1) ^ k

/- ### Basic API and finite-blocklength properties -/

/-- For positive message counts, `Corrects f t` is equivalent to the existence of a zero-error
decoder on all received words reachable with at most `t` substitutions. -/
@[category API, AMS 94]
theorem corrects_iff_exists_decoder {q n M t : ℕ} (f : FeedbackEncoder q n M) (hM : 0 < M) :
    Corrects f t ↔
      ∃ d : (Fin n → Fin q) → Fin M,
        ∀ (m : Fin M) (y : Fin n → Fin q), errorCount f m y ≤ t → d y = m := by
  open scoped Classical in
  constructor
  · intro h
    refine ⟨fun y => if hy : ∃ m : Fin M, errorCount f m y ≤ t then Classical.choose hy
      else ⟨0, hM⟩, ?_⟩
    intro m y hm
    have hy : ∃ m' : Fin M, errorCount f m' y ≤ t := ⟨m, hm⟩
    simp only [hy, dite_true]
    exact h _ m y (Classical.choose_spec hy) hm
  · rintro ⟨d, hd⟩ m₁ m₂ y h₁ h₂
    exact (hd m₁ y h₁).symm.trans (hd m₂ y h₂)

/-- A feedback code correcting `t` substitutions also corrects any smaller number `s ≤ t`. -/
@[category API, AMS 94]
theorem corrects_mono {q n M s t : ℕ} {f : FeedbackEncoder q n M}
    (h : Corrects f t) (hst : s ≤ t) : Corrects f s :=
  fun m₁ m₂ y h₁ h₂ => h m₁ m₂ y (h₁.trans hst) (h₂.trans hst)

/-- Symbol produced at position `k` when `f` encodes message `m` with additive modular error
pattern `e` (where `0` denotes no error). -/
def noisyWordAt {q n M : ℕ} (f : FeedbackEncoder q n M) (m : Fin M)
    (e : Fin n → Fin q) (k : ℕ) (hk : k < n) : Fin q :=
  f ⟨k, hk⟩ m (fun j => noisyWordAt f m e j.val (lt_trans j.isLt hk)) + e ⟨k, hk⟩
termination_by k

/-- The received word induced by feedback encoder `f`, message `m`, and error pattern `e`. -/
def noisyWord {q n M : ℕ} (f : FeedbackEncoder q n M) (m : Fin M)
    (e : Fin n → Fin q) : Fin n → Fin q :=
  fun i => noisyWordAt f m e i.val i.isLt

/-- The received word obtained when no substitutions occur. -/
def noiselessWord {q n M : ℕ} [NeZero q] (f : FeedbackEncoder q n M)
    (m : Fin M) : Fin n → Fin q :=
  noisyWord f m (fun _ => 0)

/-- The error count of `noisyWord f m e` equals the Hamming weight of the error pattern `e`. -/
@[category API, AMS 94]
theorem errorCount_noisyWord {q n M : ℕ} [NeZero q] (f : FeedbackEncoder q n M)
    (m : Fin M) (e : Fin n → Fin q) :
    errorCount f m (noisyWord f m e) =
      (Finset.univ.filter fun i : Fin n => e i ≠ 0).card := by
  unfold errorCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrec : noisyWord f m e i =
      f i m (fun j => noisyWord f m e ⟨j.val, lt_trans j.isLt i.isLt⟩) + e i := by
    unfold noisyWord
    conv_lhs => rw [noisyWordAt]
  rw [hrec]
  constructor <;> intro h h'
  · exact h (by simp [h'])
  · apply h
    have := congrArg (· - f i m (fun j => noisyWord f m e ⟨j.val, lt_trans j.isLt i.isLt⟩)) h'
    simpa [add_sub_cancel_left] using this.symm

/-- For fixed `f` and `m`, the map `e ↦ noisyWord f m e` is injective. -/
@[category API, AMS 94]
theorem noisyWord_injective {q n M : ℕ} [NeZero q] (f : FeedbackEncoder q n M) (m : Fin M) :
    Function.Injective (noisyWord f m) := by
  intro e₁ e₂ h
  ext i
  have hi := congrFun h i
  have h1 : noisyWord f m e₁ i =
      f i m (fun j => noisyWord f m e₁ ⟨j.val, lt_trans j.isLt i.isLt⟩) + e₁ i := by
    unfold noisyWord; conv_lhs => rw [noisyWordAt]
  have h2 : noisyWord f m e₂ i =
      f i m (fun j => noisyWord f m e₂ ⟨j.val, lt_trans j.isLt i.isLt⟩) + e₂ i := by
    unfold noisyWord; conv_lhs => rw [noisyWordAt]
  rw [h1, h2, h] at hi
  have := add_left_cancel hi
  exact congrArg Fin.val this

/-- The noiseless received word incurs zero errors. -/
@[category API, AMS 94]
theorem errorCount_noiselessWord {q n M : ℕ} [NeZero q] (f : FeedbackEncoder q n M)
    (m : Fin M) : errorCount f m (noiselessWord f m) = 0 := by
  simp [noiselessWord, errorCount_noisyWord]

/-- The number of error patterns of Hamming weight at most `t` equals `hammingBallVol q n t`. -/
@[category API, AMS 94]
theorem card_weight_le (q n t : ℕ) [NeZero q] :
    (Finset.univ.filter fun e : Fin n → Fin q =>
      (Finset.univ.filter fun i : Fin n => e i ≠ 0).card ≤ t).card =
      hammingBallVol q n t := by
  open scoped Classical in
  let supp : (Fin n → Fin q) → Finset (Fin n) := fun e => Finset.univ.filter (fun i => e i ≠ 0)
  have hpart : (Finset.univ.filter fun e : Fin n → Fin q => (supp e).card ≤ t).card =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ t),
        (Finset.univ.filter fun e : Fin n → Fin q => supp e = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun e : Fin n → Fin q => supp e = S).card = (q - 1) ^ S.card := by
    intro S
    let NonZero := {a : Fin q // a ≠ 0}
    have hcard_nz : Fintype.card NonZero = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    let φ : (S → NonZero) → Fin n → Fin q := fun g i => if h : i ∈ S then (g ⟨i, h⟩).1 else 0
    have hinj : Function.Injective φ := by
      intro g₁ g₂ h
      funext ⟨i, hi⟩
      have := congrFun h i
      simp only [φ, hi, dite_true] at this
      exact Subtype.ext this
    have himg : Finset.univ.image φ =
        Finset.univ.filter (fun e : Fin n → Fin q => supp e = S) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩
        ext i
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, φ]
        split_ifs with hi
        · exact iff_of_true (g ⟨i, hi⟩).2 hi
        · exact iff_of_false (not_not.mpr rfl) hi
      · intro hS
        refine ⟨fun i => ⟨e i.1, ?_⟩, ?_⟩
        · have hi : i.1 ∈ supp e := hS.symm ▸ i.2
          exact (Finset.mem_filter.mp hi).2
        · funext i
          simp only [φ]
          split_ifs with hi
          · rfl
          · have : i ∉ supp e := hS ▸ hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this.symm
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, hcard_nz]
  rw [hpart]
  simp_rw [hfiber]
  rw [hammingBallVol]
  have hpow : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ t) =
      (Finset.range (t + 1)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨_, hk, hc⟩ => hc ▸ hk⟩
  rw [hpow, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]]
    simp [Finset.card_powersetCard]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun S h1 h2 =>
      hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Finite-blocklength Hamming (sphere-packing) bound for feedback codes: every $q$-ary causal
feedback code of blocklength $n$ with $M$ messages correcting $t$ substitutions satisfies
$M \sum_{k=0}^t \binom{n}{k} (q - 1)^k \le q^n$. -/
@[category API, AMS 94]
theorem hamming_bound_finite {q n M t : ℕ} (hq : 0 < q) {f : FeedbackEncoder q n M}
    (hf : Corrects f t) : M * hammingBallVol q n t ≤ q ^ n := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let B : Fin M → Finset (Fin n → Fin q) :=
    fun m => Finset.univ.filter fun y => errorCount f m y ≤ t
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin M)) B := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun y h1 h2 =>
      hne (hf m₁ m₂ y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hcardB : ∀ m : Fin M, hammingBallVol q n t ≤ (B m).card := by
    intro m
    let W := Finset.univ.filter fun e : Fin n → Fin q =>
      (Finset.univ.filter fun i : Fin n => e i ≠ 0).card ≤ t
    have hsub : W.image (noisyWord f m) ⊆ B m := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [errorCount_noisyWord]; exact (Finset.mem_filter.mp he).2⟩
    calc
      hammingBallVol q n t = W.card := (card_weight_le q n t).symm
      _ = (W.image (noisyWord f m)).card :=
        (Finset.card_image_of_injective W (noisyWord_injective f m)).symm
      _ ≤ (B m).card := Finset.card_le_card hsub
  calc
    M * hammingBallVol q n t
        = ∑ _m : Fin M, hammingBallVol q n t := by simp
    _ ≤ ∑ m : Fin M, (B m).card := Finset.sum_le_sum fun m _ => hcardB m
    _ = (Finset.univ.biUnion B).card :=
      (Finset.card_biUnion fun m₁ _ m₂ _ h => hdisj (Set.mem_univ m₁) (Set.mem_univ m₂) h).symm
    _ ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ _
    _ = q ^ n := by simp

/-- Every zero-error feedback code has at most $q^n$ messages. -/
@[category API, AMS 94]
theorem card_le_pow_of_corrects {q n M t : ℕ} {f : FeedbackEncoder q n M}
    (hf : Corrects f t) : M ≤ q ^ n := by
  by_cases hq : q = 0
  · subst hq
    by_cases hn : n = 0
    · subst hn
      have hsub : Subsingleton (Fin M) := ⟨fun m₁ m₂ => hf m₁ m₂ Fin.elim0
        (by simp [errorCount]) (by simp [errorCount])⟩
      simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
    · have hM0 : M = 0 := by
        by_contra hM
        exact Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hM⟩ Fin.elim0)
      simp [hM0]
  · have hpos : 0 < hammingBallVol q n t := by
      unfold hammingBallVol
      have h0 : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
      calc
        0 < n.choose 0 * (q - 1) ^ 0 := by simp
        _ ≤ ∑ k ∈ Finset.range (t + 1), n.choose k * (q - 1) ^ k :=
          Finset.single_le_sum (f := fun k => n.choose k * (q - 1) ^ k)
            (fun _ _ => Nat.zero_le _) h0
    have hmul := hamming_bound_finite (Nat.pos_of_ne_zero hq) hf
    exact le_trans (Nat.le_mul_of_pos_right M hpos) hmul

/-- For positive alphabet size `q`, a 1-message code always exists. -/
@[category API, AMS 94]
theorem codeExists_one (q n t : ℕ) (hq : 0 < q) : CodeExists q n t 1 :=
  ⟨fun _ _ _ => ⟨0, hq⟩, fun m₁ m₂ _ _ _ => Subsingleton.elim m₁ m₂⟩

/-- The set of achievable message counts is bounded above by $q^n$. -/
@[category API, AMS 94]
theorem bddAbove_codeExists (q n t : ℕ) : BddAbove {M : ℕ | CodeExists q n t M} :=
  ⟨q ^ n, fun _ ⟨_, hf⟩ => card_le_pow_of_corrects hf⟩

/-- For positive alphabet size `q`, `maxMessages q n t` is attained and is maximal. -/
@[category API, AMS 94]
theorem maxMessages_spec (q n t : ℕ) (hq : 0 < q) :
    CodeExists q n t (maxMessages q n t) ∧
      ∀ M : ℕ, CodeExists q n t M → M ≤ maxMessages q n t :=
  ⟨Nat.sSup_mem ⟨1, codeExists_one q n t hq⟩ (bddAbove_codeExists q n t),
    fun _ hM => le_csSup (bddAbove_codeExists q n t) hM⟩

/-- `maxMessages q n t` is at least $1$ for positive alphabet size. -/
@[category API, AMS 94]
theorem one_le_maxMessages (q n t : ℕ) (hq : 0 < q) : 1 ≤ maxMessages q n t :=
  (maxMessages_spec q n t hq).2 1 (codeExists_one q n t hq)

/-- `maxMessages q n t` is at most $q^n$. -/
@[category API, AMS 94]
theorem maxMessages_le_pow (q n t : ℕ) : maxMessages q n t ≤ q ^ n := by
  by_cases h : ({M : ℕ | CodeExists q n t M}).Nonempty
  · exact csSup_le h fun _ ⟨_, hf⟩ => card_le_pow_of_corrects hf
  · unfold maxMessages
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

/-- `maxMessages q n t` is antitone in the error budget `t`. -/
@[category API, AMS 94]
theorem maxMessages_antitone_errors {q n s t : ℕ} (hq : 0 < q) (hst : s ≤ t) :
    maxMessages q n t ≤ maxMessages q n s := by
  obtain ⟨f, hf⟩ := (maxMessages_spec q n t hq).1
  exact (maxMessages_spec q n s hq).2 _ ⟨f, corrects_mono hf hst⟩

/-- With zero errors (`t = 0`), every $q$-ary word can serve as a distinct message, so
$M_q^f(n, 0) = q^n$. -/
@[category API, AMS 94]
theorem maxMessages_zero_errors (q n : ℕ) (hq : 0 < q) : maxMessages q n 0 = q ^ n := by
  apply le_antisymm (maxMessages_le_pow q n 0)
  apply (maxMessages_spec q n 0 hq).2
  let e : Fin (q ^ n) ≃ (Fin n → Fin q) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin q) = q ^ n)).symm
  refine ⟨fun i m _ => e m i, ?_⟩
  intro m₁ m₂ y h₁ h₂
  have heq : ∀ m : Fin (q ^ n), errorCount (fun i m _ => e m i) m y ≤ 0 → e m = y := by
    intro m hm
    funext i
    have hcard : (Finset.univ.filter fun j : Fin n => e m j ≠ y j).card = 0 :=
      Nat.eq_zero_of_le_zero hm
    have hnot : i ∉ Finset.univ.filter fun j : Fin n => e m j ≠ y j := by
      rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
    simpa using hnot
  exact e.injective ((heq m₁ h₁).trans (heq m₂ h₂).symm)

/-- When the adversary can substitute every symbol (`n ≤ t`), at most one message can be
transmitted reliably. -/
@[category API, AMS 94]
theorem maxMessages_eq_one_of_le {q n t : ℕ} (hq : 0 < q) (hnt : n ≤ t) :
    maxMessages q n t = 1 := by
  apply le_antisymm _ (one_le_maxMessages q n t hq)
  obtain ⟨f, hf⟩ := (maxMessages_spec q n t hq).1
  have hle : ∀ (m : Fin (maxMessages q n t)) (y : Fin n → Fin q), errorCount f m y ≤ t := by
    intro m y
    calc
      errorCount f m y ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
      _ ≤ t := hnt
  have hsub : Subsingleton (Fin (maxMessages q n t)) :=
    ⟨fun m₁ m₂ => hf m₁ m₂ (fun _ => ⟨0, hq⟩) (hle m₁ _) (hle m₂ _)⟩
  simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub

/-- Finite-blocklength Hamming upper bound on $M_q^f(n, t)$. -/
@[category API, AMS 94]
theorem maxMessages_mul_hammingBallVol_le (q n t : ℕ) (hq : 0 < q) :
    maxMessages q n t * hammingBallVol q n t ≤ q ^ n := by
  obtain ⟨f, hf⟩ := (maxMessages_spec q n t hq).1
  exact hamming_bound_finite hq hf

/-- For $q \ge 2$, the finite-blocklength rate lies in $[0, 1]$. -/
@[category API, AMS 94]
theorem finiteRate_mem_Icc {q n t : ℕ} (hq : 2 ≤ q) :
    0 ≤ finiteRate q n t ∧ finiteRate q n t ≤ 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : 0 < q := by omega
  have hM1 : (1 : ℝ) ≤ (maxMessages q n t : ℝ) := by
    exact_mod_cast one_le_maxMessages q n t hq0
  have hMq : (maxMessages q n t : ℝ) ≤ (q : ℝ) ^ n := by
    exact_mod_cast maxMessages_le_pow q n t
  constructor
  · exact div_nonneg (Real.logb_nonneg hq1 hM1) (Nat.cast_nonneg n)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [finiteRate]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [finiteRate, div_le_one hn_pos]
      calc
        Real.logb (q : ℝ) (maxMessages q n t : ℝ)
            ≤ Real.logb (q : ℝ) ((q : ℝ) ^ n) :=
          Real.logb_le_logb_of_le hq1 (by linarith) hMq
        _ = (n : ℝ) * Real.logb (q : ℝ) (q : ℝ) := Real.logb_pow (q : ℝ) (q : ℝ) n
        _ = (n : ℝ) := by rw [Real.logb_self_eq_one hq1, mul_one]

/-- The $q$-ary entropy vanishes at $\tau = 0$. -/
@[category API, AMS 94]
theorem qAryEntropy_zero (q : ℕ) : qAryEntropy q 0 = 0 := by
  simp [qAryEntropy]

/-- The Hamming upper bound equals $1$ at $\tau = 0$. -/
@[category API, AMS 94]
theorem hammingBound_zero (q : ℕ) : hammingBound q 0 = 1 := by
  simp [hammingBound, qAryEntropy_zero]

/-- At the tangent point $\tau = 1 / q$, the Hamming upper bound equals the Ahlswede--Deppe--Lebedev
linear expression $(1 - 2/q)\log_q(q - 1)$. -/
@[category API, AMS 94]
theorem hammingBound_inv {q : ℕ} (hq : 2 ≤ q) :
    hammingBound q (1 / (q : ℝ)) = (1 - 2 / (q : ℝ)) * Real.logb (q : ℝ) ((q : ℝ) - 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hsub : (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp
  have hlog_inv : Real.logb (q : ℝ) (1 / (q : ℝ)) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one hq1]
  have hlog_sub : Real.logb (q : ℝ) (((q : ℝ) - 1) / (q : ℝ)) =
      Real.logb (q : ℝ) ((q : ℝ) - 1) - 1 := by
    rw [Real.logb_div hqm1_pos.ne' hq_ne, Real.logb_self_eq_one hq1]
  unfold hammingBound qAryEntropy
  rw [hsub, hlog_inv, hlog_sub]
  field_simp
  ring

/- ### Sanity tests -/

/-- For $q = 3$, the Ruzomberka--Jang--Love--Poor threshold is $p_3^* = (2 - \sqrt{3})/3$. -/
@[category test, AMS 94]
theorem isRuzomberkaThreshold_three :
    IsRuzomberkaThreshold 3 ((2 - Real.sqrt 3) / 3) := by
  unfold IsRuzomberkaThreshold
  have h3_nonneg : (0 : ℝ) ≤ 3 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt h3_nonneg
  have hlt : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt h3_nonneg (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hgt : 1 < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  refine ⟨by linarith, by norm_num; linarith, ?_⟩
  have hexp1 : ((3 : ℝ) + 1) / ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
  have hexp2 : -(2 * (3 : ℝ) / ((3 : ℝ) - 1)) = ((-3 : ℤ) : ℝ) := by norm_num
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hexp1, hexp2, Real.rpow_natCast, Real.rpow_intCast]
  norm_num
  nlinarith [hsq]

/-- A simple non-adaptive repetition encoder of blocklength $n$ over `Fin q`. -/
def repetitionEncoder (q n : ℕ) : FeedbackEncoder q n q :=
  fun _ m _ => m

@[category test, AMS 94]
theorem repetitionEncoder_corrects_one : Corrects (repetitionEncoder 3 3) 1 := by
  decide

@[category test, AMS 94]
theorem repetitionEncoder_not_corrects_two : ¬ Corrects (repetitionEncoder 3 3) 2 := by
  decide

/-- A genuinely adaptive 2-step encoder that sends `0` first and then echoes the received symbol
`y₀`. On received word `(1, 1)`, only the first step was substituted. -/
def echoEncoder : FeedbackEncoder 3 2 1 := fun i _ received =>
  if h : 0 < i.val then received ⟨0, h⟩ else 0

@[category test, AMS 94]
theorem errorCount_echoEncoder : errorCount echoEncoder 0 (fun _ => 1) = 1 := by
  decide

@[category test, AMS 94]
theorem maxMessages_ternary_noiseless : maxMessages 3 2 0 = 9 := by
  simpa using maxMessages_zero_errors 3 2 (by decide)

/- ### Open conjectures and known capacity regimes -/

/-- **Main Open Conjecture.** For every integer alphabet size $q \ge 3$ and relative error
fraction $\tau$ in the interval $(p_q^*, 1/q)$, where $p_q^*$ is the
Ruzomberka--Jang--Love--Poor threshold, the zero-error capacity-error function of the $q$-ary
adversarial channel with noiseless causal feedback equals the Hamming upper bound:
$$
C_q^f(\tau) = 1 - h_q(\tau).
$$
See [arXiv:2305.14541](https://arxiv.org/abs/2305.14541), Section I-C and Corollary 1.1. -/
@[category research open, AMS 94]
theorem nonbinary_feedback_capacity_conjecture
    (q : ℕ) (hq : 3 ≤ q) (p τ : ℝ) (hp : IsRuzomberkaThreshold q p)
    (hτ_lo : p < τ) (hτ_hi : τ < 1 / (q : ℝ)) :
    feedbackCapacity q τ = hammingBound q τ := by
  sorry

/-- Ternary ($q = 3$) specialization of the open conjecture: since
$p_3^* = (2 - \sqrt{3})/3$, the open interval is $\frac{2 - \sqrt{3}}{3} < \tau < \frac{1}{3}$,
on which it is conjectured that $C_3^f(\tau) = 1 - h_3(\tau)$. -/
@[category research open, AMS 94]
theorem nonbinary_feedback_capacity_conjecture.variants.ternary
    (τ : ℝ) (hτ_lo : (2 - Real.sqrt 3) / 3 < τ) (hτ_hi : τ < 1 / 3) :
    feedbackCapacity 3 τ = hammingBound 3 τ := by
  sorry

/-- Asymptotic Hamming (sphere-packing) upper bound: for every $q \ge 2$ and
$0 \le \tau \le (q - 1)/q$, the capacity-error function satisfies
$C_q^f(\tau) \le 1 - h_q(\tau)$. -/
@[category textbook, AMS 94]
theorem feedbackCapacity_le_hammingBound
    (q : ℕ) (hq : 2 ≤ q) (τ : ℝ) (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ ((q : ℝ) - 1) / (q : ℝ)) :
    feedbackCapacity q τ ≤ hammingBound q τ := by
  sorry

/-- Ruzomberka, Jang, Love, and Poor ([arXiv:2305.14541](https://arxiv.org/abs/2305.14541),
Corollary 1.1) proved that for every $q \ge 2$ and $0 \le \tau \le p_q^*$, the full-feedback
capacity-error function achieves the Hamming bound $C_q^f(\tau) = 1 - h_q(\tau)$ (in fact using
only $O(1)$ bits of feedback). -/
@[category research solved, AMS 94]
theorem nonbinary_feedback_capacity_conjecture.variants.small_error
    (q : ℕ) (hq : 2 ≤ q) (p τ : ℝ) (hp : IsRuzomberkaThreshold q p)
    (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ p) :
    feedbackCapacity q τ = hammingBound q τ := by
  sorry

/-- Ahlswede, Deppe, and Lebedev (2006) proved via the rubber method that for every $q \ge 3$ and
$1/q \le \tau \le 1/2$, the capacity-error function is given by the tangent line
$C_q^f(\tau) = (1 - 2\tau) \log_q(q - 1)$. -/
@[category research solved, AMS 94]
theorem nonbinary_feedback_capacity_conjecture.variants.linear_regime
    (q : ℕ) (hq : 3 ≤ q) (τ : ℝ) (hτ_lo : 1 / (q : ℝ) ≤ τ) (hτ_hi : τ ≤ 1 / 2) :
    feedbackCapacity q τ = (1 - 2 * τ) * Real.logb (q : ℝ) ((q : ℝ) - 1) := by
  sorry

/-- For every $q \ge 3$, the zero-rate threshold is $\tau = 1/2$: for $1/2 \le \tau \le 1$,
$C_q^f(\tau) = 0$ (Ahlswede, Deppe, and Lebedev, 2006). -/
@[category research solved, AMS 94]
theorem nonbinary_feedback_capacity_conjecture.variants.zero_rate
    (q : ℕ) (hq : 3 ≤ q) (τ : ℝ) (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ ≤ 1) :
    feedbackCapacity q τ = 0 := by
  sorry

/-- Complete solution of the binary ($q = 2$) case due to Berlekamp (1964) and Zigangirov (1976):
with $p^\ddagger = (3 - \sqrt{5})/4$, $C_2^f(\tau)$ equals the Hamming bound $1 - h_2(\tau)$ on
$[0, p^\ddagger]$, the tangent line from $(1/3, 0)$ on $(p^\ddagger, 1/3)$, and $0$ on $[1/3, 1]$.
See [arXiv:2305.14541](https://arxiv.org/abs/2305.14541), equation (1). -/
@[category research solved, AMS 94]
theorem nonbinary_feedback_capacity_conjecture.variants.binary
    (τ : ℝ) (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ 1) :
    let pBz : ℝ := (3 - Real.sqrt 5) / 4
    feedbackCapacity 2 τ =
      if τ ≤ pBz then hammingBound 2 τ
      else if τ < 1 / 3 then hammingBound 2 pBz / (1 / 3 - pBz) * (1 / 3 - τ)
      else 0 := by
  sorry

end Arxiv.«2305.14541»
